/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Splice.Cli
import Splice.Checker
import Splice.Sha256
import Splice.Timing
import Splice.ValidationLog
import ImprimaturBundle.Toolchain

/-!
# The `imprimatur` command

`imprimatur build` runs the whole flow (DESIGN §5): `scan`, then the
extractor, then `apply`. `imprimatur check` and `imprimatur accept` do the
same with `check` or `accept` instead of `apply`. `imprimatur show KEY`
runs the extractor for one key and prints its renderings, writing nothing.
The bundle a build writes, `.imprimatur/bundle.json`, holds its transcript
of Lean's answers and its environment, and is the one bundle the other
commands read. `imprimatur audit` runs the extractor on it in audit mode,
which asks Lean again, in the development, what the bundle holds of it
(DESIGN §18.4, docs/verified-extraction.md), and writes nothing.
`imprimatur replay` renders its views again from the transcript and says
what differs. `imprimatur complete` has the extractor write the document's tables
beside the bundle, and the verifier check the paper by them (docs/completion.md). Every other command is the splicer's.

With `[trust].checker` set, the verified checker runs alongside the
extractor, on the same modules, and its verdict is written into the bundle
(`Splice.Checker`, DESIGN §7.8); `--no-checker` leaves it out for a run.

How the extractor runs depends on the mode (DESIGN §6.3):

- **in-project, sidecar:** `lake exe imprimatur-export`, run in `lean_project`,
  a package that requires `imprimatur` (the host itself, or a sidecar next to
  it). The modules in `imports` are built first.
- **external:** an extractor built for the host's toolchain, by
  `imprimatur toolchain install` ahead of time or by the first `build`,
  `check` or `show` that finds none cached (`--no-install` fails instead),
  run under the host's `lake env`. The host doesn't change and isn't built.
  The install stamps the cache with a digest of the sources it was built
  from; a run whose sources differ from the stamp rebuilds it the same way
  (`--no-install` warns instead), so a cache shared by several checkouts
  follows whichever imprimatur runs (#86).

Requests and the bundle go in `.imprimatur/` next to `imprimatur.toml`.
With `--timing`, so does `timing.jsonl`, where the splicer and the extractor
record where the time went, summarised at the end (`Splice.Timing`); with
`--log`, `validation.jsonl`, where the extractor records what translation
validation made of each formula, counted at the end (`Splice.ValidationLog`).
-/

namespace Splice.Wrapper

open Cli Imprimatur

/-- The usage message. -/
def usage : String :=
  "usage: imprimatur [--config FILE] build [--timing] [--log] [--no-checker] [--no-install] [apply options]
       imprimatur [--config FILE] check [--timing] [--log] [--no-checker] [--no-install] [check options]
       imprimatur [--config FILE] accept KEY... | --all
       imprimatur [--config FILE] show KEY [--view VIEW]... [--timing] [--log] [--no-checker] [--no-install]
       imprimatur [--config FILE] audit [--bundle B.json] [--recheck] [--no-install]
                                                         (ask Lean again what the bundle holds of it, .imprimatur/bundle.json by default)
       imprimatur [--config FILE] replay [--bundle B.json] [--no-install]
                                                         (render again from the bundle's transcript, and say what differs)
       imprimatur [--config FILE] complete [--macro NAME]... [--no-install]
                                                         (an experiment: whether each text of the paper fixes its statement)
       imprimatur [--config FILE] certify [--no-build] [--recheck] [--macro NAME]... [--no-checker] [--no-install]
                                                         (build, check, audit and imprimatur-verify, in order: one verdict)
       imprimatur toolchain install VERSION   (external mode; build does it when none is cached)
       imprimatur [--config FILE | --main FILE.tex] scan|apply|check|strip|migrate-slots|accept ...
                                                         (the splicer's commands, on a bundle given)"

/-- Run `lake` in `dir`, with `env` added to the environment; on failure,
return its output as an error. -/
def lake (dir : System.FilePath) (args : Array String) (env : Array (String × Option String) := #[]) :
    ExceptT String IO String := do
  let out ← IO.Process.output { cmd := "lake", args, cwd := dir, env }
  if out.exitCode != 0 then
    throw s!"`lake {" ".intercalate args.toList}` failed in {dir}:\n{out.stdout}{out.stderr}"
  return out.stdout ++ out.stderr

/-- The toolchain version a `lean-toolchain` file names: `v4.31.0` for
`leanprover/lean4:v4.31.0`, `leanprover/lean4:4.31.0` or `v4.31.0`. -/
def toolchainVersion (text : String) : String :=
  let t := text.trimAscii.toString
  let v := ((t.splitOn ":").getLast?.getD t)
  if v.startsWith "v" then v else "v" ++ v

/-- Where external mode keeps extractors, one per toolchain: `IMPRIMATUR_CACHE`,
or `$XDG_CACHE_HOME/imprimatur`, or `~/.cache/imprimatur`. -/
def cacheDir : IO System.FilePath := do
  if let some d := ← IO.getEnv "IMPRIMATUR_CACHE" then return d
  if let some d := ← IO.getEnv "XDG_CACHE_HOME" then return (d : System.FilePath) / "imprimatur"
  let home := (← IO.getEnv "HOME").getD "."
  return (home : System.FilePath) / ".cache" / "imprimatur"

/-- The extractor for a toolchain, in the cache: the cache holds, per
toolchain, a copy of the extractor's package (`extract/`) and of the bundle
package it requires by path (`bundle/`, as `../bundle`), built there. -/
def cachedExtractor (version : String) : IO System.FilePath := do
  return (← cacheDir) / "toolchains" / version / "extract" / ".lake" / "build" / "bin" / "imprimatur-export"

/-- The extractor's sources: `IMPRIMATUR_SOURCE`, or `extract/` in the
repository this program was built in. -/
def sourceDir : IO System.FilePath := do
  if let some d := ← IO.getEnv "IMPRIMATUR_SOURCE" then return d
  return (← IO.appDir) / ".." / ".." / ".." / ".." / "extract"

/-- The bundle package's sources: `bundle/` beside the extractor's, as
`extract/lakefile.toml` requires it. -/
def bundleSourceDir : IO System.FilePath := do
  return (← sourceDir) / ".." / "bundle"

/-- Whether a source file or directory is left out of the install: the
build directory and the tests. -/
def skipSource (name : String) : Bool := name == ".lake" || name == "test"

/-- Copy a directory tree, leaving out `.lake` and `test`. -/
partial def copySources (src dst : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dst
  for e in ← src.readDir do
    if skipSource e.fileName then continue
    if ← e.path.isDir then copySources e.path (dst / e.fileName)
    else IO.FS.writeBinFile (dst / e.fileName) (← IO.FS.readBinFile e.path)

/-- The files of a source tree, as `copySources` copies them: each with its
path relative to the tree. -/
partial def sourceFiles (dir : System.FilePath) (rel : String := "") :
    IO (Array (String × ByteArray)) := do
  let mut out := #[]
  for e in ← dir.readDir do
    if skipSource e.fileName then continue
    let r := if rel.isEmpty then e.fileName else rel ++ "/" ++ e.fileName
    if ← e.path.isDir then out := out ++ (← sourceFiles e.path r)
    else out := out.push (r, ← IO.FS.readBinFile e.path)
  return out

/-- A digest of the extractor's sources at `dir` and the bundle package's at
`bundleDir`: the files `copySources` copies, each under its package's name,
in path order, each with its contents. It stamps an install, and a run
compares it with the sources at hand (#86). -/
def sourcesDigest (dir bundleDir : System.FilePath) : IO String := do
  let files := ((← sourceFiles dir "extract") ++ (← sourceFiles bundleDir "bundle")).qsort (·.1 < ·.1)
  let bytes := files.foldl (fun acc (r, b) => acc ++ (r ++ "\n").toUTF8 ++ b ++ "\n".toUTF8) ByteArray.empty
  return Sha256.hex (Sha256.hash bytes)

/-- Whether the extractor's sources, and the bundle package's beside them,
are at `src`. -/
def sourcesPresent (src : System.FilePath) : IO Bool := do
  return (← (src / "Imprimatur.lean").pathExists) && (← (src / ".." / "bundle" / "lakefile.toml").pathExists)

/-- The stamp of a cached extractor: the digest of the sources it was built
from, beside its `lean-toolchain`. -/
def stampFile (version : String) : IO System.FilePath := do
  return (← cacheDir) / "toolchains" / version / "sources.sha256"

/-- Clear a directory of all but `.lake` and the entries named in `keep`. -/
def clearSources (dst : System.FilePath) (keep : List String := []) : IO Unit := do
  unless ← dst.pathExists do return
  for e in ← dst.readDir do
    if e.fileName == ".lake" || keep.contains e.fileName then continue
    if ← e.path.isDir then IO.FS.removeDirAll e.path else IO.FS.removeFile e.path

/-- Clear a toolchain's install at `dst` of its copied sources, keeping the
build directories of its two packages, `extract/.lake` and `bundle/.lake`,
so that the build after it is incremental. A cache of the layout before the
bundle package had the extractor's sources at the top: those go too, but
not the two packages' directories, whose build directories are inside them. -/
def clearInstall (dst : System.FilePath) : IO Unit := do
  clearSources dst ["extract", "bundle"]
  clearSources (dst / "extract")
  clearSources (dst / "bundle")

/-- `imprimatur toolchain install VERSION`: build the extractor for a
toolchain into the cache (DESIGN §6.3 A), if the toolchain is one imprimatur
supports (`Imprimatur.Toolchain`, DESIGN §13). The sources of the extractor's
package and of the bundle package are copied afresh, side by side as the
repository has them; the build directories stay, so a rebuild is
incremental. The stamp is written last, so a failed build leaves none. -/
def installToolchain (version : String) : ExceptT String IO String := do
  let version := toolchainVersion version
  -- Outside the supported range (DESIGN §13): refuse, naming the range,
  -- unless the environment says to try it. The check's error is this one's.
  ExceptT.mk (Toolchain.checkUnlessAllowed version)
  let src ← (sourceDir : IO _)
  let bundleSrc ← (bundleSourceDir : IO _)
  unless ← (sourcesPresent src : IO _) do
    throw s!"the extractor's sources are not at {src}, with the bundle package beside them; \
      set IMPRIMATUR_SOURCE to imprimatur's extract/ directory"
  let dst := (← (cacheDir : IO _)) / "toolchains" / version
  clearInstall dst
  let digest ← (sourcesDigest src bundleSrc : IO _)
  copySources src (dst / "extract")
  copySources bundleSrc (dst / "bundle")
  IO.FS.writeFile (dst / "extract" / "lean-toolchain") s!"leanprover/lean4:{version}\n"
  IO.FS.writeFile (dst / "bundle" / "lean-toolchain") s!"leanprover/lean4:{version}\n"
  discard <| lake (dst / "extract") #["build", "-q", "imprimatur-export"]
  IO.FS.writeFile (← (stampFile version : IO _)) (digest ++ "\n")
  return s!"imprimatur: the extractor for Lean {version} is in {dst}\n"

/-- Whether the cached extractor for `version` was built from other sources
than those at hand (#86): its stamp differs from their digest, or it has
none. Without sources at hand there is nothing to compare, and it is used
as it is. -/
def extractorStale (version : String) : IO Bool := do
  let src ← sourceDir
  unless ← sourcesPresent src do return false
  let stamp ← stampFile version
  let recorded ← if ← stamp.pathExists then pure (← IO.FS.readFile stamp).trimAscii.toString else pure ""
  return recorded != (← sourcesDigest src (← bundleSourceDir))

/-- The views the document asks for `key`, if it uses it. -/
def docViews (doc : Doc) (key : String) : Option (Array String) := Id.run do
  let mut vs : Array String := #[]
  for f in doc.files do
    for it in f.scan.items do
      if (it.kind == .block || it.kind == .inline) && it.key == key then
        let v := itemView doc.cfg it
        unless vs.contains v do vs := vs.push v
  return if vs.isEmpty then none else some vs

/-- The timing log of a run with `--timing`, relative to `root`. -/
def timingFile : String := ".imprimatur/timing.jsonl"

/-- Record a phase of the splicer's in the timing log, if there is one. -/
def timingEvent (root : System.FilePath) (a : Args) (phase : String) (ms : Nat) : IO Unit := do
  unless a.timing do return
  let h ← IO.FS.Handle.mk (root / timingFile) .append
  h.putStrLn s!"\{\"at\": \"splice\", \"phase\": \"{phase}\", \"ms\": {ms}}"

/-- The summary of the timing log, if there is one, for the end of the output. -/
def timingSummary (root : System.FilePath) (a : Args) : IO String := do
  unless a.timing do return ""
  let text ← IO.FS.readFile (root / timingFile)
  return Timing.summary text timingFile

/-- The validation log of a run with `--log`, relative to `root`. -/
def logFile : String := ".imprimatur/validation.jsonl"

/-- The counts of the validation log, if there is one, for the end of the output. -/
def logSummary (root : System.FilePath) (a : Args) : IO String := do
  unless a.log do return ""
  let text ← if ← (root / logFile).pathExists then IO.FS.readFile (root / logFile) else pure ""
  return ValidationLog.summary text logFile

/-- External mode's extractor (DESIGN §6.3 A): the one cached for the host's
toolchain, built now if there is none, or built again if it was built from
other sources than this imprimatur's (#86), unless `--no-install`; announced
on stderr at once, since it takes a while. None in the other modes. -/
def externalExtractor (cfg : Config) (leanDir : System.FilePath) (a : Args) :
    ExceptT String IO (Option System.FilePath) := do
  unless cfg.mode == "external" do return none
  let tcFile := leanDir / "lean-toolchain"
  unless ← tcFile.pathExists do throw s!"{cfg.leanProject} has no lean-toolchain file"
  let version := toolchainVersion (← IO.FS.readFile tcFile)
  let exe ← cachedExtractor version
  let install := s!"imprimatur toolchain install {version}"
  if !(← exe.pathExists) then
    if a.noInstall then throw s!"no extractor for Lean {version}; run: {install}"
    IO.eprintln s!"imprimatur: no extractor for Lean {version}; building one in \
      {← (cacheDir : IO _)}, once per version ({install} does it ahead of time)"
    IO.eprint (← installToolchain version)
  else if ← extractorStale version then
    if a.noInstall then
      IO.eprintln s!"imprimatur: warning: the extractor for Lean {version} was built from other \
        sources than this imprimatur; run: {install}"
    else
      IO.eprintln s!"imprimatur: the extractor for Lean {version} was built from other sources \
        than this imprimatur; rebuilding it in {← (cacheDir : IO _)}"
      IO.eprint (← installToolchain version)
  return some exe

/-- The bundle a command reads: the one `--bundle` names, or the last one
built, `.imprimatur/bundle.json`; with whether it holds its transcript and
environment, which a bundle from an earlier imprimatur, or from the
extractor run without `--judgements`, does not. -/
def bundleToRead (root : System.FilePath) (a : Args) : ExceptT String IO (System.FilePath × Bool) := do
  let work := root / ".imprimatur"
  IO.FS.createDirAll work
  let shown := a.bundle.getD ".imprimatur/bundle.json"
  let file := match a.bundle with
    | some f => root / f
    | none => work / "bundle.json"
  unless ← file.pathExists do
    throw s!"no bundle at {shown}: run imprimatur build first"
  let text ← (IO.FS.readFile file : IO String)
  match Bundle.parse text with
  | .ok b => return (← IO.FS.realPath file, b.environment.isSome)
  | .error e => throw s!"{shown}: {e}"

/-- What a command that needs the transcript says of a bundle without one. -/
def noTranscript (a : Args) (what : String) : String :=
  s!"{a.bundle.getD ".imprimatur/bundle.json"} holds no transcript of Lean's answers, so {what}: \
    run imprimatur build, which writes the bundle with it"

/-- `imprimatur audit`: run the extractor in audit mode on the last bundle,
`.imprimatur/bundle.json`, or on the one `--bundle` names: in the
development, it compares the bundle's environment with the Lean, asks the
transcript's questions again, computes the verdicts again, and judges again
what the bundle records of Lean's verdicts on each formula (phases B and
J); with `--recheck`, the development's constants go through Lean's kernel
again; and prints what disagrees (DESIGN §18.4,
docs/verified-extraction.md). A bundle without its transcript is refused:
the extractor would judge its formulas again and nothing more, and a clean
exit would pass for the whole audit. Nothing is written but the requests,
which carry the settings. The exit code is the extractor's: 1 when anything
disagrees. -/
def runAudit (root : System.FilePath) (a : Args) : ExceptT String IO (UInt32 × String) := do
  let cfgFile := a.config.getD "imprimatur.toml"
  let cfgText ← (IO.FS.readFile (root / cfgFile) : IO String)
  let cfg ← match Config.parse cfgText with
    | .ok c => pure c
    | .error e => throw s!"{cfgFile}: {e}"
  let doc ← (Doc.loadIO cfg root : IO Doc)
  if cfg.imports.isEmpty && doc.manifests.all (·.solutionModule.isNone) then
    throw s!"{cfgFile}: set imports, the Lean modules to read declarations from"
  if hasErrors doc.diags then
    return (1, "\n".intercalate (doc.diags.map (·.render)).toList ++ "\n")
  let (bundle, whole) ← bundleToRead root a
  unless whole do throw (noTranscript a "the audit would be of its formulas alone")
  let workAbs ← IO.FS.realPath (root / ".imprimatur")
  let reqs := workAbs / "requests.json"
  writeAtomic reqs (requests doc none)
  let leanDir := root / cfg.leanProject
  unless ← leanDir.pathExists do throw s!"lean_project {cfg.leanProject} does not exist"
  let external ← externalExtractor cfg leanDir a
  let args := #["--requests", reqs.toString, "--audit", bundle.toString,
    "--base", (← IO.FS.realPath root).toString] ++ (if a.recheck then #["--recheck"] else #[])
  let lakeArgs := match external with
    | some exe => #["env", exe.toString] ++ args
    | none => #["exe", "imprimatur-export"] ++ args
  let out ← IO.Process.output { cmd := "lake", args := lakeArgs, cwd := leanDir }
  let code : UInt32 := if out.exitCode == 0 then 0 else if out.exitCode == 1 then 1 else 2
  return (code, out.stdout ++ (if out.stderr.isEmpty then "" else out.stderr))

/-- `imprimatur replay`: render every entry's views of the last bundle,
`.imprimatur/bundle.json`, or of the one `--bundle` names, again over a host
that answers only from the bundle's transcript, and compare
(`imprimatur-export --replay`; docs/verified-extraction.md, phase F). For
finding what differs, view by view: the verifier runs the same replay, and
the audit runs the views again with Lean answering. Nothing is exported, and
nothing written but the requests. Prints what differs and one line of
counts; the exit code is the extractor's: 1 when anything differs or a
judgement is missing. -/
def runReplay (root : System.FilePath) (a : Args) : ExceptT String IO (UInt32 × String) := do
  let cfgFile := a.config.getD "imprimatur.toml"
  let cfgText ← (IO.FS.readFile (root / cfgFile) : IO String)
  let cfg ← match Config.parse cfgText with
    | .ok c => pure c
    | .error e => throw s!"{cfgFile}: {e}"
  let doc ← (Doc.loadIO cfg root : IO Doc)
  if cfg.imports.isEmpty && doc.manifests.all (·.solutionModule.isNone) then
    throw s!"{cfgFile}: set imports, the Lean modules to read declarations from"
  if hasErrors doc.diags then
    return (1, "\n".intercalate (doc.diags.map (·.render)).toList ++ "\n")
  let (bundle, whole) ← bundleToRead root a
  unless whole do throw (noTranscript a "there is nothing to replay from")
  let workAbs ← IO.FS.realPath (root / ".imprimatur")
  let reqs := workAbs / "requests.json"
  writeAtomic reqs (requests doc none)
  let leanDir := root / cfg.leanProject
  unless ← leanDir.pathExists do throw s!"lean_project {cfg.leanProject} does not exist"
  let external ← externalExtractor cfg leanDir a
  let base := (← IO.FS.realPath root).toString
  let args := #["--requests", reqs.toString, "--replay", bundle.toString, "--base", base]
  let lakeArgs := match external with
    | some exe => #["env", exe.toString] ++ args
    | none => #["exe", "imprimatur-export"] ++ args
  let out ← IO.Process.output { cmd := "lake", args := lakeArgs, cwd := leanDir }
  let code : UInt32 := if out.exitCode == 0 then 0 else if out.exitCode == 1 then 1 else 2
  return (code, out.stdout ++ (if out.stderr.isEmpty then "" else out.stderr))

/-- Load the document, write requests (all of the document's, or `only`
one key's), and run the extractor. Returns the bundle's path relative to
`root`, and the extractor's warnings; or, if the document has errors, those
as `Except.error` of the exit code and report. -/
def runExport (root : System.FilePath) (a : Args) (only : Option (String × Array String) := none) :
    ExceptT String IO (Except (UInt32 × String) (Doc × String × String)) := do
  let cfgFile := a.config.getD "imprimatur.toml"
  let cfgText ← (IO.FS.readFile (root / cfgFile) : IO String)
  let cfg ← match Config.parse cfgText with
    | .ok c => pure c
    | .error e => throw s!"{cfgFile}: {e}"
  let tScan ← IO.monoMsNow
  let doc ← (Doc.loadIO cfg root : IO Doc)
  let scanMs := (← IO.monoMsNow) - tScan
  if cfg.imports.isEmpty && doc.manifests.all (·.solutionModule.isNone) then
    throw s!"{cfgFile}: set imports, the Lean modules to read declarations from"
  if hasErrors doc.diags then
    return .error (1, "\n".intercalate (doc.diags.map (·.render)).toList ++ "\n")
  let work := root / ".imprimatur"
  IO.FS.createDirAll work
  let workAbs ← IO.FS.realPath work
  let reqs := workAbs / "requests.json"
  let bundle := workAbs / "bundle.json"
  -- A run's timing log starts empty; the extractor appends to it.
  let timing := workAbs / "timing.jsonl"
  let mut env : Array (String × Option String) ← if a.timing then do
      if ← timing.pathExists then IO.FS.removeFile timing
      timingEvent root a "scan" scanMs
      pure #[("IMPRIMATUR_TIMING", some timing.toString)]
    else pure #[]
  -- So does its validation log, which the extractor alone writes.
  if a.log then
    let log := workAbs / "validation.jsonl"
    if ← log.pathExists then IO.FS.removeFile log
    env := env.push ("IMPRIMATUR_VALIDATION_LOG", some log.toString)
  let only := only.map fun (k, vs) =>
    (k, if vs.isEmpty then (docViews doc k).getD #["math"] else vs)
  writeAtomic reqs (requests doc only)
  let leanDir := root / cfg.leanProject
  unless ← leanDir.pathExists do throw s!"lean_project {cfg.leanProject} does not exist"
  -- Before the export phase is timed, so that a first run's build does not
  -- count as export.
  let external ← externalExtractor cfg leanDir a
  -- With the transcript and the environment (`--judgements`): the bundle a
  -- build writes is the one the audit and the verifier take.
  let exportArgs := #["--requests", reqs.toString, "--out", bundle.toString,
    "--base", (← IO.FS.realPath root).toString, "--judgements"]
  let tExport ← IO.monoMsNow
  -- The verified checker (DESIGN §7.8) reads the modules the extractor
  -- imports, alongside it, once they are built: the export phase is the
  -- wait for both.
  let modules := doc.manifests.foldl (fun acc m => match m.solutionModule with
    | some sm => if acc.contains sm then acc else acc.push sm
    | none => acc) cfg.imports
  let startChecker : IO (Option (Task (Except IO.Error (Except String (Checker × Bool × Checker.Times) × Nat)))) :=
    match cfg.checker with
    | some tool => if a.noChecker then pure none else
      some <$> IO.asTask do
        let t0 ← IO.monoMsNow
        let r ← (Checker.run leanDir workAbs tool modules).run
        return (r, (← IO.monoMsNow) - t0)
    | none => pure none
  let (exportOut, checking) ← match external with
    | some exe =>
      -- External mode (DESIGN §6.3 A): the cached extractor runs under the
      -- host's `lake env`. Nothing in the host changes, and the host is not
      -- built: it must be built already.
      let checking ← startChecker
      pure (← lake leanDir (#["env", exe.toString] ++ exportArgs) env, checking)
    | none => do
      -- In-project and sidecar modes: the package requires imprimatur.
      let modules := doc.manifests.foldl (fun acc m =>
        (match m.solutionModule with | some sm => acc.push sm | none => acc) |>
        fun acc => match m.challengeModule with | some cm => acc.push cm | none => acc) cfg.imports
      discard <| lake leanDir (#["build", "-q"] ++ modules)
      let checking ← startChecker
      pure (← lake leanDir (#["exe", "imprimatur-export"] ++ exportArgs) env, checking)
  -- The checker's verdict goes into the bundle, and one line to the console.
  let mut notes := ""
  if let some t := checking then
    let ((c, kept, times), ms) ← match ← IO.wait t with
      | .ok (.ok r, ms) => pure (r, ms)
      | .ok (.error e, _) => throw e
      | .error e => throw s!"{e}"
    if a.timing then
      -- One event: the whole wait, and its two halves when it was not kept.
      let h ← IO.FS.Handle.mk (root / timingFile) .append
      h.putStrLn s!"\{\"at\": \"checker\", \"phase\": \"{c.tool}\", \"ms\": {ms}, \"kept\": {kept}, \
        \"leanexport_ms\": {times.export_ms}, \"check_ms\": {times.check_ms}}"
    let text ← (IO.FS.readFile bundle : IO String)
    let b ← match Bundle.parse text with
      | .ok b => pure b
      | .error e => throw s!"{bundle}: {e}"
    writeAtomic bundle (Bundle.render { b with checker := some c })
    notes := s!"checker: {c.report}{if kept then " (from the last run; the development is unchanged)" else ""}\n"
  timingEvent root a "export" ((← IO.monoMsNow) - tExport)
  -- Only warnings are of interest: the extractor's, and Lean's about the
  -- notation files it elaborates (`file:line:col: warning: …`).
  let warnings := (exportOut.splitOn "\n").filter fun l =>
    l.startsWith "imprimatur-export: warning" || (l.splitOn ": warning: ").length > 1
  let rel := (bundle.toString.drop ((← IO.FS.realPath root).toString.length + 1)).toString
  return .ok (doc, rel, notes ++ String.join (warnings.map (· ++ "\n")))

/-- The whole flow: export, then the splicer's `apply`, `check` or `accept`. -/
def flow (root : System.FilePath) (a : Args) : ExceptT String IO (UInt32 × String) := do
  match ← runExport root a with
  | .error r => return r
  | .ok (_, rel, warnings) =>
    let t0 ← IO.monoMsNow
    let (code, out) ← (Cli.run (cliArgs a rel) root : IO _)
    timingEvent root a (if a.command == "build" then "apply" else a.command) ((← IO.monoMsNow) - t0)
    return (code, warnings ++ out ++ (← timingSummary root a) ++ (← logSummary root a))
where
  /-- The splicer's arguments for the same run. -/
  cliArgs (a : Args) (bundle : String) : List String :=
    (match a.config with | some c => ["--config", c] | none => []) ++
    [if a.command == "build" then "apply" else a.command, "--bundle", bundle] ++
    a.keys.toList ++ (if a.all then ["--all"] else []) ++
    (a.force.toList.flatMap (["--force", ·])) ++
    (if a.keepStale then ["--keep-stale"] else []) ++
    (if a.noChecker then ["--no-checker"] else []) ++
    (a.renames.toList.flatMap fun (o, n) => ["--rename-slot", s!"{o}={n}"]) ++
    (match a.profile with | some p => ["--profile", p] | none => []) ++
    (match a.commit with | some c => ["--commit", c] | none => []) ++
    (if a.diff then ["--diff"] else []) ++
    (match a.failMsg with | some m => ["--check-fail-msg", m] | none => [])

/-- `imprimatur show KEY [--view VIEW]...`: one key's renderings, with the
problems translation validation found in each, and its trust status. For
working on notation (DESIGN §12): nothing in the document is written. -/
def «show» (root : System.FilePath) (a : Args) : ExceptT String IO (UInt32 × String) := do
  let some key := a.keys[0]? | throw "show takes a key: imprimatur show KEY [--view VIEW]"
  match ← runExport root a (some (key, a.views)) with
  | .error r => return r
  | .ok (doc, rel, warnings) =>
    -- The views asked for, as `runExport` asked for them; the extractor adds
    -- `lean` and `meta` to every key, which are not shown unless asked for.
    let wanted := if a.views.isEmpty then (docViews doc key).getD #["math"] else a.views
    let text ← (IO.FS.readFile (root / rel) : IO String)
    let bundle ← match Bundle.parse text with
      | .ok b => pure b
      | .error e => throw s!"{rel}: {e}"
    let some e := bundle.find? key | return (1, s!"{key}: no declaration or group with this name\n")
    let mut out := warnings
    let mut problems := 0
    for (view, tex) in e.statement.views.filter (wanted.contains ·.1) do
      out := out ++ s!"== {key} ({view})\n{tex}\n"
      for p in e.statement.problems view do
        problems := problems + 1
        out := out ++ s!"  {if p.startsWith "category: " then "error" else "warning"}: {p}\n"
    for (view, err) in e.statement.errors do
      problems := problems + 1
      out := out ++ s!"== {key} ({view})\n  error: {err}\n"
    unless e.verdict.axioms.isEmpty do out := out ++ s!"axioms: {", ".intercalate e.verdict.axioms.toList}\n"
    if e.verdict.usesSorry then out := out ++ "uses sorry\n"
    let n := (e.statement.views.filter (wanted.contains ·.1)).size
    return (if e.statement.errors.isEmpty then 0 else 1,
      out ++ s!"show: {n} view{if n == 1 then "" else "s"}, {problems} problem{if problems == 1 then "" else "s"}\n" ++
        (← timingSummary root a) ++ (← logSummary root a))

/-- The verifier's executable: `IMPRIMATUR_VERIFY`, or `imprimatur-verify`
as built in `model/` of the repository this program was built in. It is a
program of its own, in the package that holds its theorem, so that a reader
can run it with nothing else of imprimatur. -/
def verifierExe : IO System.FilePath := do
  if let some f := ← IO.getEnv "IMPRIMATUR_VERIFY" then return f
  return (← IO.appDir) / ".." / ".." / ".." / ".." / "model" / ".lake" / "build" / "bin" / "imprimatur-verify"

/-- `imprimatur certify`: the four steps that close the chain before a
release, in order, stopping at the first that fails: `build` (left out
under `--no-build`); the splicer's `check` of the document against the
bundle just built, which must report nothing, a warning included, as the
verifier requires; `audit`, of that bundle in the development (with
`--recheck` if given); and `imprimatur-verify`, on the files. It is a
wrapper and no check of its own: each step is the command's own code, and
the last is the verifier's executable, the function its theorem is of
(`Imprimatur.Model.verifyAt_sound`). Each step's report is printed under
its name, then one verdict. The exit code is 0 exactly when all four pass;
otherwise the failing step's, and 2 when the verifier is not built. -/
def certify (root : System.FilePath) (a : Args) : ExceptT String IO (UInt32 × String) := do
  let bundle := ".imprimatur/bundle.json"
  let cfgArgs := match a.config with | some c => ["--config", c] | none => []
  let mut out := ""
  let failed (out : String) (step : String) (code : UInt32) : UInt32 × String :=
    (if code == 0 then 1 else code, out ++ s!"certify: failed at {step}\n")
  -- Found before anything runs, so that a missing verifier costs no build.
  let verifier ← verifierExe
  unless ← verifier.pathExists do
    throw s!"the verifier is not built at {verifier}: run `lake build imprimatur-verify` in model/ of \
      imprimatur's sources, or set IMPRIMATUR_VERIFY to the executable"
  unless a.noBuild do
    let (code, o) ← flow root { a with command := "build", bundle := none }
    out := out ++ "== build\n" ++ o
    if code != 0 then return failed out "build" code
  let (code, o) ← (Cli.run (cliArgs cfgArgs bundle) root : IO _)
  out := out ++ "== check\n" ++ o
  if code != 0 then return failed out "check" code
  unless (o.splitOn "\n").contains "check: 0 stale, 0 errors, 0 warnings" do
    return failed out "check: the verifier accepts a document of which check reports nothing" 1
  let (code, o) ← runAudit root { a with bundle := none }
  out := out ++ "== audit\n" ++ o
  if code != 0 then return failed out "audit" code
  let args := #["--root", (← IO.FS.realPath root).toString, "--bundle", (← IO.FS.realPath (root / bundle)).toString,
      "--explain"] ++
    (match a.config with | some c => #["--config", c] | none => #[]) ++
    a.macros.flatMap (#["--macro", ·])
  let v ← IO.Process.output { cmd := verifier.toString, args }
  out := out ++ "== verify\n" ++ v.stdout ++ v.stderr
  if v.exitCode != 0 then return failed out "verify" (if v.exitCode == 1 then 1 else 2)
  return (0, out ++ s!"certify: {if a.noBuild then "" else "build, "}check, audit and verify passed\n")
where
  /-- The splicer's `check` of the document against the bundle. -/
  cliArgs (cfgArgs : List String) (bundle : String) : List String :=
    cfgArgs ++ ["check", "--bundle", bundle] ++ (if a.noChecker then ["--no-checker"] else [])

/-- `imprimatur complete`: whether each text of the paper fixes its statement
(docs/completion.md). The extractor writes the document's tables beside the bundle, which
must be built already; and the verifier, `imprimatur-verify --tables`, checks the paper, the
bundle and the tables together. The theorem is `Imprimatur.Model.fixesAt_sound`. The exit
code is the verifier's. -/
def complete (root : System.FilePath) (a : Args) : ExceptT String IO (UInt32 × String) := do
  let verifier ← verifierExe
  unless ← verifier.pathExists do
    throw s!"the verifier is not built at {verifier}: run `lake build imprimatur-verify` in model/ of \
      imprimatur's sources, or set IMPRIMATUR_VERIFY to the executable"
  let cfgFile := a.config.getD "imprimatur.toml"
  let cfg ← match Config.parse (← (IO.FS.readFile (root / cfgFile) : IO String)) with
    | .ok c => pure c
    | .error e => throw s!"{cfgFile}: {e}"
  let doc ← (Doc.loadIO cfg root : IO Doc)
  if hasErrors doc.diags then
    return (1, "\n".intercalate (doc.diags.map (·.render)).toList ++ "\n")
  unless ← (root / ".imprimatur" / "bundle.json").pathExists do throw "no bundle at .imprimatur/bundle.json: run imprimatur build"
  let workAbs ← IO.FS.realPath (root / ".imprimatur")
  let reqs := workAbs / "requests.json"
  writeAtomic reqs (requests doc none)
  let leanDir := root / cfg.leanProject
  unless ← leanDir.pathExists do throw s!"lean_project {cfg.leanProject} does not exist"
  let external ← externalExtractor cfg leanDir a
  let base := (← IO.FS.realPath root).toString
  let tables := workAbs / "tables.txt"
  let args := #["--requests", reqs.toString, "--completion", tables.toString, "--base", base]
  let out ← lake leanDir (match external with
    | some exe => #["env", exe.toString] ++ args
    | none => #["exe", "imprimatur-export"] ++ args)
  let notes := (out.splitOn "\n").filter (·.startsWith "imprimatur-export: ")
  let v ← IO.Process.output { cmd := verifier.toString, args :=
    #["--root", base, "--bundle", (workAbs / "bundle.json").toString, "--tables", tables.toString, "--explain"] ++
    (match a.config with | some c => #["--config", c] | none => #[]) ++ a.macros.flatMap (#["--macro", ·]) }
  return (v.exitCode, String.join (notes.map (· ++ "\n")) ++ v.stdout ++ v.stderr)

/-- Run `imprimatur` with arguments `args` in directory `root`. -/
def run (args : List String) (root : System.FilePath) : IO (UInt32 × String) := do
  match args with
  | ["--help"] | ["-h"] | [] =>
    return (0, usage ++ "\n\nThe splicer's commands, which run no extractor:\n\n" ++ Cli.usage ++ "\n")
  | ["--version"] => return (0, s!"imprimatur {version} (supports Lean {Toolchain.supportedText})\n")
  | ["toolchain", "install", v] =>
    match ← (installToolchain v).run with
    | .ok out => return (0, out)
    | .error e => return (2, s!"error: {e}\n")
  | _ =>
  match parseArgs args with
  | .error e => return (2, s!"error: {e}\n\n{usage}\n")
  | .ok a =>
    if a.command == "show" then
      try
        match ← («show» root a).run with
        | .ok r => return r
        | .error e => return (2, s!"error: {e}\n")
      catch e => return (2, s!"error: {e}\n")
    else if a.command == "build" || ((a.command == "check" || a.command == "accept") && a.bundle.isNone) then
      try
        match ← (flow root a).run with
        | .ok r => return r
        | .error e => return (2, s!"error: {e}\n")
      catch e => return (2, s!"error: {e}\n")
    else if a.command == "audit" then
      try
        match ← (runAudit root a).run with
        | .ok r => return r
        | .error e => return (2, s!"error: {e}\n")
      catch e => return (2, s!"error: {e}\n")
    else if a.command == "certify" then
      try
        match ← (certify root a).run with
        | .ok r => return r
        | .error e => return (2, s!"error: {e}\n")
      catch e => return (2, s!"error: {e}\n")
    else if a.command == "complete" then
      try
        match ← (complete root a).run with
        | .ok r => return r
        | .error e => return (2, s!"error: {e}\n")
      catch e => return (2, s!"error: {e}\n")
    else if a.command == "replay" then
      try
        match ← (runReplay root a).run with
        | .ok r => return r
        | .error e => return (2, s!"error: {e}\n")
      catch e => return (2, s!"error: {e}\n")
    else Cli.run args root

end Splice.Wrapper
