/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Imprimatur

/-!
# `imprimatur-export`

The extractor's command line (DESIGN §12):

    imprimatur-export --requests requests.json --out bundle.json [--base DIR] [--project NAME]
    imprimatur-export --requests requests.json --audit bundle.json [--base DIR]

With `--completion FILE`, what the completion checker reads is written
(docs/completion.md), and no bundle.

With `--audit`, nothing is exported: the bundle is read, and what it
records of Lean's judgements is judged again in the development
(`Imprimatur.Audit`, docs/verified-extraction.md); the exit code is 1 when
anything disagrees.

Notation files named in the requests are relative to `--base`, the directory
of `imprimatur.toml`. It runs in the Lean project, under `lake env` or `lake exe`, so that the
project's modules are on the search path. Source paths in the bundle are
relative to the current directory.
-/

open Imprimatur

/-- The usage message. -/
def usage : String :=
  "usage: imprimatur-export --requests requests.json --out bundle.json [--base DIR] [--project NAME] [--verbose] [--judgements]\n\
   \x20      imprimatur-export [--requests requests.json] --audit bundle.json [--base DIR] [--recheck]\n\
   \x20      imprimatur-export --requests requests.json --replay bundle.json [--base DIR]\n\
   \x20      imprimatur-export --requests requests.json --drive bundle.json [--base DIR]\n\
   \x20      imprimatur-export --requests requests.json --completion FILE [--base DIR]\n\
   \x20      imprimatur-export --version"

/-- Parse `--flag value` pairs. -/
def flag (args : List String) (name : String) : Option String :=
  match args.dropWhile (· != name) with
  | _ :: v :: _ => some v
  | _ => none

/-- Entry point. -/
unsafe def main (args : List String) : IO UInt32 := do
  if args == ["--version"] then
    IO.println s!"imprimatur-export {version} (Lean {leanVersion}; supports Lean {supportedToolchains})"
    return 0
  -- Built with a toolchain outside the supported range (DESIGN §13): refuse,
  -- unless the environment says to try it.
  match ← Toolchain.checkUnlessAllowed leanVersion with
  | .error e => IO.eprintln s!"imprimatur-export: {e}"; return 2
  | .ok () => pure ()
  let audit := flag args "--audit"
  let replay := flag args "--replay"
  let driveB := flag args "--drive"
  let completion := flag args "--completion"
  let some outPath := ((((flag args "--out").orElse fun _ => audit).orElse fun _ => replay).orElse fun _ => driveB).orElse fun _ => completion
    | IO.eprintln usage; return 2
  -- The audit of a bundle that holds its environment takes the modules to
  -- import and the settings from it, whatever requests are given: it is of
  -- the bundle and the Lean (docs/verified-extraction.md, phase J).
  let held : Option Settings ← match audit with
    | none => pure none
    | some bundlePath =>
      let text ← match ← (IO.FS.readFile bundlePath).toBaseIO with
        | .ok t => pure t
        | .error e => IO.eprintln s!"imprimatur-export: cannot read {bundlePath}: {e}"; return (2 : UInt32)
      match Bundle.parse text with
      | .error e => IO.eprintln s!"imprimatur-export: {bundlePath}: {e}"; return (2 : UInt32)
      | .ok b =>
        match b.environment.map fun d => Environment.readSettings d.json with
        | some (.ok s) => pure (some s)
        | some (.error e) => IO.eprintln s!"imprimatur-export: {bundlePath}: {e}"; return (2 : UInt32)
        | none => pure none
  let (settings, reqs) ← match held, flag args "--requests", audit with
    | some s, _, _ => pure (s, #[])
    | none, some reqPath, _ =>
      let text ← match ← (IO.FS.readFile reqPath).toBaseIO with
        | .ok t => pure t
        | .error e => IO.eprintln s!"imprimatur-export: cannot read {reqPath}: {e}"; return (2 : UInt32)
      match parseRequests text with
      | .ok r => pure r
      | .error e => IO.eprintln s!"imprimatur-export: {reqPath}: {e}"; return (2 : UInt32)
    | none, none, some bundlePath =>
      IO.eprintln s!"imprimatur-export: {bundlePath} holds no environment (export it with --judgements), \
        so the audit needs --requests"
      return (2 : UInt32)
    | none, none, none => IO.eprintln usage; return 2
  if settings.imports.isEmpty && settings.notationFiles.isEmpty then
    IO.eprintln "imprimatur-export: no modules to import; set imports in imprimatur.toml"
    return 2
  -- IMPRIMATUR_TIMING=FILE logs where the time goes (`Imprimatur.Timing`).
  Timing.start
  ValidationLog.start
  Record.reset
  -- IMPRIMATUR_GATHER_DEBUG=1: compare what the gatherer and the renderer
  -- read off the term with Lean's answers, and count them at the end
  -- (`Imprimatur.ReadCheck`, docs/verified-extraction.md, phases C and D).
  let gatherDebug := (← IO.getEnv "IMPRIMATUR_GATHER_DEBUG") == some "1"
  ReadCheck.set gatherDebug
  -- `--judgements`: record every judgement Lean answers while rendering, in
  -- the bundle, for the replay (`Imprimatur.Judgements`).
  Judgements.set (args.contains "--judgements")
  Looked.reset
  let tStart ← IO.monoMsNow
  -- The host's search path (from `lake env`), then this program's own library,
  -- which a notation module may import (external mode, DESIGN §6.3 A). The
  -- host's comes first: both have a module `Main` (the host's executable, and
  -- this one), and the host's is the one a paper can cite. Lean resolves a
  -- module from the first directory holding its root as a directory or a
  -- file, so a host that carried the shared modules under `Imprimatur/`
  -- (the splicer's package before the bundle package, as the paper about
  -- imprimatur did) has an `Imprimatur/` directory and no `Imprimatur.olean`,
  -- and would shadow this program's library. Such a directory goes after it.
  -- The bundle package's modules (`ImprimaturBundle.*`), which this program
  -- imports, are built beside its package (`bundle/.lake`, as a path
  -- dependency is), in the repository and in external mode's cache alike.
  Lean.initSearchPath (← Lean.findSysroot)
  let own := (← IO.appDir) / ".." / "lib" / "lean"
  let bundle := (← IO.appDir) / ".." / ".." / ".." / ".." / "bundle" / ".lake" / "build" / "lib" / "lean"
  let shadows (p : System.FilePath) : IO Bool :=
    (· && !·) <$> (p / "Imprimatur").isDir <*> (p / "Imprimatur.olean").pathExists
  let mut plain : Lean.SearchPath := []
  let mut shadowing : Lean.SearchPath := []
  for p in (← Lean.searchPathRef.get) do
    if ← shadows p then shadowing := shadowing ++ [p] else plain := plain ++ [p]
  Lean.searchPathRef.set (plain ++ [own, bundle] ++ shadowing)
  let root ← IO.currentDir
  let main := reqs.filter (!·.key.endsWith challengeSuffix)
  -- Notation files (external mode) are elaborated, with the imports; otherwise
  -- the imports are imported.
  let base : System.FilePath := (flag args "--base").getD "."
  let load : IO Lean.Environment := Audit.development base settings
  let tLoad ← IO.monoMsNow
  -- `--replay`: render the bundle's entries again over the host that answers
  -- from the transcript, and compare (`Imprimatur.Replay`).
  if let some bundlePath := replay then
    let env ← match ← load.toBaseIO with
      | .ok env => pure env
      | .error e =>
        IO.eprintln s!"imprimatur-export: cannot import {settings.imports}: {e}\n\
          (is the Lean project built? run `lake build` in it)"
        return (1 : UInt32)
    let text ← match ← (IO.FS.readFile bundlePath).toBaseIO with
      | .ok t => pure t
      | .error e => IO.eprintln s!"imprimatur-export: cannot read {bundlePath}: {e}"; return (2 : UInt32)
    let b ← match Bundle.parse text with
      | .ok b => pure b
      | .error e => IO.eprintln s!"imprimatur-export: {bundlePath}: {e}"; return (2 : UInt32)
    -- A bundle with nothing recorded (no formula asked Lean anything) replays
    -- as well as any; one exported without `--judgements` shows up as
    -- judgements missing.
    let r ← Replay.replayBundle env b settings
    IO.print r.render
    return if r.problems.isEmpty && r.missing.isEmpty then 0 else 1
  -- `--completion`: what the completion checker reads, and no bundle
  -- (`Imprimatur.Completion`, docs/completion.md).
  if let some file := completion then
    let env ← match ← load.toBaseIO with
      | .ok env => pure env
      | .error e =>
        IO.eprintln s!"imprimatur-export: cannot import {settings.imports}: {e}\n\
          (is the Lean project built? run `lake build` in it)"
        return (1 : UInt32)
    let (n, failed) ← Completion.run env root settings main file
    for f in failed do IO.eprintln s!"imprimatur-export: not read: {f}"
    IO.println s!"imprimatur-export: {n} blocks written to {file}"
    return if failed.isEmpty then 0 else 1
  -- `--drive`: render the bundle's entries again by the driver, with Lean as
  -- the oracle, and compare (`Imprimatur.DriveRun`, docs/verified-extraction.md,
  -- phase H).
  if let some bundlePath := driveB then
    let env ← match ← load.toBaseIO with
      | .ok env => pure env
      | .error e =>
        IO.eprintln s!"imprimatur-export: cannot import {settings.imports}: {e}\n\
          (is the Lean project built? run `lake build` in it)"
        return (1 : UInt32)
    let text ← match ← (IO.FS.readFile bundlePath).toBaseIO with
      | .ok t => pure t
      | .error e => IO.eprintln s!"imprimatur-export: cannot read {bundlePath}: {e}"; return (2 : UInt32)
    let b ← match Bundle.parse text with
      | .ok b => pure b
      | .error e => IO.eprintln s!"imprimatur-export: {bundlePath}: {e}"; return (2 : UInt32)
    let r ← DriveRun.driveBundle env b settings
    IO.print (r.render.replace "replay:" "drive:")
    return if r.problems.isEmpty then 0 else 1
  -- `--audit`: the bundle against the Lean. Of a bundle that holds its
  -- environment, all of it (`Audit.auditFile`).
  if let some bundlePath := audit then
    if held.isSome then
      match ← (Audit.auditFile bundlePath base (args.contains "--recheck")).toBaseIO with
      | .ok ok => return if ok then 0 else 1
      | .error e =>
        IO.eprintln s!"imprimatur-export: cannot import {settings.imports}: {e}\n\
          (is the Lean project built? run `lake build` in it)"
        return (1 : UInt32)
    -- Of one that holds none: what it recorded of each formula, judged again.
    let env ← match ← load.toBaseIO with
      | .ok env => pure env
      | .error e =>
        IO.eprintln s!"imprimatur-export: cannot import {settings.imports}: {e}\n\
          (is the Lean project built? run `lake build` in it)"
        return (1 : UInt32)
    let text ← match ← (IO.FS.readFile bundlePath).toBaseIO with
      | .ok t => pure t
      | .error e => IO.eprintln s!"imprimatur-export: cannot read {bundlePath}: {e}"; return (2 : UInt32)
    let b ← match Bundle.parse text with
      | .ok b => pure b
      | .error e => IO.eprintln s!"imprimatur-export: {bundlePath}: {e}"; return (2 : UInt32)
    let rules ← Audit.rulesFor env settings.notationPacks
    let r ← Audit.run env b settings.maxHeartbeats rules settings
    IO.print r.render
    -- `--recheck`: the development's constants through the kernel again.
    let rk ← if args.contains "--recheck" then some <$> Audit.recheck env settings.trustedPrefixes else pure none
    if let some rk := rk then IO.print rk.render
    return if r.problems.isEmpty && (rk.map (·.problems.isEmpty)).getD true then 0 else 1
  let (entries, warnings, environment) ← match ← load.toBaseIO with
    | .ok env =>
      Timing.event "load" ((← IO.monoMsNow) - tLoad)
        [("what", Lean.toJson (if settings.notationFiles.isEmpty then "import" else "notation"))]
      let tEntries ← IO.monoMsNow
      let (es, ws) ← exportEntries env root settings main (args.contains "--verbose")
      Timing.event "entries" ((← IO.monoMsNow) - tEntries) [("count", Lean.toJson main.size)]
      -- With the transcript, what the views read of the development, for a
      -- verifier that loads none (`Imprimatur.Environment`).
      let tEnv ← IO.monoMsNow
      let (environment, ews) ← exportEnvironment env settings (es.map (·.1))
      if environment.isSome then Timing.event "environment" ((← IO.monoMsNow) - tEnv)
      pure (es, ws ++ ews, environment)
    | .error e =>
      IO.eprintln s!"imprimatur-export: cannot import {settings.imports}: {e}\n\
        (is the Lean project built? run `lake build` in it)"
      return (1 : UInt32)
  -- The main environment is no longer used, so challenge modules don't add to it.
  let tCh ← IO.monoMsNow
  let (chEntries, chWarnings) ← exportChallenges root settings reqs
  unless chEntries.isEmpty do Timing.event "challenges" ((← IO.monoMsNow) - tCh)
  for w in warnings ++ chWarnings do IO.eprintln s!"imprimatur-export: warning: {w}"
  let all := entries ++ chEntries
  let tWrite ← IO.monoMsNow
  let tmp := outPath ++ ".imprimatur-tmp"
  IO.FS.writeFile tmp (← renderBundle all (flag args "--project") environment)
  IO.FS.rename tmp outPath
  Timing.event "write" ((← IO.monoMsNow) - tWrite) [("entries", Lean.toJson all.size)]
  Timing.event "extractor" ((← IO.monoMsNow) - tStart)
  IO.println s!"imprimatur-export: {all.size} entries written to {outPath}"
  if gatherDebug then
    for l in ← ReadCheck.summary do IO.eprintln l
  return 0
