/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Model.Strings
import Splice

/-!
# The verifier's shell: its arguments, gathered

`Imprimatur.Model.verifyAt` is a function of a file system and three
paths (docs/verified-extraction.md, phases I and J). This module is the
code between the files and that call, on which no theorem bears and which
is read by eye: `verifyFiles` reads the file system, as far as the
verifier reads it (`readFileSystem`), calls `verifyAt`, and returns its
answer. Nothing here loads a Lean
development or runs any of Lean's elaborator: the verifier reads three
files.
-/

namespace Imprimatur.Model

open Lean Meta

/-- Why the replay refuses a bundle, entry by entry and view by view: the
shell's report, of which no theorem is claimed. -/
def explain (I : Inputs) (permitted : Array String) (R : Transcript) (b : FileBundle) : Array String := Id.run do
  let E := metaOf I permitted b
  let mut out : Array String := #[]
  for (k, e) in b.entries do
    if entryOk I R E k e then continue
    match I.stmt k with
    | none => out := out.push s!"{k}: the key names nothing"
    | some S =>
      if let some h := e.statement.stmtHash then
        if h != E.hash S then out := out.push s!"{k}: the statement hash is not the statement's"
      if let some h := e.statement.sigHash then
        if h != E.sig S then out := out.push s!"{k}: the signature hash is not the statement's"
      for (v, t) in e.statement.views do
        let clean := decide (e.statement.problems v = #[])
        if viewOk I R E S clean v t then continue
        match viewRun I.width v S with
        | none => out := out.push s!"{k} ({v}): not a view the model computes, nor the bundle's for the statement"
        | some x =>
          match Replay.run R.env (Replay.initial R.env) (Prog.run (x.run (R.view v).ctx)) with
          | (.error msg, s') => out := out.push s!"{k} ({v}): the replay failed: {msg}{String.join (s'.logs.missing.toList.map fun q => s!"\n  no judgement in the transcript: {q}")}"
          | (.ok t', s') =>
            if t' != t then out := out.push s!"{k} ({v}): the text differs\n  bundle: {t}\n  replay: {t'}"
            else if clean && !s'.logs.problems.isEmpty then
              out := out.push s!"{k} ({v}): the bundle records no problem, the replay logs {s'.logs.problems}"
            else if !s'.logs.missing.isEmpty then
              out := out.push s!"{k} ({v}): a question was not in the transcript{String.join (s'.logs.missing.toList.map fun q => s!"\n  no judgement in the transcript: {q}")}"
            else out := out.push s!"{k} ({v}): a rules view that names what is no constructor"
  return out

/-- Where the verifier's files are. -/
structure Paths where
  /-- the paper's directory -/
  root : System.FilePath
  /-- the configuration, under `root` -/
  config : System.FilePath
  /-- the bundle, exported with its transcript and its environment (`--judgements`) -/
  bundle : System.FilePath

/-- The configuration a text parses to, or an error that names the file. -/
def configOf (c : String) : IO Splice.Config :=
  match Splice.Config.parse c with
  | .ok cfg => pure cfg
  | .error e => throw (IO.userError s!"the configuration: {e}")

/-- **The file system, as far as the verifier reads it.** The
configuration, the bundle, and each file the document loads (the
configuration's main file and those it inputs) are read once, and the
function returned answers from what was read, each text under the path it
was read at: it is the verifier's `Φ`. A configuration or a bundle that is
not there, or a configuration that does not parse, is an error here. -/
def readFileSystem (p : Paths) : IO FileSystem := do
  let c ← IO.FS.readFile (p.root / p.config)
  let json ← IO.FS.readFile p.bundle
  let cfg ← configOf c
  let table ← IO.mkRef #[((p.root / p.config).toString, some c), (p.bundle.toString, some json)]
  let _ ← Splice.Doc.load cfg fun q => do
    let f := p.root / q
    let text ← if (← f.pathExists) && !(← f.isDir) then some <$> IO.FS.readFile f else pure none
    table.modify (·.push (f.toString, text))
    return text
  let read ← table.get
  return fun q => (read.find? (·.1 == q)).bind (·.2)

/-- What differs, when the verifier answers `false`: the shell's report, of
which no theorem is claimed. -/
def report (opts : Splice.ApplyOpts) (extra : Array String) (c : String)
    (files : String → Option String) (json : String) : IO Unit := do
  let doc := docOf (← configOf c) files
  match Bundle.parse json with
  | .ok b =>
    match b.environment with
    | none => IO.println "the bundle holds no transcript and no environment: run imprimatur build, which writes them"
    | some d =>
      if let .error e := Environment.read b.terms d.json then IO.println s!"the bundle's environment: {e}"
    for l in explain (inputsOf b) doc.cfg.allowedAxioms (transcriptIn b) b do IO.println l
    for d in Splice.checkDoc doc b opts extra false do IO.println d.render
  | .error e => IO.println s!"the bundle: {e}"

/-- `report`, of the file system the verifier read. -/
def reportAt (opts : Splice.ApplyOpts) (extra : Array String) (Φ : FileSystem) (p : Paths) : IO Unit := do
  let under := Φ.under p.root.toString
  if let (some c, some json) := (under p.config.toString, Φ p.bundle.toString) then
    report opts extra c under json

/-- **The verifier, of the files.** The file system is read, as far as
the verifier reads it, and `verifyAt` is called at the paths given; `opts`
and `extra` are `check`'s defaults and the macros given. The answer is
`verifyAt`'s. -/
def verifyFiles (p : Paths) (macros : Array String) (explaining : Bool) : IO Bool := do
  -- Φ: the file system, as far as the verifier reads it: imprimatur.toml,
  -- bundle.json, and each file of the paper's TeX the configuration loads
  let Φ ← readFileSystem p
  -- opts: the options of check, at their defaults
  let opts : Splice.ApplyOpts := {}
  -- extra: the macros the paper's packages define, given on the command line
  let extra := macros
  -- the verifier, of which the theorem is: a function of Φ and three paths
  let ok := verifyAt opts extra Φ p.root.toString p.config.toString p.bundle.toString
  -- diagnostic only: say what differs; the answer stays the verifier's
  if explaining && !ok then reportAt opts extra Φ p
  return ok

end Imprimatur.Model
