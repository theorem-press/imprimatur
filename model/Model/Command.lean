/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Model.Strings
import Splice

/-!
# The verifier's shell: its arguments, gathered

`Imprimatur.Model.verify` is a function of strings
(docs/verified-extraction.md, phases I and J). This module is the code
between the files and that call, on which no theorem bears and which is
read by eye: `verifyFiles` reads each argument, calls `verify`, and returns
its answer. The strings are the files' own text, and `readFiles` is the
paper's files as a function of their paths. Nothing here loads a Lean
development or runs any of Lean's elaborator: the verifier reads three
files.
-/

namespace Imprimatur.Model

open Lean Meta

/-- Why the replay refuses a bundle, entry by entry and view by view: the
shell's report, of which no theorem is claimed. -/
def explain (I : Inputs) (permitted : Array String) (R : Record) (b : FileBundle) : Array String := Id.run do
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
          | (.error msg, s') => out := out.push s!"{k} ({v}): the replay failed: {msg}{String.join (s'.logs.missing.toList.map fun q => s!"\n  no judgement on record: {q}")}"
          | (.ok t', s') =>
            if t' != t then out := out.push s!"{k} ({v}): the text differs\n  bundle: {t}\n  replay: {t'}"
            else if clean && !s'.logs.problems.isEmpty then
              out := out.push s!"{k} ({v}): the bundle records no problem, the replay logs {s'.logs.problems}"
            else if !s'.logs.missing.isEmpty then
              out := out.push s!"{k} ({v}): a question was not on record{String.join (s'.logs.missing.toList.map fun q => s!"\n  no judgement on record: {q}")}"
            else out := out.push s!"{k} ({v}): a rules view that names what is no constructor"
  return out

/-- Where the verifier's files are. -/
structure Paths where
  /-- the paper's directory -/
  root : System.FilePath
  /-- the configuration, under `root` -/
  config : System.FilePath
  /-- the bundle, exported with its record and its environment (`--judgements`) -/
  bundle : System.FilePath

/-- The configuration a text parses to, or an error that names the file. -/
def configOf (c : String) : IO Splice.Config :=
  match Splice.Config.parse c with
  | .ok cfg => pure cfg
  | .error e => throw (IO.userError s!"the configuration: {e}")

/-- **The paper's files, by path.** Each file the document loads, the
configuration's main file and those it inputs, is read once, and the
function returned answers from what was read: it is the verifier's `files`,
and `docOf cfg` of it is the document the loader read. -/
def readFiles (root : System.FilePath) (c : String) : IO (String → Option String) := do
  let cfg ← configOf c
  let table ← IO.mkRef (#[] : Array (String × Option String))
  let _ ← Splice.Doc.load cfg fun p => do
    let f := root / p
    let text ← if (← f.pathExists) && !(← f.isDir) then some <$> IO.FS.readFile f else pure none
    table.modify (·.push (p, text))
    return text
  let read ← table.get
  return fun p => (read.find? (·.1 == p)).bind (·.2)

/-- What differs, when the verifier answers `false`: the shell's report, of
which no theorem is claimed. -/
def report (opts : Splice.ApplyOpts) (extra : Array String) (c : String)
    (files : String → Option String) (json : String) : IO Unit := do
  let doc := docOf (← configOf c) files
  match Bundle.parse json with
  | .ok b =>
    match b.environment with
    | none => IO.println "the bundle holds no environment: export it with its record (--judgements)"
    | some d =>
      if let .error e := Environment.read b.terms d.json then IO.println s!"the bundle's environment: {e}"
    for l in explain (inputsOf b) doc.cfg.allowedAxioms (recordIn b) b do IO.println l
    for d in Splice.checkDoc doc b opts extra false do IO.println d.render
  | .error e => IO.println s!"the bundle: {e}"

/-- **The verifier, of the files.** Each argument of `verify` is read, and
`verify` is called: the strings are the text of the configuration, of the
paper's files and of the bundle, exported with its record and its
environment; `opts` and `extra` are `check`'s defaults and the macros
given. The answer is `verify`'s. -/
def verifyFiles (p : Paths) (macros : Array String) (explaining : Bool) : IO Bool := do
  -- c: the configuration's text, imprimatur.toml as the file has it
  let c ← IO.FS.readFile (p.root / p.config)
  -- files: the paper's TeX, the text at each path the configuration loads
  let files ← readFiles p.root c
  -- json: the bundle's text, bundle.json: the renderings, Lean's answers they
  -- replay over, and the notation and constants they are renderings of
  let json ← IO.FS.readFile p.bundle
  -- opts: the options of check, at their defaults
  let opts : Splice.ApplyOpts := {}
  -- extra: the macros the paper's packages define, given on the command line
  let extra := macros
  -- the verifier, of which the theorem is: a function of these five
  let ok := verify opts extra c files json
  -- diagnostic only: say what differs; the answer stays the verifier's
  if explaining && !ok then report opts extra c files json
  return ok

end Imprimatur.Model
