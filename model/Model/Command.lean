/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Model.Strings
import Splice

/-!
# The verifier's shell: its arguments, gathered

`Imprimatur.Model.verify` is a function of four strings and of what it
reads of the development (docs/verified-extraction.md, phase I). This
module is the code between the files and that call, on which no theorem
bears and which is read by eye: `verifyFiles` gathers each argument, calls
`verify`, and returns its answer. The four strings are the files' own
text; `readFiles` is the paper's files as a function of their paths; and
`readInputs` loads the development as the export does, for what each key
names and for the renderer's context at each view.
-/

namespace Imprimatur.Model

open Lean Meta

/-- What a key states, as the export finds it (`Imprimatur.exportEntries`):
an entry's or a name's declaration, else a group, else a display. -/
def stmtOf (env : Environment) (key : String) : Option Stmt :=
  let entry := (projectEntries env).find? (·.1 == key)
  let extra := (entry.map (·.2.2)).getD #[]
  let disp := ((projectDisplays env).find? (·.1 == key)).map (·.2)
  let decl? : Option ConstantInfo := match entry, disp with
    | some (_, d, _), _ => env.find? d
    | none, some _ => none
    | none, none => env.find? (toName key)
  match decl? with
  | some c => some (.decl c extra)
  | none =>
    match (projectGroups env).find? (·.title == key), disp with
    | some g, _ => some (.group g)
    | none, some ds => some (.display ds)
    -- A key of custom or index views only names no declaration: it states
    -- nothing, which the model has as a group of no rules under its title.
    | none, none => some (.group { title := key, ctors := #[] })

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
            else out := out.push s!"{k} ({v}): a rules view that names what is no constructor"
  return out

/-- Where the verifier's files are. -/
structure Paths where
  /-- the paper's directory -/
  root : System.FilePath
  /-- the configuration, under `root` -/
  config : System.FilePath
  /-- the bundle -/
  bundle : System.FilePath
  /-- the record: a bundle's file with its judgements, which may be `bundle` -/
  record : System.FilePath
  /-- directories of compiled Lean to search, besides Lean's own -/
  libs : List System.FilePath := []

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

/-- **What the verifier reads of the development.** The environment is
loaded as the export loads it, with the settings the document's requests
give; a key states what `stmtOf` finds, and a view's base context is the
renderer's for its notation variant, one for each variant the bundle has a
view in. -/
unsafe def readInputs (p : Paths) (c : String) (files : String → Option String) (s : String) : IO Inputs := do
  let doc := docOf (← configOf c) files
  let settings ← match parseRequests (Splice.requests doc) with
    | .ok (st, _) => pure st
    | .error e => throw (IO.userError s!"the document's requests: {e}")
  Lean.initSearchPath (← Lean.findSysroot)
  Lean.searchPathRef.modify (· ++ p.libs)
  let load : IO Environment :=
    if settings.notationFiles.isEmpty then Compat.importPrivate settings.imports
    else Compat.elaborateNotation (settings.notationFiles.map fun f => p.root / System.FilePath.mk f)
      settings.imports (names := settings.notationFiles)
  let env ← load
  let coreCtx : Core.Context := { fileName := "<imprimatur-verify>", fileMap := default }
  let ctxFor (variant : Option String) : IO (Render.Ctx Prog) := do
    let act : MetaM (Render.Ctx MetaM) := do renderCtx settings variant (← IO.mkRef #[])
    let (ctx, _) ← (act.run' {} {}).toIO coreCtx { env }
    return Prog.ctxOf ctx
  let variants : Array (Option String) := match Bundle.parse s with
    | .ok (b : FileBundle) =>
      (b.entries.flatMap fun (ke : Key × Entry (Image TeX) Verdict) =>
          ke.2.statement.views.map fun (vt : View × TeX) => (parseViewSpec vt.1).variant).foldl
        (fun (a : Array (Option String)) v => if a.contains v then a else a.push v) #[none]
    | .error _ => #[none]
  let mut ctxs : Array (Option String × Render.Ctx Prog) := #[]
  for v in variants do ctxs := ctxs.push (v, ← ctxFor v)
  let dflt ← ctxFor none
  return { width := settings.width, stmt := stmtOf env,
           base := fun v => ((ctxs.find? (·.1 == (parseViewSpec v).variant)).map (·.2)).getD dflt }

/-- What differs, when the verifier answers `false`: the shell's report, of
which no theorem is claimed. -/
def report (I : Inputs) (opts : Splice.ApplyOpts) (extra : Array String) (c : String)
    (files : String → Option String) (s s' : String) : IO Unit := do
  let doc := docOf (← configOf c) files
  match Bundle.parse s, Bundle.parse s' with
  | .ok b, .ok rb =>
    for l in explain I doc.cfg.allowedAxioms (recordIn I rb) b do IO.println l
    for d in Splice.checkDoc doc b opts extra false do IO.println d.render
  | .error e, _ => IO.println s!"the bundle: {e}"
  | _, .error e => IO.println s!"the record: {e}"

/-- **The verifier, of the files.** Each argument of `verify` is gathered,
and `verify` is called: the four strings are the text of the configuration,
of the paper's files, of the bundle and of the record; `I` is read from the
development as built; `opts` and `extra` are `check`'s defaults and the
macros given. The answer is `verify`'s. -/
unsafe def verifyFiles (p : Paths) (macros : Array String) (explaining : Bool) : IO Bool := do
  -- c: the configuration's text, imprimatur.toml as the file has it
  let c ← IO.FS.readFile (p.root / p.config)
  -- files: the paper's TeX, the text at each path the configuration loads
  let files ← readFiles p.root c
  -- s: the bundle's text, whose renderings are replayed and checked against
  let s ← IO.FS.readFile p.bundle
  -- s': the record's text, read for Lean's answers only; it may be the bundle's file
  let s' ← IO.FS.readFile p.record
  -- I: the development as built: what each key names, and the notation's rules
  let I ← readInputs p c files s
  -- opts: the options of check, at their defaults
  let opts : Splice.ApplyOpts := {}
  -- extra: the macros the paper's packages define, given on the command line
  let extra := macros
  -- the verifier, of which the theorem is: a function of these seven
  let ok := verify I opts extra c files s s'
  -- diagnostic only: say what differs; the answer stays the verifier's
  if explaining && !ok then report I opts extra c files s s'
  return ok

end Imprimatur.Model
