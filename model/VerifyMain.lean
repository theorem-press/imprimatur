/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Model
import Splice

/-!
# `imprimatur-verify`: the verifier, as a command

The shell of `Imprimatur.Model.verify` (docs/verified-extraction.md,
phase I): it reads the configuration, the paper's files, the bundle and the
record, loads the development for what the verifier reads of it (`Inputs`),
calls `verify`, and exits 0 exactly when it answers `true`. The theorem is
`Imprimatur.Model.verify_sound`; what is read by eye is this file: that the
strings passed are the files', and that the answer printed is the
function's.

Run in the Lean project, as the extractor is (`lake env imprimatur-verify
…`), with `--root` the paper's directory.
-/

open Lean Meta Imprimatur Imprimatur.Model

/-- `--flag value`. -/
def flag (args : List String) (name : String) : Option String :=
  match args.dropWhile (· != name) with
  | _ :: v :: _ => some v
  | _ => none

/-- Every value of a repeated `--flag value`. -/
def flags : List String → String → List String
  | a :: v :: rest, name => if a == name then v :: flags rest name else flags (v :: rest) name
  | _, _ => []

/-- The usage message. -/
def usage : String :=
  "usage: imprimatur-verify --bundle bundle.json [--record record.json] [--root DIR] [--config FILE] [--lib DIR]... [--explain]"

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

/-- Entry point. -/
unsafe def main (args : List String) : IO UInt32 := do
  let some bundlePath := flag args "--bundle" | IO.eprintln usage; return 2
  let recordPath := (flag args "--record").getD bundlePath
  let root : System.FilePath := (flag args "--root").getD "."
  let cfgFile := (flag args "--config").getD "imprimatur.toml"
  let c ← IO.FS.readFile (root / cfgFile)
  let cfg ← match Splice.Config.parse c with
    | .ok cfg => pure cfg
    | .error e => IO.eprintln s!"imprimatur-verify: {cfgFile}: {e}"; return 2
  -- The paper's files, each read once: the verifier's `files`.
  let table ← IO.mkRef (#[] : Array (String × Option String))
  let _ ← Splice.Doc.load cfg fun p => do
    let f := root / p
    let r ← if (← f.pathExists) && !(← f.isDir) then some <$> IO.FS.readFile f else pure none
    table.modify (·.push (p, r))
    return r
  let tbl ← table.get
  let files : String → Option String := fun p => (tbl.find? (·.1 == p)).bind (·.2)
  let doc := docOf cfg files
  let s ← IO.FS.readFile bundlePath
  let r ← IO.FS.readFile recordPath
  -- What the verifier reads of the environment, with the document's settings.
  let settings ← match parseRequests (Splice.requests doc) with
    | .ok (st, _) => pure st
    | .error e => IO.eprintln s!"imprimatur-verify: the document's requests: {e}"; return 2
  Lean.initSearchPath (← Lean.findSysroot)
  Lean.searchPathRef.modify (· ++ (flags args "--lib").map System.FilePath.mk)
  let load : IO Environment :=
    if settings.notationFiles.isEmpty then Compat.importPrivate settings.imports
    else Compat.elaborateNotation (settings.notationFiles.map fun f => root / System.FilePath.mk f) settings.imports
      (names := settings.notationFiles)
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
  let I : Inputs :=
    { width := settings.width, stmt := stmtOf env,
      base := fun v => ((ctxs.find? (·.1 == (parseViewSpec v).variant)).map (·.2)).getD dflt }
  let opts : Splice.ApplyOpts := {}
  let extra : Array String := (flags args "--macro").toArray
  -- The verifier.
  let ok := verify I opts extra c files s r
  if ok then
    IO.println "verify: true"
    return 0
  if args.contains "--explain" then
    match Bundle.parse s, Bundle.parse r with
    | .ok b, .ok rb =>
      for l in explain I doc.cfg.allowedAxioms (recordOf I rb.terms rb.judgements) b do IO.println l
      for d in Splice.checkDoc doc b opts extra false do IO.println d.render
    | .error e, _ => IO.println s!"{bundlePath}: {e}"
    | _, .error e => IO.println s!"{recordPath}: {e}"
  IO.println "verify: false"
  return 1
