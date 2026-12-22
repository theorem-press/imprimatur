/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean
import ImprimaturBundle.Bundle
import Imprimatur.Record
import Imprimatur.Skeleton
import Imprimatur.Entry
import Imprimatur.Environment

/-!
# The audit (`imprimatur audit`)

A bundle records what Lean judged of each formula read back: the term the
formula was rendered from, that term as the notation reads it, the one
well-typed reading's denotation, and whether the two are definitionally
equal (`Imprimatur.Record`, docs/verified-extraction.md, phase B). The
audit loads the development the bundle is about, decodes the terms from
the bundle's table, and asks Lean again: that each entry's recorded
statement is the type of the constant the key names, that each
denotation has the formula's type, and that it is definitionally equal to
the formula as read, with reducible definitions and instances unfolded,
exactly when the bundle says so. What disagrees is reported. A reader
who trusts Lean and reads the audit has what the end-to-end theorem will
give, less the adequacy proof.
-/

namespace Imprimatur.Audit

open Lean Meta

/-- What the audit found. -/
structure Report where
  /-- Entries examined. -/
  entries : Nat := 0
  /-- Statements compared with the environment's. -/
  statements : Nat := 0
  /-- Formula records read. -/
  recorded : Nat := 0
  /-- Formulas whose denotation was judged again. -/
  judged : Nat := 0
  /-- Formulas whose part was normalised again, as the notation reads it. -/
  normalised : Nat := 0
  /-- What disagrees with the bundle, or could not be checked. -/
  problems : Array String := #[]
  /-- Entries passed over, and why. -/
  skipped : Array String := #[]

/-- A formula's decoding: the table, its scope's variables, its holes. -/
structure Ctx where
  /-- The bundle's table. -/
  terms : Array Node
  /-- The scope's variables, by position. -/
  fvars : Array Expr := #[]
  /-- The holes, by name. -/
  holes : Std.HashMap String Expr := {}
  /-- The universe holes, by name. -/
  levelHoles : Std.HashMap String Level := {}

/-- An expression without its metadata nodes, which the table does not
record: they annotate elaboration and are no part of a term's meaning. -/
partial def stripMData (e : Expr) : Expr :=
  e.replace fun
    | .mdata _ b => some (stripMData b)
    | _ => none

/-- The node at an index. -/
def node (c : Ctx) (i : Nat) : MetaM Node := do
  let some n := c.terms[i]? | throwError "term {i} is not in the bundle's table of {c.terms.size}"
  return n

/-- A universe level from the table. -/
partial def level (c : Ctx) (i : Nat) : MetaM Level := do
  match ← node c i with
  | .lzero => pure .zero
  | .lsucc l => .succ <$> level c l
  | .lmax a b => return .max (← level c a) (← level c b)
  | .limax a b => return .imax (← level c a) (← level c b)
  | .lparam n => pure (.param (nameOfString n))
  | .lhole n =>
    let some l := c.levelHoles[n]? | throwError "the universe hole {n} is not declared"
    pure l
  | _ => throwError "term {i} is not a universe level"

/-- A term from the table, in a scope. The memo is one per scope: a node
decodes to one expression wherever it occurs. -/
partial def term (c : Ctx) (memo : IO.Ref (Std.HashMap Nat Expr)) (i : Nat) : MetaM Expr := do
  if let some e := (← memo.get)[i]? then return e
  let e ← match ← node c i with
    | .bvar k => pure (.bvar k)
    | .fvar k =>
      let some f := c.fvars[k]? | throwError "variable {k} is not in the formula's scope"
      pure f
    | .hole n =>
      -- A denotation's hole is the metavariable made for it; a skeleton's,
      -- named in no list, stands for anything (`Skeleton.refines`).
      match c.holes[n]? with
      | some m => pure m
      | none => pure (.mvar ⟨nameOfString n⟩)
    | .sort l => .sort <$> level c l
    | .const n ls => return .const (nameOfString n) (← ls.toList.mapM (level c))
    | .app f a => return .app (← term c memo f) (← term c memo a)
    | .lam x bi t b =>
      return .lam (Record.binderOfString x) (← term c memo t) (← term c memo b) (Record.binderInfoOf bi)
    | .pi x bi t b =>
      return .forallE (Record.binderOfString x) (← term c memo t) (← term c memo b) (Record.binderInfoOf bi)
    | .letE x t v b nonDep =>
      return .letE (Record.binderOfString x) (← term c memo t) (← term c memo v) (← term c memo b) nonDep
    | .natLit k => pure (.lit (.natVal k))
    | .strLit s => pure (.lit (.strVal s))
    | .proj s k e => return .proj (nameOfString s) k (← term c memo e)
    | _ => throwError "term {i} is a universe level, not a term"
  memo.modify (·.insert i e)
  return e

/-- Open a formula's scope, one variable at a time, and run `k` with the
context that names them. -/
partial def withScope {α : Type} (c : Ctx) (memo : IO.Ref (Std.HashMap Nat Expr)) (bs : List Binder)
    (k : Ctx → MetaM α) : MetaM α :=
  match bs with
  | [] => k c
  | b :: rest => do
    let t ← term c memo b.type
    let n := Record.binderOfString b.name
    match b.value with
    | some v =>
      let v ← term c memo v
      withLetDecl n t v fun x => withScope { c with fvars := c.fvars.push x } memo rest k
    | none =>
      withLocalDecl n (Record.binderInfoOf b.bi) t fun x =>
        withScope { c with fvars := c.fvars.push x } memo rest k

/-- The renderer's context and the grammar for a notation variant, as the
export has them, for normalising a part as the notation reads it
(`Render.normalise`). -/
def viewContext (s : Settings) (variant : Option String) : MetaM (Render.Ctx MetaM × Validate.Grammar) := do
  let used ← IO.mkRef #[]
  let ctx ← validatingCtx (← renderCtx s variant used)
  let g := Validate.notationGrammar ctx.rules variant ctx.callVars ctx.subscriptVars ctx.casesMatch
    ctx.listLiterals
  return (ctx, g)

/-- Judge one formula again: in its scope, with fresh metavariables for its
holes, the part as the notation reads it is the recorded term, the
denotation has the formula's type, is definitionally equal to the formula
as read exactly when the bundle says so, and refines the recorded
skeleton. Returns the problems, whether a denotation was judged, and
whether the part was normalised again. -/
def formula (terms : Array Node) (coe : Name → Option (Nat × Nat)) (view : Render.Ctx MetaM × Validate.Grammar)
    (key viewName : String) (f : Formula) : MetaM (Array String × Bool × Bool) := do
  let memo ← IO.mkRef {}
  let at_ := s!"{key} ({viewName}): ${f.tex}$"
  try
    withScope { terms } memo f.scope.toList fun c => do
      let mut c := c
      for n in f.levelHoles do
        c := { c with levelHoles := c.levelHoles.insert n (← mkFreshLevelMVar) }
      for (n, t) in f.holes do
        let ty ← term c memo t
        c := { c with holes := c.holes.insert n (← mkFreshExprMVar ty) }
      let normalised ← term c memo f.normalised
      let τ ← inferType normalised
      let mut problems := #[]
      -- The part as the notation reads it, computed again, is the recorded
      -- term, up to the holes the synonym equations leave open.
      let part ← term c memo f.part
      let (rctx, _) := view
      let again ← try some <$> (Render.normalise part).run rctx catch _ => pure none
      let renormalised ← match again with
        | some n' =>
          let noCoe : Name → Option (Nat × Nat) := fun _ => none
          unless Skeleton.refines noCoe n' normalised && Skeleton.refines noCoe normalised n' do
            let at' := match Skeleton.mismatch noCoe n' normalised with
              | some (a, b) => s!"; at {a} against {b}"
              | none => match Skeleton.mismatch noCoe normalised n' with
                | some (a, b) => s!"; at {b} against {a}"
                | none => ""
            problems := problems.push s!"{at_}: the part as the notation reads it, \
              {← ppExpr n'}, is not the recorded term {← ppExpr normalised}{at'}"
          pure true
        | none =>
          problems := problems.push s!"{at_}: the part could not be read by the notation again"
          pure false
      match f.denotation with
      | none =>
        if f.verdict == "validated" then
          problems := problems.push s!"{at_} is recorded as validated, with no denotation"
        return (problems, false, renormalised)
      | some di =>
        let den ← term c memo di
        let typed ← try
            check den
            isDefEq (← inferType den) τ
          catch _ => pure false
        unless typed do
          problems := problems.push s!"{at_}: the denotation is not of the formula's type"
        let agrees ← try withReducibleAndInstances (isDefEq den normalised) catch _ => pure false
        if agrees != f.agrees then
          problems := problems.push s!"{at_}: the bundle says the denotation \
            {if f.agrees then "is" else "is not"} definitionally equal to the formula; Lean says it \
            {if agrees then "is" else "is not"}"
        if f.verdict == "validated" && !(typed && f.agrees) then
          problems := problems.push s!"{at_} is recorded as validated, but not as well typed and agreeing"
        -- The denotation refines the reading's skeleton: the term before
        -- elaboration, with holes filled and coercions inserted.
        if let some si := f.skeleton then
          let skel ← term c memo si
          unless Skeleton.refines coe skel den do
            problems := problems.push s!"{at_}: the denotation does not refine the recorded skeleton"
        return (problems, true, renormalised)
  catch e => return (#[s!"{at_} could not be decoded: {← e.toMessageData.toString}"], false, false)

/-- Audit one entry: its statement against the environment's, and each
formula recorded for it. -/
def entry (terms : Array Node) (coe : Name → Option (Nat × Nat))
    (viewOf : String → MetaM (Render.Ctx MetaM × Validate.Grammar)) (key : String)
    (e : Entry (Image TeX) Verdict) : MetaM (Report → Report) := do
  let mut problems := #[]
  let mut statements := 0
  let mut recorded := 0
  let mut judged := 0
  let mut normalised := 0
  if let some si := e.statement.stmt then
    let memo ← IO.mkRef {}
    let name := e.decl.name.toName
    match (← getEnv).find? name with
    | none => problems := problems.push s!"{key}: the environment has no constant {e.decl.name}"
    | some ci =>
      try
        let t ← term { terms } memo si
        statements := statements + 1
        unless stripMData ci.type == t do
          problems := problems.push s!"{key}: the statement recorded is not the type of {e.decl.name}: \
            {← ppExpr t} against {← ppExpr ci.type}"
        unless ci.levelParams.toArray.map nameToString == e.statement.levels do
          problems := problems.push s!"{key}: the universe parameters recorded, {e.statement.levels}, \
            are not {e.decl.name}'s, {ci.levelParams}"
      catch ex => problems := problems.push s!"{key}: the statement could not be decoded: {← ex.toMessageData.toString}"
  for (view, fs) in e.statement.formulas do
    let v ← viewOf view
    for f in fs do
      recorded := recorded + 1
      let (ps, j, n) ← formula terms coe v key view f
      problems := problems ++ ps
      if j then judged := judged + 1
      if n then normalised := normalised + 1
  return fun r => { r with entries := r.entries + 1, statements := r.statements + statements,
                           recorded := r.recorded + recorded, judged := r.judged + judged,
                           normalised := r.normalised + normalised, problems := r.problems ++ problems }

/-- Audit a bundle against an environment. The core context is the
export's, with its heartbeat limit per entry. -/
def run (env : Environment) (b : Bundle (Image TeX) Verdict) (maxHeartbeats : Nat := 1000000)
    (rules : Array NotationRule := #[]) (settings : Settings := {}) : IO Report := do
  let coeTable := Skeleton.coercionTable env rules
  let coe := Skeleton.coercions coeTable
  -- The renderer's context and grammar, once per notation variant.
  let views : IO.Ref (Array (Option String × Render.Ctx MetaM × Validate.Grammar)) ← IO.mkRef #[]
  let viewOf (view : String) : MetaM (Render.Ctx MetaM × Validate.Grammar) := do
    let variant := (parseViewSpec view).variant
    if let some (_, c, g) := (← views.get).find? (·.1 == variant) then return (c, g)
    let (c, g) ← viewContext settings variant
    views.modify (·.push (variant, c, g))
    return (c, g)
  let options := Lean.maxHeartbeats.set ({} : Options) maxHeartbeats
  let coreCtx : Core.Context := {
    fileName := "<imprimatur-audit>", fileMap := default, maxHeartbeats := maxHeartbeats * 1000, options }
  let mut r : Report := {}
  if b.terms.isEmpty then
    return { r with problems := #["the bundle records no terms: rebuild it with this imprimatur \
      (imprimatur build or check), then audit it"] }
  for (key, e) in b.entries do
    if e.decl.kind == .challenge then
      r := { r with skipped := r.skipped.push s!"{key}: a challenge, exported from its own environment" }
      continue
    let act : CoreM (Report → Report) := (entry b.terms coe viewOf key e).run' {} {}
    match ← (act.toIO coreCtx { env }).toBaseIO with
    | .ok (f, _) => r := f r
    | .error ex => r := { r with entries := r.entries + 1, problems := r.problems.push s!"{key}: {ex}" }
  return r

/-- What the audit of a bundle's environment found: what differs, and a
line of counts. -/
structure EnvironmentReport where
  /-- What the development has otherwise than the bundle says. -/
  problems : Array String := #[]
  /-- Constants compared. -/
  constants : Nat := 0
  /-- Statements compared. -/
  statements : Nat := 0
  /-- Notation rules compared. -/
  rules : Nat := 0

/-- A JSON value as text, to compare: an object's fields in the order of
their names. -/
def canon (j : Json) : String := j.compress

/-- **The bundle's environment against the development's**
(docs/verified-extraction.md, phase J, the audit's checks 1 and 2). The
environment is written again from the development the audit runs in
(`Environment.encNotation`, `Environment.encDevelopment`), over the
bundle's own table of terms, for the keys and the names the bundle lists,
and compared with what the bundle holds, part by part:

1. each key states what the bundle says it states; each constant the
   bundle lists has the kind, universe parameters and type it gives (a
   term is the same when it is interned at the same index of the table), a
   definition the value, an inductive type the constructors; a name the
   bundle lists as naming nothing names nothing; and a structure's fields,
   reducibility and a coercion's shape are as listed;
2. the notation's rules, metavariable names, categories, conventions and
   styles are those of the notation modules' environment extensions, with
   the packs the bundle names.

The width, the namespaces left out of names and the two switches that are
the export's (`packLinks`, which the document's blocks decide, and
`checkSignatures`) are the paper's and the run's, not the development's:
they are taken from the bundle and not compared. -/
def environment (b : Bundle (Image TeX) Verdict) (j : Json) : MetaM EnvironmentReport := do
  let env ← getEnv
  let s ← match Environment.readSettings j with
    | .ok s => pure s
    | .error e => return { problems := #[s!"the bundle's environment does not read: {e}"] }
  -- The bundle's table: a term of the development is the bundle's when it
  -- is interned where the bundle has it.
  Record.tableRef.set (Replay.worldOf b.terms).table
  let size := b.terms.size
  let mut problems : Array String := #[]
  let get (o : Json) (k : String) : Json := (o.getObjVal? k).toOption.getD .null
  -- 2. The notation.
  let ctx ← renderCtx s none (← IO.mkRef #[])
  let flagOf (k : String) (d : Bool) : Bool := ((get (get j "styles") k).getBool?).toOption.getD d
  let ctx := { ctx with packLinks := flagOf "packLinks" ctx.packLinks,
                        checkSignatures := flagOf "checkSignatures" ctx.checkSignatures }
  let again := Json.mkObj (← Environment.encNotation ctx s.width)
  let rulesB := ((get j "rules").getArr?).toOption.getD #[]
  let rulesL := ((get again "rules").getArr?).toOption.getD #[]
  if rulesB.size != rulesL.size then
    problems := problems.push s!"the notation: the bundle has {rulesB.size} rules, the development {rulesL.size}"
  else
    for (rb, rl) in rulesB.zip rulesL do
      if canon rb != canon rl then
        problems := problems.push s!"the notation: the rule {canon (get rl "origin")} is, in the bundle, {canon rb}; \
          in the development, {canon rl}"
  for k in ["styles", "metavars", "categories", "categoryArgs", "conventions", "rulesStyles", "ruleLabels"] do
    if canon (get j k) != canon (get again k) then
      problems := problems.push s!"the notation: {k} in the bundle, {canon (get j k)}, \
        are not the development's, {canon (get again k)}"
  -- 1. The statements and the constants.
  let statedB := match (get j "statements").getObj? with
    | .ok kvs => kvs.toArray
    | .error _ => #[]
  let constsB := ((get j "constants").getArr?).toOption.getD #[]
  let nameOf (c : Json) : Name := nameOfString (((get c "name").getStr?).toOption.getD "")
  let genv ← Render.gatherEnv
  let coe := Skeleton.coercions (Skeleton.coercionTable env ctx.rules)
  let dev := Json.mkObj (← Environment.encDevelopment env genv coe (statedB.map (·.1)) (constsB.map nameOf))
  for (k, st) in statedB do
    let st' := get (get dev "statements") k
    if canon st != canon st' then
      problems := problems.push s!"{k}: the bundle says it states {canon st}; in the development it states {canon st'}"
  for (cb, cl) in constsB.zip (((get dev "constants").getArr?).toOption.getD #[]) do
    if canon cb != canon cl then
      -- A term the bundle's table does not hold is interned after it.
      let fresh (k : String) : Bool := match (get cl k).getNat? with
        | .ok i => i ≥ size
        | .error _ => false
      let what := if fresh "type" then "its type is not the term the bundle gives"
        else if fresh "value" then "its value is not the term the bundle gives"
        else s!"the bundle has {canon cb}; the development, {canon cl}"
      problems := problems.push s!"the constant {nameOf cb}: {what}"
  for (key, e) in b.entries do
    if e.decl.kind != .challenge && !statedB.any (·.1 == key) then
      problems := problems.push s!"{key}: the bundle's environment says nothing of what it states"
  return { problems, constants := constsB.size, statements := statedB.size, rules := rulesB.size }

/-- The audit of a bundle's environment, run in `env`; nothing for a bundle
that holds none. -/
def runEnvironment (env : Environment) (b : Bundle (Image TeX) Verdict) : IO (Option EnvironmentReport) := do
  let some d := b.environment | return none
  let act : CoreM EnvironmentReport := (environment b d.json).run' {} {}
  match ← (act.toIO { fileName := "<imprimatur-audit>", fileMap := default } { env }).toBaseIO with
  | .ok (r, _) => return some r
  | .error ex => return some { problems := #[s!"the bundle's environment could not be compared: {ex}"] }

/-- The report of the environment's audit: each problem, then one line of
counts. -/
def EnvironmentReport.render (r : EnvironmentReport) : String :=
  String.join (r.problems.toList.map (· ++ "\n")) ++
  s!"audit: the environment: {r.statements} statements, {r.constants} constants, {r.rules} rules compared, \
     {r.problems.size} differ\n"

/-- The notation rules in scope for an audit: the project's, and the packs
named, as the export has them. -/
def rulesFor (env : Environment) (packs : Array String) : IO (Array NotationRule) := do
  let act : CoreM (Array NotationRule) := do
    let (ps, _) ← (packRules packs).run' {} {}
    return projectRules env ++ ps
  match ← (act.toIO { fileName := "<imprimatur-audit>", fileMap := default } { env }).toBaseIO with
  | .ok (rs, _) => return rs
  | .error _ => return projectRules env

/-- The report, as `imprimatur audit` prints it: each problem, then one
line of counts. -/
def Report.render (r : Report) : String :=
  String.join (r.problems.toList.map (· ++ "\n")) ++
  String.join (r.skipped.toList.map fun s => s!"skipped: {s}\n") ++
  s!"audit: {r.entries} entries, {r.statements} statements, {r.recorded} formulas recorded, \
     {r.normalised} read by the notation again, {r.judged} judged again, {r.problems.size} disagree\n"

end Imprimatur.Audit
