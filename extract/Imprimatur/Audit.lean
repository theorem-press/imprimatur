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
import Imprimatur.Driven
import Imprimatur.Export
import Imprimatur.Synonyms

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

/-- The bundle's environment, compared with `env`'s (`environment`), run
from `IO`. -/
def compareEnvironment (env : Environment) (b : Bundle (Image TeX) Verdict) (j : Json) : IO EnvironmentReport := do
  -- The packs' rules are derived afresh, as the export derives them
  -- (`exportEntries`): elaborating a notation file may have derived them
  -- already, in the elaborator's context, where more of their sorts are found.
  packCache.set none
  let act : CoreM EnvironmentReport := (environment b j).run' {} {}
  match ← (act.toIO { fileName := "<imprimatur-audit>", fileMap := default } { env }).toBaseIO with
  | .ok (r, _) => return r
  | .error ex => return { problems := #[s!"the bundle's environment could not be compared: {ex}"] }

/-- The audit of a bundle's environment, run in `env`; nothing for a bundle
that holds none. -/
def runEnvironment (env : Environment) (b : Bundle (Image TeX) Verdict) : IO (Option EnvironmentReport) := do
  let some d := b.environment | return none
  return some (← compareEnvironment env b d.json)

/-- The report of the environment's audit: each problem, then one line of
counts. -/
def EnvironmentReport.render (r : EnvironmentReport) : String :=
  String.join (r.problems.toList.map (· ++ "\n")) ++
  s!"audit: the environment: {r.statements} statements, {r.constants} constants, {r.rules} rules compared, \
     {r.problems.size} differ\n"

/-- What asking the transcript again found. -/
structure TranscriptReport where
  /-- Where Lean answers otherwise than the transcript, or prints otherwise
  than the bundle. -/
  problems : Array String := #[]
  /-- Views run again with Lean answering. -/
  views : Nat := 0
  /-- Views the replay does not compute, left alone. -/
  skipped : Nat := 0
  /-- Questions put to Lean. -/
  asked : Nat := 0
  /-- Judgements the bundle records that no view run again asked for. -/
  unasked : Nat := 0
  /-- Those, counted by kind. -/
  unaskedKinds : Array (String × Nat) := #[]

/-- The synonym equations of a notation variant, as Lean elaborates them,
recorded as the export records them (`validatingCtx`). -/
def synonymsAgain (rules : Array NotationRule) (variant : Option String) (g : Validate.Grammar) :
    MetaM (Array (NotationRule × AbstractMVarsResult)) :=
  Judgements.recording "synonyms" #[] #[variant.getD ""] (Synonyms.synonymEquations rules variant g)
    (Judgements.encArr fun (r, ab) => do
      return Json.mkObj [("rule", .str (Synonyms.ruleKey r)), ("term", ← Judgements.encTerm ab.expr),
        ("mvars", toJson ab.numMVars), ("params", toJson (ab.paramNames.map (·.toString)))])

/-- **The transcript, asked again** (docs/verified-extraction.md, phase J, the
audit's check 3). Each view the verifier replays is run again, as the same
program in the same context (the bundle's environment, read as the
verifier reads it: `Environment.read`), by the driver with Lean answering
(`Imprimatur.Drive`), from the bundle's own table of terms. Every question
Lean is asked is recorded as the export records it, and compared with the
bundle's judgement of that question: Lean must be asked nothing the transcript
does not hold, and must answer as recorded; and the view must print the
bundle's text.

A recorded judgement that no view asks for when run again is counted and
not compared: it is one no replay of these views reads. -/
def transcript (env : Environment) (b : Bundle (Image TeX) Verdict) (j : Json) : IO TranscriptReport := do
  let s ← match Environment.readSettings j with
    | .ok s => pure s
    | .error e => return { problems := #[s!"the bundle's environment does not read: {e}"] }
  let r ← match Environment.read b.terms j with
    | .ok r => pure r
    | .error e => return { problems := #[s!"the bundle's environment does not read: {e}"] }
  Record.tableRef.set (Replay.worldOf b.terms).table
  let wasOn ← Judgements.on
  Judgements.set true
  let options := Lean.maxHeartbeats.set ({} : Options) s.maxHeartbeats
  let coreCtx : Core.Context :=
    { fileName := "<imprimatur-audit>", fileMap := default, maxHeartbeats := s.maxHeartbeats * 1000, options }
  let mut rep : TranscriptReport := {}
  let mut raw : Replay.RawTable := {}
  -- The grammar, the synonyms' templates and Lean's equations, per variant.
  let mut notations : Array (Option String × Validate.Grammar × Array (NotationRule × Validate.Reading) ×
    Array (NotationRule × AbstractMVarsResult)) := #[]
  for (key, e) in b.entries do
    if key.endsWith challengeSuffix then continue
    let some st := r.stated[key]?
      | rep := { rep with problems := rep.problems.push s!"{key}: the bundle's environment does not say what it states" }
    let (c?, g, ds, extra) : Option ConstantInfo × Option RuleGroup × Option (Array Name) × Array (String × String) :=
      match st with
      | .decl n extra => (r.constants[n]?.bind (·.info), none, none, extra)
      | .group g => (none, some g, none, #[])
      | .display ds => (none, none, some ds, #[])
    if let .decl n _ := st then
      if c?.isNone then
        rep := { rep with problems := rep.problems.push s!"{key}: the bundle's environment has no constant {n}" }
        continue
    for (v, text) in e.statement.views do
      let some view := Driven.viewAct (m := Prog) r.width c? g ds extra v
        | rep := { rep with skipped := rep.skipped + 1 }
      rep := { rep with views := rep.views + 1 }
      let variant := (parseViewSpec v).variant
      let c := { r.ctx with variant }
      let known := notations.find? (·.1 == variant)
      let rawNow := raw
      let act : MetaM (_ × Except String (Except String String × Replay.RawTable)) := do
        for ns in s.openScoped do activateScoped ns
        let (gr, ts, eqs) ← match known with
          | some (_, n) => pure n
          | none =>
            let gr := Validate.notationGrammar c.rules variant c.callVars c.subscriptVars c.casesMatch c.listLiterals
            pure (gr, Synonyms.synonymTemplates c.rules variant gr, ← synonymsAgain c.rules variant gr)
        let ctx : Render.Ctx Prog :=
          { c with view := v, problems := some Prog.problemsCell, atoms := none, grammar := some gr,
                   synonyms := eqs, synonymTemplates := ts }
        let E ← Driven.startEnv b.terms rawNow
        let out ← guarded do
          let d ← Drive.drive E { world := E.world₀ } (view ctx)
          return (d.out, d.raw)
        return ((gr, ts, eqs), out)
      let at_ := s!"{key} ({v})"
      match ← ((act.run' {} {}).toIO coreCtx { env }).toBaseIO with
      | .error ex => rep := { rep with problems := rep.problems.push s!"{at_}: {ex}" }
      | .ok ((n, out), _) =>
        if known.isNone then notations := notations.push (variant, n)
        match out with
        | .error msg => rep := { rep with problems := rep.problems.push s!"{at_}: asking Lean again failed: {msg}" }
        | .ok (res, raw') =>
          raw := raw'
          match res with
          | .error msg => rep := { rep with problems := rep.problems.push s!"{at_}: with Lean answering, the view fails: {msg}" }
          | .ok text' =>
            unless text' == text do
              let msg := s!"{at_}: with Lean answering, the view prints otherwise\n  bundle: {text}\n  Lean:   {text'}"
              rep := { rep with problems := rep.problems.push msg }
  -- Lean's answers, against the transcript's.
  let again ← Judgements.take
  Judgements.set wasOn
  let recorded := (Replay.envOf b.terms b.judgements).judgements
  let keyOf (g : Judgement) : String :=
    s!"{g.kind}|{g.texts}|{g.args}|{g.scope.map fun b => (b.name, b.type, b.bi, b.value)}"
  let mut met : Std.HashSet String := {}
  for g in again do
    let k := keyOf g
    match recorded[k]? with
    | none =>
      let msg := s!"Lean was asked a question the transcript does not hold: {g.kind} {g.texts} {g.args}"
      rep := { rep with problems := rep.problems.push msg }
    | some g₀ =>
      met := met.insert k
      unless g₀.answer.compress == g.answer.compress && g₀.holes == g.holes && g₀.levelHoles == g.levelHoles do
        let msg := s!"Lean answers otherwise than the transcript: {g.kind} {g.texts} {g.args}\n  \
          transcript: {g₀.answer.compress}\n  Lean:       {g.answer.compress}"
        rep := { rep with problems := rep.problems.push msg }
  let mut kinds : Array (String × Nat) := #[]
  for (k, g) in recorded.toArray do
    unless met.contains k do
      kinds := match kinds.findIdx? (·.1 == g.kind) with
        | some i => kinds.modify i fun (n, c) => (n, c + 1)
        | none => kinds.push (g.kind, 1)
  return { rep with asked := again.size, unasked := recorded.size - met.size,
                    unaskedKinds := kinds.qsort (·.1 < ·.1) }

/-- The audit of a bundle's transcript, run in `env`; nothing for a bundle that
holds no environment. -/
def runTranscript (env : Environment) (b : Bundle (Image TeX) Verdict) : IO (Option TranscriptReport) := do
  let some d := b.environment | return none
  return some (← transcript env b d.json)

/-- The report of the transcript's audit: each problem, then one line of
counts. -/
def TranscriptReport.render (r : TranscriptReport) : String :=
  String.join (r.problems.toList.map (· ++ "\n")) ++
  s!"audit: the transcript: {r.views} views run again with Lean answering, {r.skipped} not covered, \
     {r.asked} questions asked, {r.problems.size} differ; {r.unasked} recorded judgements not asked for\
     {if r.unaskedKinds.isEmpty then "" else " (" ++ ", ".intercalate (r.unaskedKinds.toList.map fun (k, n) => s!"{k} {n}") ++ ")"}\n"

/-- What recomputing the verdicts found. -/
structure VerdictReport where
  /-- Keys whose verdict in the bundle is not the development's. -/
  problems : Array String := #[]
  /-- Verdicts computed again. -/
  verdicts : Nat := 0

/-- A verdict, to show. -/
def showVerdict (v : Verdict) : String :=
  let cone := match v.cone with
    | some c => s!"a cone of {c.size}, untrusted {c.reasons}"
    | none => "no cone"
  let hole := bif v.usesSorry then "uses sorry" else "no sorry"
  s!"axioms {v.axioms}, {hole}, {cone}"

/-- **The verdicts, computed again** (docs/verified-extraction.md, phase J,
the audit's check 4). For each key, of what the bundle's environment says
it states: the axioms its proof uses are those the walk of its
dependencies finds in the development the audit runs in
(`Lean.collectAxioms`'s walk, `Imprimatur.Axioms`), `sorry` is among them
exactly when the bundle says so, and its cone, with what is untrusted in
it and why, is the one walked now (`Trust.cone`), under the trusted
prefixes the bundle records. The verdict is computed by the export's own
functions (`declVerdict`, `groupVerdict`) and compared whole. Which axioms
a paper permits is not asked here: that is the verifier's, of the list
this check says is right. -/
def verdicts (env : Environment) (b : Bundle (Image TeX) Verdict) (j : Json) : IO VerdictReport := do
  let s ← match Environment.readSettings j with
    | .ok s => pure s
    | .error e => return { problems := #[s!"the bundle's environment does not read: {e}"] }
  let r ← match Environment.read b.terms j with
    | .ok r => pure r
    | .error e => return { problems := #[s!"the bundle's environment does not read: {e}"] }
  let options := Lean.maxHeartbeats.set ({} : Options) s.maxHeartbeats
  let coreCtx : Core.Context :=
    { fileName := "<imprimatur-audit>", fileMap := default, maxHeartbeats := s.maxHeartbeats * 1000, options }
  Trust.resetMemo
  Axioms.reset
  let mut rep : VerdictReport := {}
  for (key, e) in b.entries do
    if key.endsWith challengeSuffix then continue
    let some st := r.stated[key]?
      | rep := { rep with problems := rep.problems.push s!"{key}: the bundle's environment does not say what it states" }
    let act : MetaM (Except String Verdict) := do
      match st with
      | .decl n _ =>
        let some c := env.find? n | return .error s!"the development has no constant {n}"
        match ← guarded (axiomsOf c.name) with
        | .error msg => return .error s!"collecting the axioms failed: {msg}"
        | .ok axioms => return .ok (declVerdict axioms (← guarded (Trust.cone s.trustedPrefixes c)))
      | .group g => return .ok (← groupVerdict s.trustedPrefixes (g.ctors.filterMap env.find?)).1
      | .display ds => return .ok (← groupVerdict s.trustedPrefixes (ds.filterMap env.find?)).1
    rep := { rep with verdicts := rep.verdicts + 1 }
    match ← ((act.run' {} {}).toIO coreCtx { env }).toBaseIO with
    | .error ex => rep := { rep with problems := rep.problems.push s!"{key}: {ex}" }
    | .ok (.error msg, _) => rep := { rep with problems := rep.problems.push s!"{key}: {msg}" }
    | .ok (.ok v, _) =>
      unless v == e.verdict do
        let msg := s!"{key}: the bundle's verdict is not the development's\n  bundle:      {showVerdict e.verdict}\n  \
          development: {showVerdict v}"
        rep := { rep with problems := rep.problems.push msg }
  return rep

/-- The audit of a bundle's verdicts, run in `env`; nothing for a bundle
that holds no environment. -/
def runVerdicts (env : Environment) (b : Bundle (Image TeX) Verdict) : IO (Option VerdictReport) := do
  let some d := b.environment | return none
  return some (← verdicts env b d.json)

/-- The report of the verdicts' audit: each problem, then one line of
counts. -/
def VerdictReport.render (r : VerdictReport) : String :=
  String.join (r.problems.toList.map (· ++ "\n")) ++
  s!"audit: the verdicts: {r.verdicts} computed again, {r.problems.size} differ\n"

/-- What the kernel's re-check found. -/
structure RecheckReport where
  /-- What the kernel refused, or why nothing was checked. -/
  problems : Array String := #[]
  /-- Modules whose constants were sent to the kernel again. -/
  modules : Nat := 0
  /-- Constants sent. -/
  constants : Nat := 0

/-- The constants an environment took from compiled modules outside the
trusted prefixes, the trusted modules those modules import, and how many
modules the constants come from. -/
def developmentConstants (env : Environment) (trusted : Array Name) :
    Std.HashMap Name ConstantInfo × Array Import × Nat := Id.run do
  let names := env.header.moduleNames
  let isTrusted (m : Name) : Bool := trusted.any (·.isPrefixOf m)
  let mut consts : Std.HashMap Name ConstantInfo := {}
  let mut used : Std.HashSet Nat := {}
  for (n, ci) in env.constants.map₁ do
    let some idx := env.getModuleIdxFor? n | continue
    let some m := names[idx.toNat]? | continue
    unless isTrusted m do
      consts := consts.insert n ci
      used := used.insert idx.toNat
  let mut base : Array Import := #[]
  for i in [0:names.size] do
    if isTrusted names[i]! then continue
    let some data := env.header.moduleData[i]? | continue
    for imp in data.imports do
      if isTrusted imp.module && !base.any (·.module == imp.module) then
        base := base.push { module := imp.module }
  return (consts, base, used.size)

/-- Send constants to the kernel again, over the modules `base` imported
afresh. -/
def recheckConstants (consts : Std.HashMap Name ConstantInfo) (base : Array Import) (modules : Nat) :
    IO RecheckReport := do
  let rep : RecheckReport := { modules, constants := consts.size }
  if consts.isEmpty then return rep
  match ← (do Compat.kernelReplay consts (← Compat.importForKernel base) : IO Unit).toBaseIO with
  | .ok () => return rep
  | .error e => return { rep with problems := #[s!"the kernel refuses the development: {e}"] }

/-- **The kernel, again** (docs/verified-extraction.md, phase J, the
audit's check 5; `--recheck`). Every constant the audit's environment took
from a compiled module outside the trusted prefixes is sent to Lean's
kernel again (`Lean.Environment.replay`, as `leanchecker` does), over an
environment imported afresh that holds the trusted modules those modules
import and nothing of the development. A compiled file altered after its
build, or a declaration put into the environment behind the kernel's back,
is refused, unless what was put there is itself a proof the kernel
accepts.

The constants are the environment's own, as loaded: the very ones the
other checks read. The modules under the trusted prefixes (Lean's and
Mathlib's, by default) are taken as given, as the cone takes them. What a
notation file declares is elaborated by the audit itself and is not sent
again. Unsafe and partial constants are skipped, as `leanchecker` skips
them.

Before Lean v4.30 nothing is sent and the report says so, as a problem:
`Compat.kernelReplayReliable`. -/
def recheck (env : Environment) (trusted : Array Name) : IO RecheckReport := do
  -- An older Lean's replay refuses honest developments: say so, send nothing.
  unless Compat.kernelReplayReliable do
    return { problems := #[s!"the kernel was not asked again: that needs Lean v4.30.0 or later, \
      and this is Lean {Lean.versionString}"] }
  let (consts, base, modules) := developmentConstants env trusted
  recheckConstants consts base modules

/-- The report of the kernel's re-check. -/
def RecheckReport.render (r : RecheckReport) : String :=
  -- Nothing, of a re-check that was not asked for.
  bif r.modules == 0 && r.problems.isEmpty then "" else
  String.join (r.problems.toList.map (· ++ "\n")) ++
  bif r.constants == 0 && !r.problems.isEmpty then "audit: the kernel: nothing checked again\n" else
  s!"audit: the kernel: {r.constants} constants of {r.modules} modules checked again, \
     {if r.problems.isEmpty then "none" else "some"} refused\n"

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

/-- The development as built: the modules the settings name, imported with
their proofs, and the notation's files, when there are any, elaborated
over them. `base` is the directory the notation's paths are relative to.
The search path must already be set. -/
unsafe def development (base : System.FilePath) (s : Settings) : IO Environment :=
  if s.notationFiles.isEmpty then Compat.importPrivate s.imports
  else Compat.elaborateNotation (s.notationFiles.map fun f => base / System.FilePath.mk f) s.imports
    (names := s.notationFiles)

/-- **The audit, of a bundle's file** (docs/verified-extraction.md, phase
J): what `imprimatur audit --bundle` runs, less its reading of flags. It
reads the bundle and the Lean, and no file of the paper nor its
configuration: the modules to import and the settings of the export are
those the bundle's environment holds. The answer is `true` when no check
finds anything; each check prints its problems and a line of counts. A
bundle that does not parse, or holds no environment, is answered `false`. -/
unsafe def auditFile (bundle base : System.FilePath) (rechecking : Bool) : IO Bool := do
  -- json: the bundle's text, bundle.json: the one file read that is not the Lean's
  let json ← IO.FS.readFile bundle
  -- b: the bundle; d: its environment; s: the settings of its export, read from d
  let .ok b := Bundle.parse json | return false
  let some d := b.environment | return false
  let .ok s := Environment.readSettings d.json | return false
  -- E: the development as built: the modules s names, imported, and its notation
  let E ← development base s
  -- the environment: written again from E, and compared with d
  let e ← compareEnvironment E b d.json
  -- the transcript: each view run again with Lean answering in E, each answer compared
  let r ← transcript E b d.json
  -- the verdicts: the axioms under each key's proof, found again in E
  let v ← verdicts E b d.json
  -- the readings: each formula read again by the notation, and judged again in E
  let f ← run E b s.maxHeartbeats (← rulesFor E s.notationPacks) s
  -- the kernel, when asked: every constant of the development, checked again
  let k ← if rechecking then recheck E s.trustedPrefixes else pure {}
  IO.print (e.render ++ r.render ++ v.render ++ f.render ++ k.render)
  return #[e.problems, r.problems, v.problems, f.problems, k.problems].all (·.isEmpty)

end Imprimatur.Audit
