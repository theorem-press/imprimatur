/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Imprimatur.Render

/-!
# A host that answers from the record

The renderer and the views are written over a host
(`Imprimatur.Render.Host`, docs/verified-extraction.md, phase D). Lean's
host answers from the elaborator; this one answers from what Lean's host
recorded (`Imprimatur.Judgements`, the bundle's `judgements`), and from
nothing else: it opens locals of its own, keeps the logs in its state, and
when asked a judgement looks the question up, as Lean's host wrote it,
under the local context and the arguments interned in the bundle's own
table of terms, so that the question is spelt the same in both runs. A
question not on record is an error, reported.

The host is pure: `ReplayM := ReaderT Env (ExceptT String (StateM State))`,
with no `IO` anywhere, the state kept through a caught failure as Lean's
is, and running it a function (`Replay.run`). Its state is a *world* (the
locals, the fresh names, the holes' types, the table) and *logs* (what the
renderer writes: the rules used, the problems, a formula's atoms, the
records, the index's events); `isolated` runs a computation in the record's
own world from empty logs and appends what it logged, so that a part's
printing and a view's gathering are functions of the record and the part
alone, which the model of the extractor (`model/`, phase F) takes them as
and proves things of by unfolding.

Rendering over this host is a function of the development's constants
(`Gather.Env`), the notation rules, and the recorded judgements: the
replay (`imprimatur-export --replay`) renders every entry's views again
over it and requires the bundle's views, verdicts and formula records to
come out the same, which is the running form of the adequacy phase F
proves (its decision 5).
-/

namespace Imprimatur.Replay

open Lean Meta Render

/-- A local the replay opened. -/
structure Local where
  /-- The variable. -/
  fvarId : FVarId
  /-- Its name. -/
  name : Name
  /-- Its type. -/
  type : Expr
  /-- Its binder info. -/
  bi : BinderInfo
  deriving Inhabited

/-- The world a computation runs in: Lean's state, as far as the host keeps
one. `isolated` resets it to the record's own. -/
structure World where
  /-- The local context, outermost first. -/
  locals : Array Local := #[]
  /-- A counter for fresh names. -/
  fresh : Nat := 0
  /-- The types of the holes decoded from the record. -/
  holeTypes : Std.HashMap MVarId Expr := {}
  /-- The table of terms: the bundle's, and what is interned after it. -/
  table : Record.Table := {}
  deriving Inhabited

/-- What the renderer logs, append-only; `isolated` appends what an inner
run logged to what was logged before. -/
structure Logs where
  /-- The rules used (the context's `used` cell). -/
  used : Array String := #[]
  /-- The problems the validator found (the context's `problems` cell). -/
  problems : Array String := #[]
  /-- The cells of a formula's atoms, by slot. -/
  atoms : Array (Array Atom) := #[]
  /-- The cells of binders a matcher opened, by slot. -/
  opened : Array (Array (FVarId × Name × Expr)) := #[]
  /-- The formulas recorded since the last take. -/
  formulas : Array Formula := #[]
  /-- The events for the views that index the document. -/
  events : Array IndexEvent := #[]
  /-- The questions asked and not on record, each once. -/
  missing : Array String := #[]
  /-- What failed under a formula's budget (`Host.guard`), each once: the
  replay has no budget, so a failure there is a defect of the replay. -/
  failures : Array String := #[]
  deriving Inhabited

/-- One array after another, each entry once. -/
def appendOnce (a b : Array String) : Array String :=
  b.foldl (fun a x => if a.contains x then a else a.push x) a

/-- The logs of an inner run, after the outer's. -/
def Logs.append (l l' : Logs) : Logs :=
  { used := l.used ++ l'.used, problems := l.problems ++ l'.problems, atoms := l.atoms ++ l'.atoms,
    opened := l.opened ++ l'.opened, formulas := l.formulas ++ l'.formulas, events := l.events ++ l'.events,
    missing := appendOnce l.missing l'.missing, failures := appendOnce l.failures l'.failures }

/-- What the replay reads: the record, and the world a computation is
isolated in. -/
structure Env where
  /-- The judgements, by the question as `Judgements.record` spelt it. -/
  judgements : Std.HashMap String Judgement
  /-- The bundle's table of terms, which the judgements' terms index. -/
  terms : Array Node
  /-- The record's own world: no locals, the bundle's table. -/
  world₀ : World

/-- The replay's state. -/
structure State where
  /-- The world. -/
  world : World := {}
  /-- The logs. -/
  logs : Logs := {}
  deriving Inhabited

/-- The replay's monad. -/
abbrev ReplayM := ReaderT Env (ExceptT String (StateM State))

/-- Fail. -/
def fail {α : Type} (msg : String) : ReplayM α := throw msg

/-- A fresh name. -/
def freshName (pre : String) : ReplayM Name := do
  let n := (← get).world.fresh
  modify fun s => { s with world.fresh := n + 1 }
  return Name.num (Name.mkSimple pre) n

/-- The world alone, for interning terms: what the record module needs of
the host (`Record.Host`), over the world and failure, with no logs in
reach. A computation on it is run by `onWorld`, which leaves the logs as
they are, by its definition. -/
abbrev WorldM := ExceptT String (StateM World)

instance : Record.Host WorldM where
  instantiate e := pure e
  mvarType v := do
    let some t := (← get).holeTypes[v]? | throw s!"the hole {mkMVar v} has no recorded type"
    return t
  locals := do return (← get).locals.map fun l => { fvarId := l.fvarId, name := l.name, type := l.type, bi := l.bi }
  getTable := do return (← get).table
  setTable t := modify fun w => { w with table := t }

instance : Record.Fails WorldM := ⟨fun msg => throw msg⟩

/-- Run a computation on the world alone: the state's world is what it
leaves, the logs are untouched. -/
def onWorld {α : Type} (x : WorldM α) : ReplayM α := fun _ s =>
  let (r, w) := x.run.run s.world
  (r, { s with world := w })

/-! ## The record, decoded -/

/-- A decoding's scope: the variables of the judgement's scope, and the holes
named so far. -/
structure Scope where
  /-- The variables, by position. -/
  fvars : Array Expr := #[]
  /-- The holes, by name. -/
  holes : Std.HashMap String Expr := {}
  /-- The universe holes, by name. -/
  levelHoles : Std.HashMap String Level := {}

/-- The node at an index. -/
def node (i : Nat) : ReplayM Node := do
  let some n := (← read).terms[i]? | fail s!"term {i} is not in the bundle's table"
  return n

/-- A universe level from the table . -/
def level (sc : Scope) (i : Nat) (fuel : Nat := Gather.maxFuel) : ReplayM Level :=
  match fuel with
  | 0 => fail "a universe level deeper than the fuel"
  | fuel + 1 => do
  match ← node i with
  | .lzero => pure .zero
  | .lsucc l => .succ <$> level sc l fuel
  | .lmax a b => return .max (← level sc a fuel) (← level sc b fuel)
  | .limax a b => return .imax (← level sc a fuel) (← level sc b fuel)
  | .lparam n => pure (.param (nameOfString n))
  | .lhole n =>
    let some l := sc.levelHoles[n]? | fail s!"the universe hole {n} is not declared"
    pure l
  | _ => fail s!"term {i} is not a universe level"

/-- A term from the table, in a scope . -/
def term (sc : Scope) (i : Nat) (fuel : Nat := Gather.maxFuel) : ReplayM Expr :=
  match fuel with
  | 0 => fail "a term deeper than the fuel"
  | fuel + 1 => do
  match ← node i with
  | .bvar k => pure (.bvar k)
  | .fvar k =>
    let some f := sc.fvars[k]? | fail s!"variable {k} is not in the judgement's scope"
    pure f
  | .hole n =>
    match sc.holes[n]? with
    | some h => pure h
    | none => pure (.mvar ⟨nameOfString n⟩)
  | .sort l => .sort <$> level sc l
  | .const n ls => return .const (nameOfString n) (← ls.toList.mapM (level sc ·))
  | .app f a => return .app (← term sc f fuel) (← term sc a fuel)
  | .lam x bi t b => return .lam (nameOfString x) (← term sc t fuel) (← term sc b fuel) (Record.binderInfoOf bi)
  | .pi x bi t b => return .forallE (nameOfString x) (← term sc t fuel) (← term sc b fuel) (Record.binderInfoOf bi)
  | .letE x t v b nonDep =>
    return .letE (nameOfString x) (← term sc t fuel) (← term sc v fuel) (← term sc b fuel) nonDep
  | .natLit n => pure (.lit (.natVal n))
  | .strLit s => pure (.lit (.strVal s))
  | .proj s k e => return .proj (nameOfString s) k (← term sc e fuel)
  | _ => fail s!"term {i} is a universe level, not a term"

/-- The scope of a judgement's answer . -/
def answerScope (g : Judgement) (l : Record.Local) : ReplayM Scope := do
  let fvars := (← get).world.locals.map fun v => mkFVar v.fvarId
  let mut sc : Scope := { fvars }
  for (v, n) in l.holeNames.toList do sc := { sc with holes := sc.holes.insert n (mkMVar v) }
  for (v, n) in l.levelHoleNames.toList do sc := { sc with levelHoles := sc.levelHoles.insert n (.mvar v) }
  for n in g.levelHoles do
    unless sc.levelHoles.contains n do
      sc := { sc with levelHoles := sc.levelHoles.insert n (.mvar ⟨← freshName "pure.u"⟩) }
  for (n, t) in g.holes do
    unless sc.holes.contains n do
      let ty ← term sc t
      let v : MVarId := ⟨← freshName "pure"⟩
      modify fun s => { s with world.holeTypes := s.world.holeTypes.insert v ty }
      sc := { sc with holes := sc.holes.insert n (mkMVar v) }
  return sc

/-- The question, spelt as the record spells it . -/
def question (kind : String) (args : Array Expr) (texts : Array String) :
    ReplayM (String × Record.Local) := do
  let act : Record.InternM WorldM String := do
    let scope ← Record.scope
    let args ← args.mapM Record.term
    return s!"{kind}|{texts}|{args}|{scope.map fun b => (b.name, b.type, b.bi, b.value)}"
  tryCatch (onWorld (act.run { instantiate := false, allowDead := true }))
    fun e => fail s!"the question {kind} {texts} cannot be spelt: {e}"

/-- The answer on record to a question, decoded by `dec` in the answer's
scope; an error when there is none. -/
def ask {α : Type} (kind : String) (args : Array Expr) (texts : Array String)
    (dec : Scope → Json → ReplayM α) : ReplayM α := do
  let (key, l) ← question kind args texts
  match (← read).judgements[key]? with
  | some g => dec (← answerScope g l) g.answer
  | none =>
    modify fun s => { s with logs.missing := appendOnce s.logs.missing #[key] }
    fail s!"no judgement on record for {kind} {texts}"

/-- A term, from its index. -/
def decTerm (sc : Scope) (j : Json) : ReplayM Expr := do
  let .ok i := j.getNat? | fail "the answer is not a term"
  term sc i

/-- A truth value. -/
def decBool (_ : Scope) (j : Json) : ReplayM Bool := do
  let .ok b := j.getBool? | fail "the answer is not a truth value"
  return b

/-- A string. -/
def decStr (_ : Scope) (j : Json) : ReplayM String := do
  let .ok s := j.getStr? | fail "the answer is not a string"
  return s

/-- `null` as `none`. -/
def decOpt {α : Type} (dec : Scope → Json → ReplayM α) (sc : Scope) (j : Json) :
    ReplayM (Option α) :=
  match j with
  | .null => pure none
  | j => some <$> dec sc j

/-- An array. -/
def decArr {α : Type} (dec : Scope → Json → ReplayM α) (sc : Scope) (j : Json) :
    ReplayM (Array α) := do
  let .ok xs := j.getArr? | fail "the answer is not an array"
  xs.mapM (dec sc)

/-- A field of an object. -/
def decField (j : Json) (k : String) : ReplayM Json := do
  let .ok v := j.getObjVal? k | fail s!"the answer has no {k}"
  return v

/-- A hole, from the term that is it. -/
def decMVar (sc : Scope) (j : Json) : ReplayM MVarId := do
  let .mvar v ← decTerm sc j | fail "the answer is not a hole"
  return v

/-! ## The host -/

/-- The cell of the rules used: the logs' `used`. -/
def usedCell : Cell ReplayM (Array String) :=
  { get := do return (← get).logs.used, modify := fun f => modify fun s => { s with logs.used := f s.logs.used } }

/-- The cell of the problems found: the logs' `problems`. -/
def problemsCell : Cell ReplayM (Array String) :=
  { get := do return (← get).logs.problems,
    modify := fun f => modify fun s => { s with logs.problems := f s.logs.problems } }

/-- A fresh cell of atoms: a slot of the logs. -/
def atomCell : ReplayM (Cell ReplayM (Array Atom)) := do
  let i := (← get).logs.atoms.size
  modify fun s => { s with logs.atoms := s.logs.atoms.push #[] }
  return { get := do return ((← get).logs.atoms[i]?).getD #[],
           modify := fun f => modify fun s => { s with logs.atoms := s.logs.atoms.modify i f } }

/-- A fresh cell of binders opened: a slot of the logs. -/
def openedCell : ReplayM (Cell ReplayM (Array (FVarId × Name × Expr))) := do
  let i := (← get).logs.opened.size
  modify fun s => { s with logs.opened := s.logs.opened.push #[] }
  return { get := do return ((← get).logs.opened[i]?).getD #[],
           modify := fun f => modify fun s => { s with logs.opened := s.logs.opened.modify i f } }

/-- Run `x` in the record's own world from empty logs; then the world is as
it was and the logs are the earlier ones with `x`'s after them. What `x`
returns and logs is a function of the record and `x` alone. Written on the
monad's representation (the record, a state, the answer and the state
left), so that the model's lemma about it is its definition. -/
def isolated {α : Type} (x : ReplayM α) : ReplayM α := fun env s =>
  let (r, s') := x env { world := env.world₀ }
  (r, { world := s.world, logs := s.logs.append s'.logs })

/-- Run `x` as what keeps the problems: the problems after it are those
before it, then what it added after them (`Host.framed`). A computation
that only adds problems, as the renderer does, leaves the same; what `x`
answers is unchanged. Written on the monad's representation, as `isolated`
is. -/
def framed {α : Type} (x : ReplayM α) : ReplayM α := fun env s =>
  let (r, s') := x env s
  (r, { s' with logs.problems := s.logs.problems ++ s'.logs.problems.extract s.logs.problems.size })

/-- Open a local and continue under it; the local context is restored
after, whether the continuation answers or fails. -/
def withLocal {α : Type} (n : Name) (bi : BinderInfo) (t : Expr) (k : Expr → ReplayM α) : ReplayM α := do
  let f : FVarId := ⟨← freshName "pure.x"⟩
  let saved := (← get).world.locals
  modify fun s => { s with world.locals := s.world.locals.push { fvarId := f, name := n, type := t, bi } }
  let r : Except String α ← tryCatch (.ok <$> k (mkFVar f)) (fun e => pure (.error e))
  modify fun s => { s with world.locals := saved }
  match r with
  | .ok a => pure a
  | .error e => throw e

/-- Rename locals and continue; the names are restored after. -/
def withRenamed {α : Type} (rs : Array (FVarId × Name)) (k : ReplayM α) : ReplayM α := do
  let saved := (← get).world.locals
  modify fun s => { s with world.locals := s.world.locals.map fun l => match rs.find? (·.1 == l.fvarId) with
    | some (_, n) => { l with name := n }
    | none => l }
  let r : Except String α ← tryCatch (.ok <$> k) (fun e => pure (.error e))
  modify fun s => { s with world.locals := saved }
  match r with
  | .ok a => pure a
  | .error e => throw e

/-- The replay, as the renderer's host: every judgement a lookup. -/
instance : Host ReplayM where
  atomsCell := atomCell
  openedCell := openedCell
  isolated := isolated
  framed := framed
  withLocal := withLocal
  withRenamed := withRenamed
  localName? f := do return ((← get).world.locals.find? (·.fvarId == f)).map (·.name)
  localType? f := do return ((← get).world.locals.find? (·.fvarId == f)).map (·.type)
  localBinderInfo? f := do return ((← get).world.locals.find? (·.fvarId == f)).map (·.bi)
  instantiate e := ask "instantiate" #[e] #[] decTerm
  attempt x := try some <$> x catch _ => pure none
  guard x := try .ok <$> x catch e => do
    modify fun s => { s with logs.failures := appendOnce s.logs.failures #[e] }
    pure (.error e)
  isProp t := ask "prop" #[t] #[] decBool
  inferType e := ask "type" #[e] #[] decTerm
  defEqR a b := ask "defeq" #[a, b] #[] decBool
  isProof e := ask "proof" #[e] #[] decBool
  typeKey t := ask "sortkey" #[t] #[] decStr
  print strip e explicit width :=
    ask "print" #[e] (strip.map (·.toString) ++ #[toString explicit, toString width]) decStr
  matcher e := ask "matcher" #[e] #[] (decOpt fun sc j => do
    return ({ params := ← decArr decTerm sc (← decField j "params"), discrs := ← decArr decTerm sc (← decField j "discrs"),
              alts := ← decArr decTerm sc (← decField j "alts"), remaining := ← decArr decTerm sc (← decField j "remaining") },
            ← decArr decTerm sc (← decField j "eqns")))
  isMatcherApp e := ask "ismatcher" #[e] #[] decBool
  moduleOf? n := ask "module" #[] #[n.toString] (decOpt fun sc j => do return nameOfString (← decStr sc j))
  litEq e v := pure (e.consumeMData == v.consumeMData)
  signatureMismatch p bs e := ask "signature-mismatch" (#[e] ++ bs.map (·.2))
    (#[toString (repr p)] ++ bs.map (·.1.toString)) (decOpt decStr)
  applyEquation ab args := ask "equation" (#[ab.expr] ++ args)
    (#[toString ab.numMVars] ++ ab.paramNames.map (·.toString)) decTerm
  denote _ atoms r τ := ask "denote" (atoms.filterMap (·.expr) ++ τ.toArray)
    (#[toString (repr r), if τ.isSome then "τ" else "-"] ++ atoms.map Judgements.atomKey) fun sc j => do
      if let .ok msg := j.getObjVal? "error" then return .error (← decStr sc msg)
      let gaps ← match (← decField j "gaps").getNat? with
        | .ok n => pure n
        | .error _ => fail "the denotation's gaps are not a number"
      return .ok { term := ← decTerm sc (← decField j "term"), insts := ← decArr decMVar sc (← decField j "insts"),
                   gaps, reading := r }
  wellTyped e insts τ := ask "typed" (#[e] ++ insts.map mkMVar ++ τ.toArray) #[if τ.isSome then "τ" else "-"] decBool
  agrees e d := ask "agrees" (#[e, d.term] ++ d.insts.map mkMVar) #[toString d.gaps] decBool
  openHoles e := ask "holes" #[e] #[] (decArr decMVar)
  mvarType? h := ask "mvartype" #[mkMVar h] #[] (decOpt decTerm)
  record tex explicit verdict e e' den agreed skeleton := do
    let f ← onWorld (Record.formula tex explicit verdict e e' den agreed skeleton)
    modify fun s => { s with logs.formulas := s.logs.formulas.push f }
    return .ok ()
  event ev := modify fun s => { s with logs.events := s.logs.events.push ev }
  now := pure 0
  heartbeats := pure 0
  flag _ := pure false
  eprintln _ := pure ()
  trace _ := pure ()
  checking := pure false
  note _ _ _ _ := pure ()
  timing _ _ _ := pure ()
  logging := pure false
  log _ := pure ()
  docString? n := ask "doc" #[] #[n.toString] (decOpt decStr)
  eqnTypes? n := ask "eqns" #[] #[n.toString] (decOpt (decArr decTerm))
  auxiliary n := ask "auxiliary" #[] #[n.toString] decBool
  delta? e := ask "delta" #[e] #[] (decOpt decTerm)
  endsInProp t := ask "endsinprop" #[t] #[] decBool
  signature p := ask "signature" #[] #[toString (repr p)] (decOpt fun sc j => do
    let names ← decArr decStr sc (← decField j "names")
    return (← decTerm sc (← decField j "term"), names.map nameOfString))
  typeCode strip ty levelParams := ask "typecode" #[ty] (strip.map (·.toString) ++ #["|"] ++ levelParams) fun sc j => do
    let #[a, b] ← decArr decStr sc j | fail "the type's code is not two strings"
    return (a, b)
  notationConsts := ask "notation-consts" #[] #[] (decArr fun sc j => do return nameOfString (← decStr sc j))
  events := do return (← get).logs.events
  fail := fail

/-- The synonym equations of a notation variant, from the record . -/
def synonyms (rules : Array NotationRule) (variant : Option String) :
    ReplayM (Array (NotationRule × AbstractMVarsResult)) :=
  ask "synonyms" #[] #[variant.getD ""] fun sc j => do
    let xs ← decArr (fun _ j => pure j) sc j
    xs.filterMapM fun x => do
      let key ← decStr sc (← decField x "rule")
      let some r := rules.find? fun r => r.synonym && Synonyms.ruleKey r == key | return none
      let expr ← decTerm sc (← decField x "term")
      let numMVars ← match (← decField x "mvars").getNat? with
        | .ok n => pure n
        | .error _ => fail "the equation's hole count is not a number"
      let params ← decArr decStr sc (← decField x "params")
      return some (r, { paramNames := params.map nameOfString, mvars := Array.replicate numMVars (mkMVar ⟨.anonymous⟩), expr })

/-- The formulas recorded since the last take. -/
def takeFormulas : ReplayM (Array Formula) :=
  modifyGet fun s => (s.logs.formulas, { s with logs.formulas := #[] })

/-- Start a view's logs: no rules used, no problems, no formulas. -/
def startView : ReplayM Unit :=
  modify fun s => { s with logs.used := #[], logs.problems := #[], logs.formulas := #[] }

/-- The record's own world: no locals, the bundle's table of terms. -/
def worldOf (terms : Array Node) : World := Id.run do
  let mut table : Record.Table := {}
  for n in terms do table := (table.add n).1
  return { table }

/-- The record as the replay reads it. -/
def envOf (terms : Array Node) (judgements : Array Judgement) : Env := Id.run do
  let mut byKey : Std.HashMap String Judgement := {}
  for g in judgements do
    byKey := byKey.insert (s!"{g.kind}|{g.texts}|{g.args}|{g.scope.map fun b => (b.name, b.type, b.bi, b.value)}") g
  return { judgements := byKey, terms, world₀ := worldOf terms }

/-- The state the replay starts from: the record's own world, nothing logged. -/
def initial (env : Env) : State := { world := env.world₀ }

/-- Run the replay over a record: a function of the record, the state and
the computation, with the state it ends in. -/
def run {α : Type} (env : Env) (s : State) (x : ReplayM α) : Except String α × State :=
  (x.run env).run.run s

end Imprimatur.Replay
