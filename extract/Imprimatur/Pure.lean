/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Imprimatur.Replay

/-!
# The pure host

The replay's host (`Imprimatur.Replay`) answers from the record over
references and `EIO`; this one does the same over a state monad, with no
`IO` anywhere: `PureM := ReaderT Env (ExceptT String (StateM State))`, the
state kept through a caught failure as Lean's is. Running it is a function
(`Pure.run`), so the model of the extractor (`model/`,
docs/verified-extraction.md, phase F) can take a part's printing, a view's
gathering, a formula's validation as functions of the record and prove
things of them by unfolding. The record, the questions and the decoding are
the replay's; what differs is the monad and the cells, which are slots of
the state rather than references.
-/

namespace Imprimatur.Pure

open Lean Meta Render

/-- The pure host's state: the replay's, with the cells as slots. -/
structure State where
  /-- The local context, outermost first. -/
  locals : Array Replay.Local := #[]
  /-- A counter for fresh names. -/
  fresh : Nat := 0
  /-- The types of the holes decoded from the record. -/
  holeTypes : Std.HashMap MVarId Expr := {}
  /-- The table of terms. -/
  table : Record.Table := {}
  /-- The formulas recorded since the last take. -/
  formulas : Array Formula := #[]
  /-- The events for the views that index the document. -/
  events : Array IndexEvent := #[]
  /-- The cells of strings (the rules used, the problems found), by slot. -/
  strings : Array (Array String) := #[]
  /-- The cells of atoms, by slot. -/
  atoms : Array (Array Atom) := #[]
  /-- The cells of binders opened, by slot. -/
  opened : Array (Array (FVarId × Name × Expr)) := #[]
  /-- The questions asked and not on record, each once. -/
  missing : Array String := #[]
  /-- What failed under a formula's budget, each once. -/
  failures : Array String := #[]
  deriving Inhabited

/-- The pure host's monad. -/
abbrev PureM := ReaderT Replay.Env (ExceptT String (StateM State))

/-- Fail. -/
def fail {α : Type} (msg : String) : PureM α := throw msg

/-- A fresh name. -/
def freshName (pre : String) : PureM Name := do
  let n := (← get).fresh
  modify fun s => { s with fresh := n + 1 }
  return Name.num (Name.mkSimple pre) n

instance : Record.Host PureM where
  instantiate e := pure e
  mvarType v := do
    let some t := (← get).holeTypes[v]? | fail s!"the hole {mkMVar v} has no recorded type"
    return t
  locals := do return (← get).locals.map fun l => { fvarId := l.fvarId, name := l.name, type := l.type, bi := l.bi }
  getTable := do return (← get).table
  setTable t := modify fun s => { s with table := t }

instance : Record.Fails PureM := ⟨fail⟩

/-! ## The record, decoded -/

/-- The node at an index. -/
def node (i : Nat) : PureM Node := do
  let some n := (← read).terms[i]? | fail s!"term {i} is not in the bundle's table"
  return n

/-- A universe level from the table (`Replay.level`). -/
def level (sc : Replay.Scope) (i : Nat) (fuel : Nat := Gather.maxFuel) : PureM Level :=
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

/-- A term from the table, in a scope (`Replay.term`). -/
def term (sc : Replay.Scope) (i : Nat) (fuel : Nat := Gather.maxFuel) : PureM Expr :=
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

/-- The scope of a judgement's answer (`Replay.answerScope`). -/
def answerScope (g : Judgement) (l : Record.Local) : PureM Replay.Scope := do
  let fvars := (← get).locals.map fun v => mkFVar v.fvarId
  let mut sc : Replay.Scope := { fvars }
  for (v, n) in l.holeNames.toList do sc := { sc with holes := sc.holes.insert n (mkMVar v) }
  for (v, n) in l.levelHoleNames.toList do sc := { sc with levelHoles := sc.levelHoles.insert n (.mvar v) }
  for n in g.levelHoles do
    unless sc.levelHoles.contains n do
      sc := { sc with levelHoles := sc.levelHoles.insert n (.mvar ⟨← freshName "pure.u"⟩) }
  for (n, t) in g.holes do
    unless sc.holes.contains n do
      let ty ← term sc t
      let v : MVarId := ⟨← freshName "pure"⟩
      modify fun s => { s with holeTypes := s.holeTypes.insert v ty }
      sc := { sc with holes := sc.holes.insert n (mkMVar v) }
  return sc

/-- The question, spelt as the record spells it (`Replay.question`). -/
def question (kind : String) (args : Array Expr) (texts : Array String) :
    PureM (String × Record.Local) := do
  let act : Record.InternM PureM String := do
    let scope ← Record.scope
    let args ← args.mapM Record.term
    return s!"{kind}|{texts}|{args}|{scope.map fun b => (b.name, b.type, b.bi, b.value)}"
  try act.run { instantiate := false, allowDead := true }
  catch e => fail s!"the question {kind} {texts} cannot be spelt: {e}"

/-- The answer on record to a question, decoded by `dec` in the answer's
scope; an error when there is none. -/
def ask {α : Type} (kind : String) (args : Array Expr) (texts : Array String)
    (dec : Replay.Scope → Json → PureM α) : PureM α := do
  let (key, l) ← question kind args texts
  match (← read).judgements[key]? with
  | some g => dec (← answerScope g l) g.answer
  | none =>
    modify fun s => { s with missing := if s.missing.contains key then s.missing else s.missing.push key }
    fail s!"no judgement on record for {kind} {texts}"

/-- A term, from its index. -/
def decTerm (sc : Replay.Scope) (j : Json) : PureM Expr := do
  let .ok i := j.getNat? | fail "the answer is not a term"
  term sc i

/-- A truth value. -/
def decBool (_ : Replay.Scope) (j : Json) : PureM Bool := do
  let .ok b := j.getBool? | fail "the answer is not a truth value"
  return b

/-- A string. -/
def decStr (_ : Replay.Scope) (j : Json) : PureM String := do
  let .ok s := j.getStr? | fail "the answer is not a string"
  return s

/-- `null` as `none`. -/
def decOpt {α : Type} (dec : Replay.Scope → Json → PureM α) (sc : Replay.Scope) (j : Json) :
    PureM (Option α) :=
  match j with
  | .null => pure none
  | j => some <$> dec sc j

/-- An array. -/
def decArr {α : Type} (dec : Replay.Scope → Json → PureM α) (sc : Replay.Scope) (j : Json) :
    PureM (Array α) := do
  let .ok xs := j.getArr? | fail "the answer is not an array"
  xs.mapM (dec sc)

/-- A field of an object. -/
def decField (j : Json) (k : String) : PureM Json := do
  let .ok v := j.getObjVal? k | fail s!"the answer has no {k}"
  return v

/-- A hole, from the term that is it. -/
def decMVar (sc : Replay.Scope) (j : Json) : PureM MVarId := do
  let .mvar v ← decTerm sc j | fail "the answer is not a hole"
  return v

/-! ## The host -/

/-- A cell of strings: a slot of the state. -/
def stringCell (a : Array String) : PureM (Cell PureM (Array String)) := do
  let i := (← get).strings.size
  modify fun s => { s with strings := s.strings.push a }
  return { get := do return ((← get).strings[i]?).getD #[],
           modify := fun f => modify fun s => { s with strings := s.strings.modify i f } }

/-- A cell of atoms: a slot of the state. -/
def atomCell (a : Array Atom) : PureM (Cell PureM (Array Atom)) := do
  let i := (← get).atoms.size
  modify fun s => { s with atoms := s.atoms.push a }
  return { get := do return ((← get).atoms[i]?).getD #[],
           modify := fun f => modify fun s => { s with atoms := s.atoms.modify i f } }

/-- A cell of binders opened: a slot of the state. -/
def openedCell (a : Array (FVarId × Name × Expr)) : PureM (Cell PureM (Array (FVarId × Name × Expr))) := do
  let i := (← get).opened.size
  modify fun s => { s with opened := s.opened.push a }
  return { get := do return ((← get).opened[i]?).getD #[],
           modify := fun f => modify fun s => { s with opened := s.opened.modify i f } }

/-- Open a local and continue under it; the local context is restored after. -/
def withLocal {α : Type} (n : Name) (bi : BinderInfo) (t : Expr) (k : Expr → PureM α) : PureM α := do
  let f : FVarId := ⟨← freshName "pure.x"⟩
  let saved := (← get).locals
  modify fun s => { s with locals := s.locals.push { fvarId := f, name := n, type := t, bi } }
  try
    let a ← k (mkFVar f)
    modify fun s => { s with locals := saved }
    return a
  catch e =>
    modify fun s => { s with locals := saved }
    throw e

/-- Rename locals and continue. -/
def withRenamed {α : Type} (rs : Array (FVarId × Name)) (k : PureM α) : PureM α := do
  let saved := (← get).locals
  modify fun s => { s with locals := s.locals.map fun l => match rs.find? (·.1 == l.fvarId) with
    | some (_, n) => { l with name := n }
    | none => l }
  try
    let a ← k
    modify fun s => { s with locals := saved }
    return a
  catch e =>
    modify fun s => { s with locals := saved }
    throw e

/-- The pure host, as the renderer's host: every judgement a lookup. -/
instance : Host PureM where
  atomsCell := atomCell #[]
  openedCell := openedCell #[]
  withLocal := withLocal
  withRenamed := withRenamed
  localName? f := do return ((← get).locals.find? (·.fvarId == f)).map (·.name)
  localType? f := do return ((← get).locals.find? (·.fvarId == f)).map (·.type)
  localBinderInfo? f := do return ((← get).locals.find? (·.fvarId == f)).map (·.bi)
  instantiate e := ask "instantiate" #[e] #[] decTerm
  attempt x := try some <$> x catch _ => pure none
  guard x := try .ok <$> x catch e => do
    modify fun s => { s with failures := if s.failures.contains e then s.failures else s.failures.push e }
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
    let f ← Record.formula tex explicit verdict e e' den agreed skeleton
    modify fun s => { s with formulas := s.formulas.push f }
    return .ok ()
  event ev := modify fun s => { s with events := s.events.push ev }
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
  events := do return (← get).events
  fail := fail

/-- The synonym equations of a notation variant, from the record (`Replay.synonyms`). -/
def synonyms (rules : Array NotationRule) (variant : Option String) :
    PureM (Array (NotationRule × AbstractMVarsResult)) :=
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
def takeFormulas : PureM (Array Formula) :=
  modifyGet fun s => (s.formulas, { s with formulas := #[] })

/-- The record as the pure host reads it (`Replay.run`'s preparation). -/
def envOf (terms : Array Node) (judgements : Array Judgement) : Replay.Env := Id.run do
  let mut byKey : Std.HashMap String Judgement := {}
  for g in judgements do
    byKey := byKey.insert (s!"{g.kind}|{g.texts}|{g.args}|{g.scope.map fun b => (b.name, b.type, b.bi, b.value)}") g
  return { judgements := byKey, terms }

/-- The state the pure host starts from: the bundle's table of terms. -/
def initial (terms : Array Node) : State := Id.run do
  let mut table : Record.Table := {}
  for n in terms do table := (table.add n).1
  return { table }

/-- Run the pure host over a record: a function of the record and the
computation, with the state it ends in. -/
def run {α : Type} (env : Replay.Env) (s : State) (x : PureM α) : Except String α × State :=
  (x.run env).run.run s

end Imprimatur.Pure
