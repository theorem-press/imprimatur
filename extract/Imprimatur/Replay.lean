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

/-- What the replay reads: the record. -/
structure Env where
  /-- The judgements, by the question as `Judgements.record` spelt it. -/
  judgements : Std.HashMap String Judgement
  /-- The bundle's table of terms, which the judgements' terms index. -/
  terms : Array Node

/-- The replay's state. -/
structure State where
  /-- The local context, outermost first. -/
  locals : Array Local := #[]
  /-- A counter for fresh names. -/
  fresh : Nat := 0
  /-- The types of the holes decoded from the record. -/
  holeTypes : Std.HashMap MVarId Expr := {}
  /-- The table of terms: the bundle's, and what the replay interns after it. -/
  table : Record.Table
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

/-- The replay's monad: the record read, the state in a reference (so that
a failure caught leaves what was done, as Lean's state does), and failure.
The cells the renderer keeps its logs in are references too; nothing else
of Lean is used. -/
abbrev ReplayM := ReaderT Env (StateRefT State (EIO String))

/-- Fail. -/
def fail {α : Type} (msg : String) : ReplayM α := throw msg

/-- A fresh name. -/
def freshName (pre : String) : ReplayM Name := do
  let n := (← get).fresh
  modify fun s => { s with fresh := n + 1 }
  return Name.num (Name.mkSimple pre) n

/-- The table, as interning reads it. -/
instance : Record.Host ReplayM where
  instantiate e := pure e
  mvarType v := do
    let some t := (← get).holeTypes[v]? | fail s!"the hole {mkMVar v} has no recorded type"
    return t
  locals := do return (← get).locals.map fun l => { fvarId := l.fvarId, name := l.name, type := l.type, bi := l.bi }
  getTable := do return (← get).table
  setTable t := modify fun s => { s with table := t }

instance : Record.Fails ReplayM := ⟨fail⟩

/-! ## Decoding the record -/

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

/-- A universe level from the table. -/
partial def level (sc : Scope) (i : Nat) : ReplayM Level := do
  match ← node i with
  | .lzero => pure .zero
  | .lsucc l => .succ <$> level sc l
  | .lmax a b => return .max (← level sc a) (← level sc b)
  | .limax a b => return .imax (← level sc a) (← level sc b)
  | .lparam n => pure (.param (nameOfString n))
  | .lhole n =>
    let some l := sc.levelHoles[n]? | fail s!"the universe hole {n} is not declared"
    pure l
  | _ => fail s!"term {i} is not a universe level"

/-- A term from the table, in a scope: the record's variables and holes are
the replay's. -/
partial def term (sc : Scope) (i : Nat) : ReplayM Expr := do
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
  | .const n ls => return .const (nameOfString n) (← ls.toList.mapM (level sc))
  | .app f a => return .app (← term sc f) (← term sc a)
  | .lam x bi t b => return .lam (nameOfString x) (← term sc t) (← term sc b) (Record.binderInfoOf bi)
  | .pi x bi t b => return .forallE (nameOfString x) (← term sc t) (← term sc b) (Record.binderInfoOf bi)
  | .letE x t v b nonDep => return .letE (nameOfString x) (← term sc t) (← term sc v) (← term sc b) nonDep
  | .natLit n => pure (.lit (.natVal n))
  | .strLit s => pure (.lit (.strVal s))
  | .proj s k e => return .proj (nameOfString s) k (← term sc e)
  | _ => fail s!"term {i} is a universe level, not a term"

/-- The scope of a judgement's answer: the variables are the local context,
the holes those of the question's arguments, named as the replay named
them (`Record.Local.holeNames`), and those of the answer, made fresh with
the types the record gives them. -/
def answerScope (g : Judgement) (l : Record.Local) : ReplayM Scope := do
  let fvars := (← get).locals.map fun v => mkFVar v.fvarId
  let mut sc : Scope := { fvars }
  for (v, n) in l.holeNames.toList do sc := { sc with holes := sc.holes.insert n (mkMVar v) }
  for (v, n) in l.levelHoleNames.toList do sc := { sc with levelHoles := sc.levelHoles.insert n (.mvar v) }
  for n in g.levelHoles do
    unless sc.levelHoles.contains n do
      sc := { sc with levelHoles := sc.levelHoles.insert n (.mvar ⟨← freshName "replay.u"⟩) }
  for (n, t) in g.holes do
    unless sc.holes.contains n do
      let ty ← term sc t
      let v : MVarId := ⟨← freshName "replay"⟩
      modify fun s => { s with holeTypes := s.holeTypes.insert v ty }
      sc := { sc with holes := sc.holes.insert n (mkMVar v) }
  return sc

/-! ## Asking the record -/

/-- The question, spelt as `Judgements.record` spells it: the kind, the
string arguments, the term arguments interned, and the local context. -/
def question (kind : String) (args : Array Expr) (texts : Array String) :
    ReplayM (String × Record.Local) := do
  let act : Record.InternM ReplayM String := do
    let scope ← Record.scope
    let args ← args.mapM Record.term
    return s!"{kind}|{texts}|{args}|{scope.map fun b => (b.name, b.type, b.bi, b.value)}"
  try act.run { instantiate := false, allowDead := true }
  catch e => fail s!"the question {kind} {texts} cannot be spelt: {e}"

/-- The answer on record to a question, decoded by `dec` in the answer's
scope; an error when there is none. -/
def ask {α : Type} (kind : String) (args : Array Expr) (texts : Array String)
    (dec : Scope → Json → ReplayM α) : ReplayM α := do
  let (key, l) ← question kind args texts
  match (← read).judgements[key]? with
  | some g => dec (← answerScope g l) g.answer
  | none =>
    modify fun s => { s with missing := if s.missing.contains key then s.missing else s.missing.push key }
    -- IMPRIMATUR_REPLAY_DEBUG=1 prints the question as the replay asked it.
    if (← (IO.getEnv "IMPRIMATUR_REPLAY_DEBUG" : BaseIO _)) == some "1" then
      let locals := (← get).locals.map fun l => s!"{l.name} : {l.type}"
      discard <| (IO.eprintln s!"replay: no judgement for {kind} {texts}\n  args {args}\n  locals {locals}" : IO Unit).toBaseIO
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
def decOpt {α : Type} (dec : Scope → Json → ReplayM α) (sc : Scope) (j : Json) : ReplayM (Option α) :=
  match j with
  | .null => pure none
  | j => some <$> dec sc j

/-- An array. -/
def decArr {α : Type} (dec : Scope → Json → ReplayM α) (sc : Scope) (j : Json) : ReplayM (Array α) := do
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

/-- A cell: a reference. -/
def cell {α : Type} (a : α) : ReplayM (Cell ReplayM α) := do
  let r ← (IO.mkRef a : BaseIO _)
  return { get := (r.get : BaseIO α), modify := fun f => (r.modify f : BaseIO Unit) }

/-- Open a local and continue under it; the local context is restored after. -/
def withLocal {α : Type} (n : Name) (bi : BinderInfo) (t : Expr) (k : Expr → ReplayM α) : ReplayM α := do
  let f : FVarId := ⟨← freshName "replay.x"⟩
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
def withRenamed {α : Type} (rs : Array (FVarId × Name)) (k : ReplayM α) : ReplayM α := do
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

/-- The replay as the renderer's host. -/
instance : Host ReplayM where
  atomsCell := cell #[]
  openedCell := cell #[]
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
  -- The debug flags and output are the process's, as in Lean's host, so that
  -- a replay can be watched as an export is.
  flag name := do return (← (IO.getEnv name : BaseIO _)) == some "1"
  eprintln s := discard <| (IO.eprintln s : IO Unit).toBaseIO
  trace msg := do
    if (← (IO.getEnv "IMPRIMATUR_DENOTE_TRACE" : BaseIO _)) == some "1" then
      discard <| (IO.eprintln s!"denote: {← msg}" : IO Unit).toBaseIO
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

/-- The synonym equations of a notation variant, from the record
(`Entry.validatingCtx` records them): each rule's, by the rule's origin
and template. -/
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
      -- The holes themselves are not kept: the equation is applied through
      -- the record, keyed by their number.
      return some (r, { paramNames := params.map nameOfString, mvars := Array.replicate numMVars (mkMVar ⟨.anonymous⟩), expr })

/-- The formulas recorded since the last take. -/
def takeFormulas : ReplayM (Array Formula) :=
  modifyGet fun s => (s.formulas, { s with formulas := #[] })

/-- Run the replay over a record, with the bundle's table of terms, from a
clean state. -/
def run {α : Type} (terms : Array Node) (judgements : Array Judgement) (x : ReplayM α) :
    EIO String (α × State) := do
  let mut byKey : Std.HashMap String Judgement := {}
  for g in judgements do
    byKey := byKey.insert (s!"{g.kind}|{g.texts}|{g.args}|{g.scope.map fun b => (b.name, b.type, b.bi, b.value)}") g
  let mut table : Record.Table := {}
  for n in terms do table := (table.add n).1
  (x.run { judgements := byKey, terms }).run { table }

end Imprimatur.Replay
