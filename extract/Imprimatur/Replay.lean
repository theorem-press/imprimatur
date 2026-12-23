/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Imprimatur.Render
import Imprimatur.Prog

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

/-- A formula recorded for the audit (`Host.record`), raw: its terms as
they are, with the local context they were read in, for the export to
intern into its own table after a drive (`Imprimatur.Driven`); the pure
host's own table is reset by `isolated`, and is not the export's. -/
structure RawFormula where
  /-- The TeX. -/
  tex : String
  /-- How much is shown. -/
  explicit : Nat
  /-- The verdict. -/
  verdict : String
  /-- The part. -/
  part : Expr
  /-- The part as read. -/
  normalised : Expr
  /-- The denotation. -/
  denotation : Option Expr
  /-- Whether it agrees. -/
  agrees : Bool
  /-- The skeleton. -/
  skeleton : Option Expr
  /-- The local context. -/
  locals : Array Local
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
  /-- The same formulas, raw. -/
  rawFormulas : Array RawFormula := #[]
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
    opened := l.opened ++ l'.opened, formulas := l.formulas ++ l'.formulas,
    rawFormulas := l.rawFormulas ++ l'.rawFormulas, events := l.events ++ l'.events,
    missing := appendOnce l.missing l'.missing, failures := appendOnce l.failures l'.failures }

/-- An answer as the host decodes it: as the bundle encodes it (`enc`, a
term as its index in the table, a hole by its name), or raw, as Lean gave
it, a term the `Expr` it is (docs/verified-extraction.md, phase H). The
raw forms mirror the encoding's JSON, so that one decoder reads both. -/
inductive Answer where
  /-- As the bundle has it. -/
  | enc (j : Json)
  /-- A term, raw. -/
  | expr (e : Expr)
  /-- A truth value. -/
  | bool (b : Bool)
  /-- A string. -/
  | str (s : String)
  /-- A number. -/
  | num (n : Nat)
  /-- `none`. -/
  | null
  /-- An array. -/
  | arr (xs : Array Answer)
  /-- An object. -/
  | obj (fields : Array (String × Answer))
  deriving Inhabited

/-- A judgement as the run recorded it, raw: Lean's answer, or the message
of the exception it threw (the budget exhausted, say), and the holes the
answer mentions, each with its type, for interning later questions. -/
structure RawJudgement where
  /-- The answer, or what Lean threw. -/
  answer : Except String Answer
  /-- The holes the answer mentions, with their types. -/
  holes : Array (MVarId × Expr) := #[]
  deriving Inhabited

/-- A question as the run asked it, raw: its kind, its string and term
arguments, and the local context, the terms as they are, so that two
questions are the same only when they are literally the same (`beq`): a
question that mentions other holes than another, with the same spelling in
the record, is another question. -/
structure RawKey where
  /-- The kind. -/
  kind : String
  /-- The string arguments. -/
  texts : Array String
  /-- The term arguments. -/
  args : Array Expr
  /-- The local context. -/
  locals : Array Local

/-- Two locals are literally the same. -/
def Local.beq (a b : Local) : Bool :=
  a.fvarId == b.fvarId && a.name == b.name && a.type.equal b.type && a.bi == b.bi

/-- Two arrays are the same, element by element. -/
def arrayBeq {α : Type} (eq : α → α → Bool) (xs ys : Array α) : Bool :=
  xs.size == ys.size && (xs.zip ys).all fun (x, y) => eq x y

/-- Two questions are literally the same: `Expr.equal` on the terms, binder
names and annotations included. -/
def RawKey.beq (a b : RawKey) : Bool :=
  a.kind == b.kind && a.texts == b.texts && arrayBeq Expr.equal a.args b.args && arrayBeq Local.beq a.locals b.locals

/-- A question's hash, for the table's buckets: the terms' hashes are
cached in them. -/
def RawKey.hash (k : RawKey) : UInt64 :=
  let h := mixHash (Hashable.hash k.kind) (Hashable.hash k.texts)
  let h := k.args.foldl (fun h e => mixHash h e.hash) h
  k.locals.foldl (fun h l => mixHash (mixHash h (Hashable.hash l.fvarId)) l.type.hash) h

/-- The raw judgements, by question: buckets by the question's hash, each
searched in the order its questions were added. -/
abbrev RawTable := Std.HashMap UInt64 (Array (RawKey × RawJudgement))

/-- The judgement on record for a question: the first in its bucket that
is the same question. -/
def RawTable.find? (t : RawTable) (k : RawKey) : Option RawJudgement :=
  ((t[k.hash]?.getD #[]).find? (·.1.beq k)).map (·.2)

/-- Record a judgement, after those of its bucket. -/
def RawTable.insert (t : RawTable) (k : RawKey) (j : RawJudgement) : RawTable :=
  Std.HashMap.insert t k.hash ((t[k.hash]?.getD #[]).push (k, j))

/-- What the replay reads: the record, and the world a computation is
isolated in. -/
structure Env where
  /-- The judgements, by the question as `Judgements.record` spelt it. -/
  judgements : Std.HashMap String Judgement
  /-- The bundle's table of terms, which the judgements' terms index. -/
  terms : Array Node
  /-- The record's own world: no locals, the bundle's table. -/
  world₀ : World
  /-- The judgements raw, by the same key, as the run that wrote the record
  had them (phase H): consulted before the encoded ones; empty when the
  replay reads a bundle. -/
  raw : RawTable := {}
  /-- The debug variables set (`Host.flag`): a constant of the run, which
  the record keeps so that a replay answers as the run did. -/
  flags : String → Bool := fun _ => false
  /-- Whether the readings are compared with the judgements (`Host.checking`). -/
  checking : Bool := false
  /-- Whether the validation log is on (`Host.logging`). -/
  logging : Bool := false

/-- The record without its raw judgements: what the decoders and the
operations that ask nothing of the record read, so that what they answer
is, by definition, the same for every raw table
(docs/verified-extraction.md, phase H). -/
def Env.withoutRaw (env : Env) : Env := { env with raw := {} }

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
  -- The table is taken out of the world before `f` runs, so that `f` holds
  -- the only reference to it.
  modifyTable f := modifyGet fun w =>
    let t := w.table
    let w := { w with table := {} }
    let (a, t) := f t
    (a, { w with table := t })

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
  | .lam x bi t b => return .lam (Record.binderOfString x) (← term sc t fuel) (← term sc b fuel) (Record.binderInfoOf bi)
  | .pi x bi t b => return .forallE (Record.binderOfString x) (← term sc t fuel) (← term sc b fuel) (Record.binderInfoOf bi)
  | .letE x t v b nonDep =>
    return .letE (Record.binderOfString x) (← term sc t fuel) (← term sc v fuel) (← term sc b fuel) nonDep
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

/-- A question, raw, as asked from a state: the local context is the
state's. -/
def rawKey (s : State) (kind : String) (args : Array Expr) (texts : Array String) : RawKey :=
  { kind, texts, args, locals := s.world.locals }

/-- The state after a raw judgement is read: the types of the holes its
answer mentions are known. -/
def withHoles (j : RawJudgement) (s : State) : State :=
  { s with world.holeTypes := j.holes.foldl (fun m (v, t) => m.insert v t) s.world.holeTypes }

/-- A raw judgement, read: what Lean threw, thrown again; else the answer,
decoded by `dec` without the raw judgements in reach. -/
def readRaw {α : Type} (j : RawJudgement) (dec : Scope → Answer → ReplayM α) : ReplayM α := do
  modify (withHoles j)
  match j.answer with
  | .error msg => fail msg
  | .ok a => withReader Env.withoutRaw (dec {} a)

/-- The record without its encoded judgements: what an answer's decoding
reads, so that what it answers is, by definition, the same whatever else
the record holds (docs/verified-extraction.md, phase J). -/
def Env.withoutJudgements (env : Env) : Env := { env with judgements := {} }

/-- Run the decoding of an answer found on record: with the judgements out
of reach, and the questions missed left as they were. A decoder reads the
table of terms and asks nothing, so this changes nothing it computes; it is
written on the monad's representation, as `isolated` and `framed` are, so
that two facts hold of every decoder by this definition and need no proof
of each: a decoding reads no other judgement, and logs no question as
missed. The model's theorem that a host agreeing with the record prints
what the replay printed (`Model.run_agrees`) rests on both. -/
def decoding {α : Type} (x : ReplayM α) : ReplayM α := fun env s =>
  let (r, s') := x env.withoutJudgements s
  (r, { s' with logs.missing := s.logs.missing })

/-- The answer on record to a question: the raw judgement when the record
has the question, raw (`readRaw`); else the encoded one, decoded by `dec`
in the answer's scope (`decoding`); an error when there is none. -/
def ask {α : Type} (kind : String) (args : Array Expr) (texts : Array String)
    (dec : Scope → Answer → ReplayM α) : ReplayM α := do
  match (← read).raw.find? (rawKey (← get) kind args texts) with
  | some j => readRaw j dec
  | none =>
  let (key, l) ← question kind args texts
  match (← read).judgements[key]? with
  | some g => decoding do dec (← answerScope g l) (.enc g.answer)
  | none =>
    modify fun s => { s with logs.missing := appendOnce s.logs.missing #[key] }
    fail s!"no judgement on record for {kind} {texts}"

/-- A term, from its index, or raw. -/
def decTerm (sc : Scope) : Answer → ReplayM Expr
  | .enc j => do
    let .ok i := j.getNat? | fail "the answer is not a term"
    term sc i
  | .expr e => pure e
  | _ => fail "the answer is not a term"

/-- A truth value. -/
def decBool (_ : Scope) : Answer → ReplayM Bool
  | .enc j => do
    let .ok b := j.getBool? | fail "the answer is not a truth value"
    return b
  | .bool b => pure b
  | _ => fail "the answer is not a truth value"

/-- A string. -/
def decStr (_ : Scope) : Answer → ReplayM String
  | .enc j => do
    let .ok s := j.getStr? | fail "the answer is not a string"
    return s
  | .str s => pure s
  | _ => fail "the answer is not a string"

/-- A number. -/
def decNat (_ : Scope) : Answer → ReplayM Nat
  | .enc j => do
    let .ok n := j.getNat? | fail "the answer is not a number"
    return n
  | .num n => pure n
  | _ => fail "the answer is not a number"

/-- `null` as `none`. -/
def decOpt {α : Type} (dec : Scope → Answer → ReplayM α) (sc : Scope) : Answer → ReplayM (Option α)
  | .enc .null => pure none
  | .null => pure none
  | a => some <$> dec sc a

/-- An array. -/
def decArr {α : Type} (dec : Scope → Answer → ReplayM α) (sc : Scope) : Answer → ReplayM (Array α)
  | .enc j => do
    let .ok xs := j.getArr? | fail "the answer is not an array"
    xs.mapM fun j => dec sc (.enc j)
  | .arr xs => xs.mapM (dec sc)
  | _ => fail "the answer is not an array"

/-- A field of an object, when it has it. -/
def decField? (a : Answer) (k : String) : ReplayM (Option Answer) :=
  match a with
  | .enc j =>
    match j.getObjVal? k with
    | .ok v => pure (some (.enc v))
    | .error _ => pure none
  | .obj fields => pure ((fields.find? (·.1 == k)).map (·.2))
  | _ => fail "the answer is not an object"

/-- A field of an object. -/
def decField (a : Answer) (k : String) : ReplayM Answer := do
  let some v ← decField? a k | fail s!"the answer has no {k}"
  return v

/-- A hole, from the term that is it. -/
def decMVar (sc : Scope) (a : Answer) : ReplayM MVarId := do
  let .mvar v ← decTerm sc a | fail "the answer is not a hole"
  return v

/-- A matcher's application and its equations' types. -/
def decMatcher : Scope → Answer → ReplayM (Option (Matcher × Array Expr)) := decOpt fun sc j => do
  return ({ params := ← decArr decTerm sc (← decField j "params"), discrs := ← decArr decTerm sc (← decField j "discrs"),
            alts := ← decArr decTerm sc (← decField j "alts"), remaining := ← decArr decTerm sc (← decField j "remaining") },
          ← decArr decTerm sc (← decField j "eqns"))

/-- A module's name, or `none`. -/
def decModule : Scope → Answer → ReplayM (Option Name) := decOpt fun sc j => do return nameOfString (← decStr sc j)

/-- A reading's denotation, or the error. -/
def decDenotation (r : Validate.Reading) (sc : Scope) (j : Answer) : ReplayM (Except String Denote.Denotation) := do
  if let some msg ← decField? j "error" then return .error (← decStr sc msg)
  let gaps ← decNat sc (← decField j "gaps")
  return .ok { term := ← decTerm sc (← decField j "term"), insts := ← decArr decMVar sc (← decField j "insts"),
               gaps, reading := r }

/-- A rule's signature: its term and universe parameters. -/
def decSignature : Scope → Answer → ReplayM (Option (Expr × Array Name)) := decOpt fun sc j => do
  let names ← decArr decStr sc (← decField j "names")
  return (← decTerm sc (← decField j "term"), names.map nameOfString)

/-- A type's code: two strings. -/
def decTypeCode (sc : Scope) (j : Answer) : ReplayM (String × String) := do
  match (← decArr decStr sc j).toList with
  | [a, b] => return (a, b)
  | _ => fail "the type's code is not two strings"

/-- Names. -/
def decNames : Scope → Answer → ReplayM (Array Name) := decArr fun sc j => do return nameOfString (← decStr sc j)

/-! ## The host -/

/-- The cell of the rules used: the logs' `used`. -/
def usedCell : Cell ReplayM (Array String) :=
  { get := do return (← get).logs.used, modify := fun f => modify fun s => { s with logs.used := f s.logs.used } }

/-- What an update of the problems leaves: those before it, then what it
added after them. The problems only grow, by definition, whatever the
update; for a push, as the renderer makes, it is the push
(`Model.appendOnly_push`), so that every computation keeps the problems
(docs/verified-extraction.md, phase H), as `framed` makes a block keep
them. -/
def appendOnly (ps qs : Array String) : Array String := ps ++ qs.extract ps.size qs.size

/-- The cell of the problems found: the logs' `problems`, append-only
(`appendOnly`). -/
def problemsCell : Cell ReplayM (Array String) :=
  { get := do return (← get).logs.problems,
    modify := fun f => modify fun s => { s with logs.problems := appendOnly s.logs.problems (f s.logs.problems) } }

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

/-- The locals, renamed. -/
def renameLocals (rs : Array (FVarId × Name)) (locals : Array Local) : Array Local :=
  locals.map fun l => match rs.find? (·.1 == l.fvarId) with
    | some (_, n) => { l with name := n }
    | none => l

/-- Rename locals and continue; the names are restored after. -/
def withRenamed {α : Type} (rs : Array (FVarId × Name)) (k : ReplayM α) : ReplayM α := do
  let saved := (← get).world.locals
  modify fun s => { s with world.locals := renameLocals rs s.world.locals }
  let r : Except String α ← tryCatch (.ok <$> k) (fun e => pure (.error e))
  modify fun s => { s with world.locals := saved }
  match r with
  | .ok a => pure a
  | .error e => throw e

/-- The pure host's cells for syntax (`Prog.Cells`): the logs' slots of
atoms and binders opened, as `atomCell` and `openedCell` keep them, and
the logs' rules used and problems found. -/
instance : Prog.Cells ReplayM where
  newAtoms := do
    let i := (← get).logs.atoms.size
    modify fun s => { s with logs.atoms := s.logs.atoms.push #[] }
    return i
  getAtoms i := do return ((← get).logs.atoms[i]?).getD #[]
  modifyAtoms i f := modify fun s => { s with logs.atoms := s.logs.atoms.modify i f }
  newOpened := do
    let i := (← get).logs.opened.size
    modify fun s => { s with logs.opened := s.logs.opened.push #[] }
    return i
  getOpened i := do return ((← get).logs.opened[i]?).getD #[]
  modifyOpened i f := modify fun s => { s with logs.opened := s.logs.opened.modify i f }
  getUsed := usedCell.get
  modifyUsed := usedCell.modify
  getProblems := problemsCell.get
  modifyProblems := problemsCell.modify

/-- A question the record holds, as `ask` asks it: its kind, its term and
string arguments, and its answer's decoder. -/
structure Asked (α : Type) where
  /-- The kind. -/
  kind : String
  /-- The term arguments. -/
  args : Array Expr
  /-- The string arguments. -/
  texts : Array String
  /-- The answer's decoder. -/
  dec : Scope → Answer → ReplayM α

/-- The questions the record holds, by operation (`Prog.Op`, phase H): the
judgements and the development's metadata, each with its key's parts and
its decoder; `none` for the cells, the logs and the clocks, which are the
host's own. The host's methods are these, so that an operation runs as
`ask` of its question (`askOp`), in the run and in the replay alike. -/
def Op.asked : (q : Prog.Op) → Option (Asked q.ans)
  | .instantiate e => some ⟨"instantiate", #[e], #[], decTerm⟩
  | .isProp t => some ⟨"prop", #[t], #[], decBool⟩
  | .inferType e => some ⟨"type", #[e], #[], decTerm⟩
  | .defEqR a b => some ⟨"defeq", #[a, b], #[], decBool⟩
  | .isProof e => some ⟨"proof", #[e], #[], decBool⟩
  | .typeKey t => some ⟨"sortkey", #[t], #[], decStr⟩
  | .print strip e explicit width =>
    some ⟨"print", #[e], strip.map (·.toString) ++ #[toString explicit, toString width], decStr⟩
  | .matcher e => some ⟨"matcher", #[e], #[], decMatcher⟩
  | .isMatcherApp e => some ⟨"ismatcher", #[e], #[], decBool⟩
  | .moduleOf? n => some ⟨"module", #[], #[n.toString], decModule⟩
  | .signatureMismatch p bs e => some ⟨"signature-mismatch", #[e] ++ bs.map (·.2),
    #[toString (repr p)] ++ bs.map (·.1.toString), decOpt decStr⟩
  | .applyEquation ab args => some ⟨"equation", #[ab.expr] ++ args,
    #[toString ab.numMVars] ++ ab.paramNames.map (·.toString), decTerm⟩
  | .denote _ atoms r τ => some ⟨"denote", atoms.filterMap (·.expr) ++ τ.toArray,
    #[toString (repr r), if τ.isSome then "τ" else "-"] ++ atoms.map Judgements.atomKey, decDenotation r⟩
  | .wellTyped e insts τ => some ⟨"typed", #[e] ++ insts.map mkMVar ++ τ.toArray, #[if τ.isSome then "τ" else "-"], decBool⟩
  | .agrees e d => some ⟨"agrees", #[e, d.term] ++ d.insts.map mkMVar, #[toString d.gaps], decBool⟩
  | .openHoles e => some ⟨"holes", #[e], #[], decArr decMVar⟩
  | .mvarType? h => some ⟨"mvartype", #[mkMVar h], #[], decOpt decTerm⟩
  | .docString? n => some ⟨"doc", #[], #[n.toString], decOpt decStr⟩
  | .eqnTypes? n => some ⟨"eqns", #[], #[n.toString], decOpt (decArr decTerm)⟩
  | .auxiliary n => some ⟨"auxiliary", #[], #[n.toString], decBool⟩
  | .delta? e => some ⟨"delta", #[e], #[], decOpt decTerm⟩
  | .endsInProp t => some ⟨"endsinprop", #[t], #[], decBool⟩
  | .signature p => some ⟨"signature", #[], #[toString (repr p)], decSignature⟩
  | .typeCode strip ty levelParams => some ⟨"typecode", #[ty], strip.map (·.toString) ++ #["|"] ++ levelParams, decTypeCode⟩
  | .notationConsts => some ⟨"notation-consts", #[], #[], decNames⟩
  | _ => none

/-- The record holds an answer to a question exactly when its role says so
(`Prog.Op.role`): the questions Lean is trusted for are the ones written
down. -/
theorem asked_isSome (q : Prog.Op) : (Op.asked q).isSome = q.role.recorded := by
  cases q <;> rfl

/-- An operation, as the question it is: the answer on record; an error for
an operation that is no question. -/
def askOp (q : Prog.Op) : ReplayM q.ans :=
  match Op.asked q with
  | some a => ask a.kind a.args a.texts a.dec
  | none => fail "the operation is no question of the record"

/-- The replay, as the renderer's host: every judgement a lookup, the
question as `Op.asked` spells it (`Replay.op_run_asked` checks the two
agree, by definition). -/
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
  matcher e := ask "matcher" #[e] #[] decMatcher
  isMatcherApp e := ask "ismatcher" #[e] #[] decBool
  moduleOf? n := ask "module" #[] #[n.toString] decModule
  litEq e v := pure (e.consumeMData == v.consumeMData)
  signatureMismatch p bs e := ask "signature-mismatch" (#[e] ++ bs.map (·.2))
    (#[toString (repr p)] ++ bs.map (·.1.toString)) (decOpt decStr)
  applyEquation ab args := ask "equation" (#[ab.expr] ++ args)
    (#[toString ab.numMVars] ++ ab.paramNames.map (·.toString)) decTerm
  denote _ atoms r τ := ask "denote" (atoms.filterMap (·.expr) ++ τ.toArray)
    (#[toString (repr r), if τ.isSome then "τ" else "-"] ++ atoms.map Judgements.atomKey) (decDenotation r)
  wellTyped e insts τ := ask "typed" (#[e] ++ insts.map mkMVar ++ τ.toArray) #[if τ.isSome then "τ" else "-"] decBool
  agrees e d := ask "agrees" (#[e, d.term] ++ d.insts.map mkMVar) #[toString d.gaps] decBool
  openHoles e := ask "holes" #[e] #[] (decArr decMVar)
  mvarType? h := ask "mvartype" #[mkMVar h] #[] (decOpt decTerm)
  record tex explicit verdict e e' den agreed skeleton := do
    let f ← onWorld (Record.formula tex explicit verdict e e' den agreed skeleton)
    modify fun s => { s with logs.formulas := s.logs.formulas.push f,
                             logs.rawFormulas := s.logs.rawFormulas.push
                               { tex, explicit, verdict, part := e, normalised := e', denotation := den, agrees := agreed,
                                 skeleton, locals := s.world.locals } }
    return .ok ()
  event ev := modify fun s => { s with logs.events := s.logs.events.push ev }
  now := pure 0
  heartbeats := pure 0
  flag name := do return (← read).flags name
  eprintln _ := pure ()
  trace _ := pure ()
  checking := do return (← read).checking
  note _ _ _ _ := pure ()
  mark _ := pure ()
  timing _ _ _ _ := pure ()
  logging := do return (← read).logging
  log _ _ := pure ()
  docString? n := ask "doc" #[] #[n.toString] (decOpt decStr)
  eqnTypes? n := ask "eqns" #[] #[n.toString] (decOpt (decArr decTerm))
  auxiliary n := ask "auxiliary" #[] #[n.toString] decBool
  delta? e := ask "delta" #[e] #[] (decOpt decTerm)
  endsInProp t := ask "endsinprop" #[t] #[] decBool
  signature p := ask "signature" #[] #[toString (repr p)] decSignature
  typeCode strip ty levelParams := ask "typecode" #[ty] (strip.map (·.toString) ++ #["|"] ++ levelParams) decTypeCode
  notationConsts := ask "notation-consts" #[] #[] decNames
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
      let numMVars ← decNat sc (← decField x "mvars")
      let params ← decArr decStr sc (← decField x "params")
      return some (r, { paramNames := params.map nameOfString, mvars := Array.replicate numMVars (mkMVar ⟨.anonymous⟩), expr })

/-- The formulas recorded since the last take. -/
def takeFormulas : ReplayM (Array Formula) :=
  modifyGet fun s => (s.logs.formulas, { s with logs.formulas := #[], logs.rawFormulas := #[] })

/-- Start a view's logs: no rules used, no problems, no formulas. -/
def startView : ReplayM Unit :=
  modify fun s => { s with logs.used := #[], logs.problems := #[], logs.formulas := #[], logs.rawFormulas := #[] }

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
