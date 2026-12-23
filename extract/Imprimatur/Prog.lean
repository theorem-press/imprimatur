/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Imprimatur.Render

/-!
# The views' computations as syntax

The renderer and the views are written over a host (`Imprimatur.Render.Host`),
polymorphic in its monad since phase D of docs/verified-extraction.md. This
module gives them one more host, `Prog`, whose computations are data: a
tree with a node for each question asked of the host and the continuation
on its answer, so that what a view computes is a function of the host's
answers and of nothing else about the host, by construction (phase H).

A free monad over the host's operations would be the usual thing, but the
scoped operations (`isolated`, `framed`, `withLocal`, `withRenamed`,
`attempt`, `guard`) run a sub-computation of some other type, and a node
holding one would quantify over that type, which puts the tree in `Type 1`,
where `Host` cannot take it. Instead a tree `Prog.Tree α n` is indexed by a depth `n`,
the number of scopes open around it: a scope's node holds its body at depth
`n + 1`, and the body's leaves are not answers but `exit` nodes holding the
program to continue with at depth `n`, after the scope is left. A program
at depth 0 ends in an answer. `Monad Prog` binds into the leaves and
through the exits; `Host Prog` builds the nodes, lifting the body of a
scope one depth with `lift`, so that every program it makes is well scoped
by its type.

`Prog.run` interprets a program in any host that also keeps the renderer's
cells by slot (`Cells`): at depth 0 it answers; at depth `n + 1` it answers
the computation to run after the enclosing scope, which the scope's node
runs once the host has left the scope. That it is a homomorphism (running
a program bound to a continuation is running the program then the
continuation, and each method of `Host Prog` runs as the host's own
method) is proved in the model (`Model.Prog`), and the pure host's
instances are there too (`Model.ProgReplay`).
-/

namespace Imprimatur

open Lean Meta Render

namespace Prog

/-- A question asked of the host that returns data: each method of
`Render.Host` that takes no computation, and the operations on the cells
the renderer keeps (a formula's atoms, a matcher's binders, the rules
used, the problems found), by slot. -/
inductive Op where
  /-- `Cells.newAtoms`. -/
  | newAtoms
  /-- `Cells.getAtoms`. -/
  | getAtoms (i : Nat)
  /-- `Cells.modifyAtoms`. -/
  | modifyAtoms (i : Nat) (f : Array Atom → Array Atom)
  /-- `Cells.newOpened`. -/
  | newOpened
  /-- `Cells.getOpened`. -/
  | getOpened (i : Nat)
  /-- `Cells.modifyOpened`. -/
  | modifyOpened (i : Nat) (f : Array (FVarId × Name × Expr) → Array (FVarId × Name × Expr))
  /-- `Cells.getUsed`. -/
  | getUsed
  /-- `Cells.modifyUsed`. -/
  | modifyUsed (f : Array String → Array String)
  /-- `Cells.getProblems`. -/
  | getProblems
  /-- `Cells.modifyProblems`. -/
  | modifyProblems (f : Array String → Array String)
  /-- `Host.localName?`. -/
  | localName? (f : FVarId)
  /-- `Host.localType?`. -/
  | localType? (f : FVarId)
  /-- `Host.localBinderInfo?`. -/
  | localBinderInfo? (f : FVarId)
  /-- `Host.instantiate`. -/
  | instantiate (e : Expr)
  /-- `Host.isProp`. -/
  | isProp (t : Expr)
  /-- `Host.inferType`. -/
  | inferType (e : Expr)
  /-- `Host.defEqR`. -/
  | defEqR (a b : Expr)
  /-- `Host.isProof`. -/
  | isProof (e : Expr)
  /-- `Host.typeKey`. -/
  | typeKey (t : Expr)
  /-- `Host.print`. -/
  | print (strip : Array Name) (e : Expr) (explicit : Bool) (width : Nat)
  /-- `Host.matcher`. -/
  | matcher (e : Expr)
  /-- `Host.isMatcherApp`. -/
  | isMatcherApp (e : Expr)
  /-- `Host.moduleOf?`. -/
  | moduleOf? (n : Name)
  /-- `Host.litEq`. -/
  | litEq (e v : Expr)
  /-- `Host.signatureMismatch`. -/
  | signatureMismatch (p : Pat) (bs : Array (Name × Expr)) (e : Expr)
  /-- `Host.applyEquation`. -/
  | applyEquation (ab : AbstractMVarsResult) (args : Array Expr)
  /-- `Host.denote`. -/
  | denote (rules : Array NotationRule) (atoms : Array Atom) (r : Validate.Reading) (τ : Option Expr)
  /-- `Host.wellTyped`. -/
  | wellTyped (e : Expr) (insts : Array MVarId) (τ : Option Expr)
  /-- `Host.agrees`. -/
  | agrees (e : Expr) (d : Denote.Denotation)
  /-- `Host.openHoles`. -/
  | openHoles (e : Expr)
  /-- `Host.mvarType?`. -/
  | mvarType? (h : MVarId)
  /-- `Host.record`. -/
  | record (tex : String) (explicit : Nat) (verdict : String) (e e' : Expr) (den : Option Expr)
      (agreed : Bool) (skeleton : Option Expr)
  /-- `Host.event`. -/
  | event (ev : IndexEvent)
  /-- `Host.now`. -/
  | now
  /-- `Host.heartbeats`. -/
  | heartbeats
  /-- `Host.flag`. -/
  | flag (name : String)
  /-- `Host.eprintln`. -/
  | eprintln (s : String)
  /-- `Host.checking`. -/
  | checking
  /-- `Host.note`. -/
  | note (kind : String) (decided against : Bool) (what : String)
  /-- `Host.mark`. -/
  | mark (name : String)
  /-- `Host.timing`. -/
  | timing (kind since : String) (spans : List (String × String × String)) (fields : List (String × Json))
  /-- `Host.logging`. -/
  | logging
  /-- `Host.log`. -/
  | log (spans : List (String × String × String)) (fields : List (String × Json))
  /-- `Host.docString?`. -/
  | docString? (n : Name)
  /-- `Host.eqnTypes?`. -/
  | eqnTypes? (n : Name)
  /-- `Host.auxiliary`. -/
  | auxiliary (n : Name)
  /-- `Host.delta?`. -/
  | delta? (e : Expr)
  /-- `Host.endsInProp`. -/
  | endsInProp (t : Expr)
  /-- `Host.signature`. -/
  | signature (p : Pat)
  /-- `Host.typeCode`. -/
  | typeCode (strip : Array Name) (ty : Expr) (levelParams : Array String)
  /-- `Host.notationConsts`. -/
  | notationConsts
  /-- `Host.events`. -/
  | events

/-- The type of a question's answer. -/
abbrev Op.ans : Op → Type
  | .newAtoms => Nat
  | .getAtoms _ => Array Atom
  | .modifyAtoms _ _ => Unit
  | .newOpened => Nat
  | .getOpened _ => Array (FVarId × Name × Expr)
  | .modifyOpened _ _ => Unit
  | .getUsed => Array String
  | .modifyUsed _ => Unit
  | .getProblems => Array String
  | .modifyProblems _ => Unit
  | .localName? _ => Option Name
  | .localType? _ => Option Expr
  | .localBinderInfo? _ => Option BinderInfo
  | .instantiate _ => Expr
  | .isProp _ => Bool
  | .inferType _ => Expr
  | .defEqR _ _ => Bool
  | .isProof _ => Bool
  | .typeKey _ => String
  | .print _ _ _ _ => String
  | .matcher _ => Option (Matcher × Array Expr)
  | .isMatcherApp _ => Bool
  | .moduleOf? _ => Option Name
  | .litEq _ _ => Bool
  | .signatureMismatch _ _ _ => Option String
  | .applyEquation _ _ => Expr
  | .denote _ _ _ _ => Except String Denote.Denotation
  | .wellTyped _ _ _ => Bool
  | .agrees _ _ => Bool
  | .openHoles _ => Array MVarId
  | .mvarType? _ => Option Expr
  | .record _ _ _ _ _ _ _ _ => Except String Unit
  | .event _ => Unit
  | .now => Nat
  | .heartbeats => Nat
  | .flag _ => Bool
  | .eprintln _ => Unit
  | .checking => Bool
  | .note _ _ _ _ => Unit
  | .mark _ => Unit
  | .timing _ _ _ _ => Unit
  | .logging => Bool
  | .log _ _ => Unit
  | .docString? _ => Option String
  | .eqnTypes? _ => Option (Array Expr)
  | .auxiliary _ => Bool
  | .delta? _ => Option Expr
  | .endsInProp _ => Bool
  | .signature _ => Option (Expr × Array Name)
  | .typeCode _ _ _ => String × String
  | .notationConsts => Array Name
  | .events => Array IndexEvent

/-- What a question is to the trusted base (docs/verified-extraction.md,
phase K, step 1). The record holds the answers to two of the five
(`Op.Role.recorded`, and `Replay.asked_isSome`); those are what Lean is
trusted for, and of them the first is what a formula's verdict rests on. -/
inductive Op.Role where
  /-- Lean's judgement of a reading, which a formula's verdict (validated,
  misread, ambiguous) is decided from: what the reading denotes, whether
  that is well typed, which holes the text leaves open, and whether it
  agrees with the part rendered (`Render.read`, `Render.decide`). -/
  | reading
  /-- Any other question of Lean or of the development: what is printed
  (a term instantiated, typed, compared, printed, a matcher taken apart)
  and what is said of a constant (its module, docstring, equations). -/
  | lean
  /-- The scope a question is asked in: a local variable's name, type and
  binder. The host's own; the record spells the scope out with each
  question, and holds no answer for these. -/
  | scope
  /-- The renderer's cells: its own state, and no question of anything. -/
  | cell
  /-- The logs, the clocks and the run's settings, and a literal compared
  as syntax: nothing a rendering or a verdict is read from in the record. -/
  | host
  deriving DecidableEq, Repr

/-- Whether the record holds answers to the questions of a role. -/
def Op.Role.recorded : Op.Role → Bool
  | .reading | .lean => true
  | _ => false

/-- The role of a question. -/
def Op.role : Op → Op.Role
  | .denote .. | .wellTyped .. | .agrees .. | .openHoles .. => .reading
  | .instantiate .. | .isProp .. | .inferType .. | .defEqR .. | .isProof .. | .typeKey ..
  | .print .. | .matcher .. | .isMatcherApp .. | .moduleOf? .. | .signatureMismatch ..
  | .applyEquation .. | .mvarType? .. | .docString? .. | .eqnTypes? .. | .auxiliary ..
  | .delta? .. | .endsInProp .. | .signature .. | .typeCode .. | .notationConsts => .lean
  | .localName? .. | .localType? .. | .localBinderInfo? .. => .scope
  | .newAtoms | .getAtoms .. | .modifyAtoms .. | .newOpened | .getOpened .. | .modifyOpened ..
  | .getUsed | .modifyUsed .. | .getProblems | .modifyProblems .. => .cell
  | .litEq .. | .record .. | .event .. | .now | .heartbeats | .flag .. | .eprintln .. | .checking
  | .note .. | .mark .. | .timing .. | .logging | .log .. | .events => .host

/-- The cells a host keeps for the renderer, by slot: the atoms of a formula
and the binders a matcher opens, a fresh slot each (`Host.atomsCell`,
`Host.openedCell`), and the rules used and the problems found, which the
renderer's context holds (`Ctx.used`, `Ctx.problems`). A program names a
cell by its slot, since it cannot hold the host's own. -/
class Cells (m : Type → Type) where
  /-- A fresh slot of atoms. -/
  newAtoms : m Nat
  /-- A slot's atoms. -/
  getAtoms : Nat → m (Array Atom)
  /-- Update a slot's atoms. -/
  modifyAtoms : Nat → (Array Atom → Array Atom) → m Unit
  /-- A fresh slot of binders opened. -/
  newOpened : m Nat
  /-- A slot's binders. -/
  getOpened : Nat → m (Array (FVarId × Name × Expr))
  /-- Update a slot's binders. -/
  modifyOpened : Nat → (Array (FVarId × Name × Expr) → Array (FVarId × Name × Expr)) → m Unit
  /-- The rules used. -/
  getUsed : m (Array String)
  /-- Update the rules used. -/
  modifyUsed : (Array String → Array String) → m Unit
  /-- The problems found. -/
  getProblems : m (Array String)
  /-- Update the problems found. -/
  modifyProblems : (Array String → Array String) → m Unit

/-- A question, asked of a host. -/
def Op.run {m : Type → Type} [Monad m] [Host m] [Cells m] : (q : Op) → m q.ans
  | .newAtoms => Cells.newAtoms
  | .getAtoms i => Cells.getAtoms i
  | .modifyAtoms i f => Cells.modifyAtoms i f
  | .newOpened => Cells.newOpened
  | .getOpened i => Cells.getOpened i
  | .modifyOpened i f => Cells.modifyOpened i f
  | .getUsed => Cells.getUsed
  | .modifyUsed f => Cells.modifyUsed f
  | .getProblems => Cells.getProblems
  | .modifyProblems f => Cells.modifyProblems f
  | .localName? f => Host.localName? f
  | .localType? f => Host.localType? f
  | .localBinderInfo? f => Host.localBinderInfo? f
  | .instantiate e => Host.instantiate e
  | .isProp t => Host.isProp t
  | .inferType e => Host.inferType e
  | .defEqR a b => Host.defEqR a b
  | .isProof e => Host.isProof e
  | .typeKey t => Host.typeKey t
  | .print strip e explicit width => Host.print strip e explicit width
  | .matcher e => Host.matcher e
  | .isMatcherApp e => Host.isMatcherApp e
  | .moduleOf? n => Host.moduleOf? n
  | .litEq e v => Host.litEq e v
  | .signatureMismatch p bs e => Host.signatureMismatch p bs e
  | .applyEquation ab args => Host.applyEquation ab args
  | .denote rules atoms r τ => Host.denote rules atoms r τ
  | .wellTyped e insts τ => Host.wellTyped e insts τ
  | .agrees e d => Host.agrees e d
  | .openHoles e => Host.openHoles e
  | .mvarType? h => Host.mvarType? h
  | .record tex explicit verdict e e' den agreed skeleton =>
    Host.record tex explicit verdict e e' den agreed skeleton
  | .event ev => Host.event ev
  | .now => Host.now
  | .heartbeats => Host.heartbeats
  | .flag name => Host.flag name
  | .eprintln s => Host.eprintln s
  | .checking => Host.checking
  | .note kind decided against what => Host.note kind decided against what
  | .mark name => Host.mark name
  | .timing kind since spans fields => Host.timing kind since spans fields
  | .logging => Host.logging
  | .log spans fields => Host.log spans fields
  | .docString? n => Host.docString? n
  | .eqnTypes? n => Host.eqnTypes? n
  | .auxiliary n => Host.auxiliary n
  | .delta? e => Host.delta? e
  | .endsInProp t => Host.endsInProp t
  | .signature p => Host.signature p
  | .typeCode strip ty levelParams => Host.typeCode strip ty levelParams
  | .notationConsts => Host.notationConsts
  | .events => Host.events

end Prog

/-- A computation over the host, as syntax, at a depth: the number of
scopes open around it. At depth 0 a program ends in an answer (`done`); at
depth `n + 1` it ends by leaving the scope (`exit`) with the program to
continue with, at depth `n`. A question (`op`) continues on its answer; a
scope's node holds its body one depth in; `attempt` and `guard` hold what
to continue with when the body fails. The answer's type is a parameter,
the same throughout a tree, so that the tree is in `Type`: a node that
held a computation of another type would hold that type. -/
inductive Prog.Tree (α : Type) : Nat → Type where
  /-- The answer. -/
  | done : α → Tree α 0
  /-- Leave the scope, and continue outside it. -/
  | exit {n : Nat} : Tree α n → Tree α (n + 1)
  /-- Ask a question, and continue on its answer. -/
  | op {n : Nat} : (q : Prog.Op) → (q.ans → Tree α n) → Tree α n
  /-- Fail with a message. -/
  | fail {n : Nat} : String → Tree α n
  /-- `Host.isolated`: the body, in the record's own world. -/
  | isolated {n : Nat} : Tree α (n + 1) → Tree α n
  /-- `Host.framed`: the body, as what keeps the problems. -/
  | framed {n : Nat} : Tree α (n + 1) → Tree α n
  /-- `Host.withLocal`: the body, under a local. -/
  | withLocal {n : Nat} : Name → BinderInfo → Expr → (Expr → Tree α (n + 1)) → Tree α n
  /-- `Host.withRenamed`: the body, with locals renamed. -/
  | withRenamed {n : Nat} : Array (FVarId × Name) → Tree α (n + 1) → Tree α n
  /-- `Host.attempt`: the body; on its failure, the second program. -/
  | attempt {n : Nat} : Tree α (n + 1) → Tree α n → Tree α n
  /-- `Host.guard`: the body under the budget; on its failure, the second
  program, on the error. -/
  | guard {n : Nat} : Tree α (n + 1) → (String → Tree α n) → Tree α n

/-- A program: a tree at depth 0, which ends in an answer. -/
abbrev Prog (α : Type) : Type := Prog.Tree α 0

namespace Prog

open Tree

instance {α : Type} {n : Nat} : Inhabited (Tree α n) := ⟨.fail ""⟩

/-- Continue a program with a continuation on its answer: into the leaves,
through the exits. -/
def andThen {α β : Type} {n : Nat} : Tree α n → (α → Prog β) → Tree β n
  | .done a, k => k a
  | .exit r, k => .exit (andThen r k)
  | .op q c, k => .op q fun b => andThen (c b) k
  | .fail e, _ => .fail e
  | .isolated b, k => .isolated (andThen b k)
  | .framed b, k => .framed (andThen b k)
  | .withLocal x bi t b, k => .withLocal x bi t fun v => andThen (b v) k
  | .withRenamed rs b, k => .withRenamed rs (andThen b k)
  | .attempt b h, k => .attempt (andThen b k) (andThen h k)
  | .guard b h, k => .guard (andThen b k) fun e => andThen (h e) k

instance : Monad Prog where
  pure := .done
  bind := andThen

/-- A program one scope further in: its answers become exits with the
answer, so that it can be a scope's body. -/
def lift {α : Type} {n : Nat} : Tree α n → Tree α (n + 1)
  | .done a => .exit (.done a)
  | .exit r => .exit (lift r)
  | .op q c => .op q fun b => lift (c b)
  | .fail e => .fail e
  | .isolated b => .isolated (lift b)
  | .framed b => .framed (lift b)
  | .withLocal x bi t b => .withLocal x bi t fun v => lift (b v)
  | .withRenamed rs b => .withRenamed rs (lift b)
  | .attempt b h => .attempt (lift b) (lift h)
  | .guard b h => .guard (lift b) fun e => lift (h e)

/-- Ask one question. -/
def ask (q : Op) : Prog q.ans := .op q .done

/-- The cell of atoms at a slot. -/
def atomsCellAt (i : Nat) : Cell Prog (Array Atom) :=
  { get := ask (.getAtoms i), modify := fun f => ask (.modifyAtoms i f) }

/-- The cell of binders opened at a slot. -/
def openedCellAt (i : Nat) : Cell Prog (Array (FVarId × Name × Expr)) :=
  { get := ask (.getOpened i), modify := fun f => ask (.modifyOpened i f) }

/-- The cell of the rules used. -/
def usedCell : Cell Prog (Array String) :=
  { get := ask .getUsed, modify := fun f => ask (.modifyUsed f) }

/-- The cell of the problems found. -/
def problemsCell : Cell Prog (Array String) :=
  { get := ask .getProblems, modify := fun f => ask (.modifyProblems f) }

/-- Syntax as the renderer's host: every method a node, but the debug
trace (`Host.trace`, under `IMPRIMATUR_DENOTE_TRACE`), whose message is a
computation of another type, which a node cannot hold; over syntax it is
not written. -/
instance : Host Prog where
  atomsCell := .op .newAtoms fun i => .done (atomsCellAt i)
  openedCell := .op .newOpened fun i => .done (openedCellAt i)
  isolated x := .isolated (lift x)
  framed x := .framed (lift x)
  withLocal x bi t k := .withLocal x bi t fun v => lift (k v)
  withRenamed rs k := .withRenamed rs (lift k)
  localName? f := ask (.localName? f)
  localType? f := ask (.localType? f)
  localBinderInfo? f := ask (.localBinderInfo? f)
  instantiate e := ask (.instantiate e)
  attempt x := .attempt (lift (some <$> x)) (.done none)
  guard x := .guard (lift (.ok <$> x)) fun e => .done (.error e)
  isProp t := ask (.isProp t)
  inferType e := ask (.inferType e)
  defEqR a b := ask (.defEqR a b)
  isProof e := ask (.isProof e)
  typeKey t := ask (.typeKey t)
  print strip e explicit width := ask (.print strip e explicit width)
  matcher e := ask (.matcher e)
  isMatcherApp e := ask (.isMatcherApp e)
  moduleOf? n := ask (.moduleOf? n)
  litEq e v := ask (.litEq e v)
  signatureMismatch p bs e := ask (.signatureMismatch p bs e)
  applyEquation ab args := ask (.applyEquation ab args)
  denote rules atoms r τ := ask (.denote rules atoms r τ)
  wellTyped e insts τ := ask (.wellTyped e insts τ)
  agrees e d := ask (.agrees e d)
  openHoles e := ask (.openHoles e)
  mvarType? h := ask (.mvarType? h)
  record tex explicit verdict e e' den agreed skeleton :=
    ask (.record tex explicit verdict e e' den agreed skeleton)
  event ev := ask (.event ev)
  now := ask .now
  heartbeats := ask .heartbeats
  flag name := ask (.flag name)
  eprintln s := ask (.eprintln s)
  trace _ := .done ()
  checking := ask .checking
  note kind decided against what := ask (.note kind decided against what)
  mark name := ask (.mark name)
  timing kind since spans fields := ask (.timing kind since spans fields)
  logging := ask .logging
  log spans fields := ask (.log spans fields)
  docString? n := ask (.docString? n)
  eqnTypes? n := ask (.eqnTypes? n)
  auxiliary n := ask (.auxiliary n)
  delta? e := ask (.delta? e)
  endsInProp t := ask (.endsInProp t)
  signature p := ask (.signature p)
  typeCode strip ty levelParams := ask (.typeCode strip ty levelParams)
  notationConsts := ask .notationConsts
  events := ask .events
  fail msg := .fail msg

/-- The renderer's context over syntax, from a host's: the data as it is,
the cells the program's own. -/
def ctxOf {m : Type → Type} (c : Ctx m) : Ctx Prog :=
  { rules := c.rules, metavars := c.metavars, variant := c.variant, strip := c.strip, used := usedCell,
    overrides := c.overrides, ranges := c.ranges, rawVars := c.rawVars, callVars := c.callVars,
    subscriptVars := c.subscriptVars, casesMatch := c.casesMatch, listLiterals := c.listLiterals,
    grammarLists := c.grammarLists, inPattern := c.inPattern, links := c.links,
    variableTypes := c.variableTypes, packLinks := c.packLinks, document := c.document, key := c.key,
    view := c.view, root := c.root, imports := c.imports,
    problems := c.problems.map fun _ => problemsCell, checkSignatures := c.checkSignatures,
    atoms := none, scope := c.scope, env := c.env, coe := c.coe, categories := c.categories,
    categoriesStyle := c.categoriesStyle, synonyms := c.synonyms, synonymTemplates := c.synonymTemplates,
    conventions := c.conventions, rulesStyles := c.rulesStyles, ruleLabels := c.ruleLabels,
    categoryArgs := c.categoryArgs, record := c.record, grammar := c.grammar, chain := c.chain,
    explicit := c.explicit }

/-! ## Running a program in a host -/

/-- What running a program at a depth leaves in a host: at depth 0 its
answer; at depth `n + 1` the computation to run once the enclosing scope
is left, which answers what the next scope out leaves. -/
abbrev Rest (m : Type → Type) : Nat → Type → Type
  | 0, α => α
  | n + 1, α => m (Rest m n α)

@[simp] theorem Rest_zero {m : Type → Type} {α : Type} : Rest m 0 α = α := rfl

@[simp] theorem Rest_succ {m : Type → Type} {α : Type} {n : Nat} : Rest m (n + 1) α = m (Rest m n α) := rfl

/-- Run a program in a host: a question is the host's method, a scope's
body runs under the host's scoped method, which answers the computation
to continue with, run after it. -/
def run {m : Type → Type} [Monad m] [Host m] [Cells m] {α : Type} :
    {n : Nat} → Tree α n → m (Rest m n α)
  | _, .done a => pure a
  | _, .exit r => pure (run r)
  | _, .op q c => q.run >>= fun b => run (c b)
  | _, .fail e => Host.fail e
  | _, .isolated b => Host.isolated (run b) >>= fun c => c
  | _, .framed b => Host.framed (run b) >>= fun c => c
  | _, .withLocal x bi t b => Host.withLocal x bi t (fun v => run (b v)) >>= fun c => c
  | _, .withRenamed rs b => Host.withRenamed rs (run b) >>= fun c => c
  | _, .attempt b h => Host.attempt (run b) >>= fun
    | some c => c
    | none => run h
  | _, .guard b h => Host.guard (run b) >>= fun
    | .ok c => c
    | .error e => run (h e)

section

variable {m : Type → Type} [Monad m] [Host m] [Cells m]

@[simp] theorem run_done {α : Type} (a : α) : run (m := m) (.done a) = pure a := rfl

@[simp] theorem run_exit {α : Type} {n : Nat} (r : Tree α n) : run (m := m) (.exit r) = pure (run r) := rfl

@[simp] theorem run_op {α : Type} {n : Nat} (q : Op) (c : q.ans → Tree α n) :
    run (m := m) (.op q c) = q.run >>= fun b => run (c b) := rfl

@[simp] theorem run_fail {α : Type} {n : Nat} (e : String) : run (m := m) (.fail e : Tree α n) = Host.fail e := rfl

@[simp] theorem run_isolated' {α : Type} {n : Nat} (b : Tree α (n + 1)) :
    run (m := m) (.isolated b) = Host.isolated (run b) >>= fun c => c := rfl

@[simp] theorem run_framed' {α : Type} {n : Nat} (b : Tree α (n + 1)) :
    run (m := m) (.framed b) = Host.framed (run b) >>= fun c => c := rfl

@[simp] theorem run_withLocal' {α : Type} {n : Nat} (x : Name) (bi : BinderInfo) (t : Expr)
    (b : Expr → Tree α (n + 1)) :
    run (m := m) (.withLocal x bi t b) = Host.withLocal x bi t (fun v => run (b v)) >>= fun c => c := rfl

@[simp] theorem run_withRenamed' {α : Type} {n : Nat} (rs : Array (FVarId × Name)) (b : Tree α (n + 1)) :
    run (m := m) (.withRenamed rs b) = Host.withRenamed rs (run b) >>= fun c => c := rfl

@[simp] theorem run_attempt' {α : Type} {n : Nat} (b : Tree α (n + 1)) (h : Tree α n) :
    run (m := m) (.attempt b h) = Host.attempt (run b) >>= fun
      | some c => c
      | none => run h := rfl

@[simp] theorem run_guard' {α : Type} {n : Nat} (b : Tree α (n + 1)) (h : String → Tree α n) :
    run (m := m) (.guard b h) = Host.guard (run b) >>= fun
      | .ok c => c
      | .error e => run (h e) := by
  simp only [run]

@[simp] theorem run_ask [LawfulMonad m] (q : Op) : run (m := m) (ask q) = q.run := by
  simp [ask, run]

/-- Running `pure`. -/
@[simp] theorem run_pure {α : Type} (a : α) : run (m := m) (pure a : Prog α) = pure a := rfl

/-- Running the host's failure. -/
theorem run_host_fail {α : Type} (e : String) : run (m := m) (Host.fail e : Prog α) = Host.fail e := rfl

/-- The debug trace is not written over syntax. -/
theorem run_trace (s : Prog String) : run (m := m) (Host.trace s) = pure () := rfl

end

end Prog

end Imprimatur
