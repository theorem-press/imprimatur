/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean
import ImprimaturBundle.Bundle

/-!
# Recording terms for the audit

The bundle records what Lean judged, as terms of a table the bundle
carries (`Imprimatur.Node`, docs/verified-extraction.md, phase B): each
entry's statement, and for each formula read back, the term it was
rendered from, that term as the notation reads it, and the one well-typed
reading's denotation, with the verdicts. `imprimatur audit`
(`Imprimatur.Audit`) decodes them and asks Lean again.

The table is one per export (`tableRef`): a node is added once, so a
subterm several terms share is written once, and a closed subterm
interned for one formula is found again for the next. A term with free
variables or holes is interned in a formula's `Local` state: its free
variables are the local context's declarations, by position, and a
metavariable it leaves open is a named hole, recorded with its type.

Interning is written over a host (`Record.Host`): what it asks of Lean is
the instantiation of metavariables, a hole's type, the local context and
the table; Lean's instance is `MetaM`'s, and a pure host of the renderer
(docs/verified-extraction.md, phase F) records with its own state, so that
a replay writes the same records.
-/

namespace Imprimatur.Record

open Lean Meta

/-- An expression as a key of a memo: equal when the same term, binder
names and annotations included (`Expr.equal`), not up to α. -/
structure Key where
  /-- The expression. -/
  e : Expr

instance : BEq Key := ⟨fun a b => a.e.equal b.e⟩
instance : Hashable Key := ⟨fun k => k.e.hash⟩

/-- The table being built: its nodes, each's index, and the index of
each closed term interned so far. Persistent structures, which a shared
update copies a path of, not the whole: Lean's host keeps the table in a
global reference (`tableRef`), whose contents Lean's runtime marks
thread-shared and so never updates in place; with an array and hash maps,
each node added copied the table, a fifth of a Mathlib export's time. -/
structure Table where
  /-- The nodes, in the order added. -/
  nodes : PersistentArray Node := {}
  /-- Each node's index. -/
  index : PersistentHashMap Node Nat := {}
  /-- Closed terms interned, which no formula's scope affects. -/
  closed : PersistentHashMap Key Nat := {}
  deriving Inhabited

/-- Add a node to a table, or find it. -/
def Table.add (t : Table) (n : Node) : Table × Nat :=
  match t.index.find? n with
  | some i => (t, i)
  | none =>
    let i := t.nodes.size
    ({ t with nodes := t.nodes.push n, index := t.index.insert n i }, i)

/-- A variable of the local context, as interning reads it: its id, name,
type, binder info, and value for a `let`. -/
structure LocalVar where
  /-- The variable. -/
  fvarId : FVarId
  /-- Its name. -/
  name : Name
  /-- Its type. -/
  type : Expr
  /-- Its binder info. -/
  bi : BinderInfo
  /-- Its value, for a `let`. -/
  value : Option Expr := none

/-- What interning asks of its host: metavariables instantiated, a hole's
type, the local context (its declarations in order, implementation
details left out), and the table of this export. -/
class Host (m : Type → Type) [Monad m] where
  /-- A term with its metavariables instantiated. -/
  instantiate : Expr → m Expr
  /-- A hole's type. -/
  mvarType : MVarId → m Expr
  /-- The local context, outermost first. -/
  locals : m (Array LocalVar)
  /-- The table. -/
  getTable : m Table
  /-- Replace the table. -/
  setTable : Table → m Unit
  /-- Change the table, with something to return. The host takes the table
  out of its state while `f` runs, so that `f` holds the only reference and
  adds a node in place: by `getTable` and `setTable`, each node added copied
  the table, its nodes and its index, which made interning a long export
  quadratic. -/
  modifyTable {α : Type} (f : Table → α × Table) : m α

/-- A state over a host is a host: interning in a formula's scope asks the
host beneath. -/
instance {m : Type → Type} [Monad m] [Host m] {σ : Type} : Host (StateT σ m) where
  instantiate e := monadLift (Host.instantiate (m := m) e)
  mvarType v := monadLift (Host.mvarType (m := m) v)
  locals := monadLift (Host.locals (m := m))
  getTable := monadLift (Host.getTable (m := m))
  setTable t := monadLift (Host.setTable (m := m) t)
  modifyTable f := monadLift (Host.modifyTable (m := m) f)

variable {m : Type → Type} [Monad m] [Host m]

/-- The table of this export, in Lean's host. -/
initialize tableRef : IO.Ref Table ← IO.mkRef {}

/-- The formulas recorded while a view was rendered, until `takeFormulas`. -/
initialize pendingRef : IO.Ref (Array Formula) ← IO.mkRef #[]

/-- The views' formulas recorded while an entry was rendered, until `takeViews`. -/
initialize viewsRef : IO.Ref (Array (String × Array Formula)) ← IO.mkRef #[]

/-- Forget the table and what was recorded: an export is starting. -/
def reset : IO Unit := do
  tableRef.set {}
  pendingRef.set #[]
  viewsRef.set #[]

/-- The table's nodes, for the bundle. -/
def table : IO (Array Node) := return (← tableRef.get).nodes.toArray

/-- The formulas recorded since the last take. -/
def takeFormulas : IO (Array Formula) := pendingRef.modifyGet fun fs => (fs, #[])

/-- The views recorded since the last take. -/
def takeViews : IO (Array (String × Array Formula)) := viewsRef.modifyGet fun vs => (vs, #[])

/-- A view's formulas, recorded for the entry being rendered. -/
def recordView (view : String) (fs : Array Formula) : IO Unit :=
  viewsRef.modify (·.push (view, fs))

/-- Lean as interning's host: its metavariable context, its local context,
and the export's table. -/
instance : Host MetaM where
  instantiate := instantiateMVars
  mvarType h := h.getType
  locals := do
    let mut out := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      out := out.push { fvarId := d.fvarId, name := d.userName, type := d.type, bi := d.binderInfo, value := d.value? }
    return out
  getTable := tableRef.get
  setTable t := tableRef.set t
  modifyTable f := tableRef.modifyGet f

/-- Add a node, or find it. -/
def add (n : Node) : m Nat :=
  Host.modifyTable fun t => let (t, i) := t.add n; (i, t)

/-- The mark of a binder's name that had macro scopes. -/
def hygienicMark : String := "✝"

/-- A binder's name as the file writes it: without its macro scopes, which
the elaborator numbers as it goes, so that the file is the same on every
run, but marked as having had them. A binder's name is not part of a
term's meaning; whether Lean made the name is part of what the renderer
reads (a binder Lean named that its body does not use is shown as `_`), so
a replay over the file's terms must read it too
(docs/verified-extraction.md, phase I). -/
def binderName (n : Name) : String :=
  if n.hasMacroScopes then hygienicMark ++ nameToString n.eraseMacroScopes else nameToString n

/-- The binder's name the file wrote: a marked name has macro scopes again
(one scope, the same in every run), and erases to the name written. -/
def binderOfString (s : String) : Name :=
  if s.startsWith hygienicMark then addMacroScope `_imprimatur (nameOfString (s.drop hygienicMark.length).toString) 0
  else nameOfString s

/-- A binder's info as the file writes it. -/
def binderInfo : BinderInfo → String
  | .default => "d" | .implicit => "i" | .strictImplicit => "s" | .instImplicit => "c"

/-- The binder info the file wrote. -/
def binderInfoOf : String → BinderInfo
  | "i" => .implicit | "s" => .strictImplicit | "c" => .instImplicit | _ => .default

/-- A formula's interning: its scope's variables by position, the holes
found so far, and the open subterms interned, which hold only in this
scope. -/
structure Local where
  /-- The scope's variables. -/
  fvars : Array FVarId := #[]
  /-- The holes found, each with its type, in the order found: a hole's type
  is interned before the hole, so it mentions only holes before it. -/
  holes : Array (String × Nat) := #[]
  /-- The universe holes found. -/
  levelHoles : Array String := #[]
  /-- The holes' names, `?0`, `?1`, … in the order found: a metavariable's
  own name is a counter of the process, the same in no two runs. -/
  holeNames : Std.HashMap MVarId String := {}
  /-- The universe holes' names, `?u0`, `?u1`, … likewise. -/
  levelHoleNames : Std.HashMap LMVarId String := {}
  /-- Open subterms interned in this scope. -/
  memo : Std.HashMap Key Nat := {}
  /-- Whether a metavariable is a hole with a type to record (a
  denotation's), or one that stands for anything (a skeleton's), named by
  its own name and listed nowhere. -/
  typedHoles : Bool := true
  /-- Whether a variable outside the scope may be interned, as a hole named
  `'k` by the order found (a judgement's question may mention the atoms of
  a formula rendered under a binder since closed); else it is an error. -/
  allowDead : Bool := false
  /-- The variables outside the scope found so far. -/
  deadVars : Array FVarId := #[]
  /-- Whether a term's metavariables are instantiated before it is interned:
  a formula's record is of the terms as Lean has them, assigned holes
  filled; a judgement's question (`Imprimatur.Judgements`) is of the terms
  as the renderer passed them, since a host that cannot assign a hole must
  spell the same question. -/
  instantiate : Bool := true

/-- Interning in a formula's scope, over the host. -/
abbrev InternM (m : Type → Type) := StateT Local m

/-- A universe level's node. -/
def level : Level → InternM m Nat
  | .zero => add .lzero
  | .succ l => do add (.lsucc (← level l))
  | .max a b => do add (.lmax (← level a) (← level b))
  | .imax a b => do add (.limax (← level a) (← level b))
  | .param n => add (.lparam (nameToString n))
  | .mvar v => do
    let n ← match (← get).levelHoleNames[v]? with
      | some n => pure n
      | none =>
        let n := s!"?u{(← get).levelHoles.size}"
        modify fun l => { l with levelHoles := l.levelHoles.push n, levelHoleNames := l.levelHoleNames.insert v n }
        pure n
    add (.lhole n)

/-- Fail with a message: an exception in Lean's host, an error in a pure
one. The interning of a variable outside the scope is the one failure. -/
class Fails (m : Type → Type) where
  /-- Fail. -/
  fail {α : Type} : String → m α

instance : Fails MetaM := ⟨fun msg => throwError msg⟩

instance {m : Type → Type} [Monad m] [Fails m] {σ : Type} : Fails (StateT σ m) :=
  ⟨fun msg => monadLift (Fails.fail (m := m) msg)⟩

variable [Fails m]

/-- Metavariables instantiated, when the record asks. -/
def instantiated (e : Expr) : InternM m Expr := do
  if (← get).instantiate then Host.instantiate e else pure e

/-- A term's node, by the term's structure, with gas for the types of its
holes: a hole's type is a term of its own, interned with one unit of gas
less, so that the recursion is well founded (a hole's type mentions the
holes before it, never itself). Metavariables are instantiated at the top
(`term`), so that no node below has one assigned; one left open is a hole,
recorded with its type. A free variable outside the scope is an error, and
the formula is not recorded. -/
def termCore : Nat → Expr → InternM m Nat
  | 0, _ => Fails.fail "a hole's type nests the types of holes too deeply"
  | gas + 1, e => do
    let closed := !e.hasFVar && !e.hasMVar
    if closed then
      if let some i := (← Host.getTable).closed.find? (Key.mk e) then return i
    else
      if let some i := (← get).memo[Key.mk e]? then return i
    let i ← match e with
      | .bvar i => add (.bvar i)
      | .fvar f =>
        match (← get).fvars.findIdx? (· == f) with
        | some i => add (.fvar i)
        | none =>
          unless (← get).allowDead do Fails.fail s!"the variable {mkFVar f} is not in the formula's scope"
          let k ← match (← get).deadVars.findIdx? (· == f) with
            | some k => pure k
            | none =>
              let k := (← get).deadVars.size
              modify fun l => { l with deadVars := l.deadVars.push f }
              pure k
          add (.hole s!"'{k}")
      | .mvar v =>
        if !(← get).typedHoles then return ← add (.hole (nameToString v.name))
        let n ← match (← get).holeNames[v]? with
          | some n => pure n
          | none =>
            -- The type first, so that a hole's type mentions only holes
            -- before it; the name is taken once the type's holes have theirs.
            let t ← termCore gas (← instantiated (← Host.mvarType v))
            let n := s!"?{(← get).holes.size}"
            modify fun l => { l with holes := l.holes.push (n, t), holeNames := l.holeNames.insert v n }
            pure n
        add (.hole n)
      | .sort l => do add (.sort (← level l))
      | .const n ls => do add (.const (nameToString n) (← ls.toArray.mapM level))
      | .app f a => do add (.app (← termCore (gas + 1) f) (← termCore (gas + 1) a))
      | .lam x t b bi => do
        add (.lam (binderName x) (binderInfo bi) (← termCore (gas + 1) t) (← termCore (gas + 1) b))
      | .forallE x t b bi => do
        add (.pi (binderName x) (binderInfo bi) (← termCore (gas + 1) t) (← termCore (gas + 1) b))
      | .letE x t v b nonDep => do
        add (.letE (binderName x) (← termCore (gas + 1) t) (← termCore (gas + 1) v) (← termCore (gas + 1) b) nonDep)
      | .lit (.natVal n) => add (.natLit n)
      | .lit (.strVal s) => add (.strLit s)
      | .mdata _ e => termCore (gas + 1) e
      | .proj s i e => do add (.proj (nameToString s) i (← termCore (gas + 1) e))
    if closed then
      Host.modifyTable fun t => ((), { t with closed := t.closed.insert ⟨e⟩ i })
    else modify fun l => { l with memo := l.memo.insert ⟨e⟩ i }
    return i
termination_by gas e => (gas, sizeOf e)

/-- A term's node: the term with its metavariables instantiated, interned by
its structure (`termCore`), with gas for the types of sixty-four holes
nested. -/
def term (e : Expr) : InternM m Nat := do
  termCore 64 (← instantiated e)

/-- The local context as the formula's scope: each declaration that is not
an implementation detail, outermost first, its type and value over the
variables before it. -/
def scope : InternM m (Array Binder) := do
  let mut out := #[]
  for d in ← Host.locals do
    let type ← term d.type
    let value ← match d.value with
      | some v => some <$> term v
      | none => pure none
    out := out.push { name := binderName d.name, type, bi := binderInfo d.bi, value }
    modify fun l => { l with fvars := l.fvars.push d.fvarId }
  return out

/-- A closed statement: its term, over its universe parameters. -/
def statement (levelParams : List Name) (type : Expr) : m (Nat × Array String) := do
  let (i, _) ← (term type).run {}
  return (i, levelParams.toArray.map nameToString)

/-- A formula's record, in the local context it was read in: its terms
interned, with the scope and the holes they leave open. -/
def formula (tex : String) (explicit : Nat) (verdict : String) (part normalised : Expr)
    (denotation : Option Expr) (agrees : Bool) (skeleton : Option Expr := none) : m Formula := do
  let act : InternM m Formula := do
    let scope ← scope
    let part ← term part
    let normalised ← term normalised
    let denotation ← match denotation with
      | some d => some <$> term d
      | none => pure none
    let skeleton ← match skeleton with
      | some s =>
        modify fun l => { l with typedHoles := false }
        let i ← term s
        modify fun l => { l with typedHoles := true }
        pure (some i)
      | none => pure none
    let l ← get
    return { tex, explicit, verdict, scope, levelHoles := l.levelHoles, holes := l.holes,
             part, normalised, denotation, skeleton, agrees }
  act.run' {}

/-- Record a formula read back, in Lean's host: a formula whose terms cannot
be interned (a variable outside the scope) is not recorded, and the reason
is returned. -/
def record (tex : String) (explicit : Nat) (verdict : String) (part normalised : Expr)
    (denotation : Option Expr) (agrees : Bool) (skeleton : Option Expr := none) : MetaM (Except String Unit) := do
  try
    let f ← formula tex explicit verdict part normalised denotation agrees skeleton
    pendingRef.modify (·.push f)
    return .ok ()
  catch e => return .error s!"the terms of ${tex}$ could not be recorded: {← e.toMessageData.toString}"

end Imprimatur.Record
