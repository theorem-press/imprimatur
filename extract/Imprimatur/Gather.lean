/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean.Declaration
import Lean.Util.InstantiateLevelParams

/-!
# Gathering a statement

What a view shows of a statement, read off the term
(docs/verified-extraction.md, phase C): the binders of a theorem's type
sorted into variables, hypotheses and instance binders, and its
conclusion; the conclusion's shape, as the prose view says it (a
conjunction numbered, an `↔` as *if and only if*, an `∃` as *there is*);
a constructor's premises; a structure's fields and their types.
Everything here is a function of `Expr`s and of a pure view of the
environment (`Env`), so that the model of the extractor can take it as it
is. It is the extractor's: the splicer imports nothing of Lean beyond JSON
(`lint/splice-imports`), so a model that takes `Expr`s must live beside
the extractor, not in `bundle/`.

The one question the term does not answer on its own is whether a
binder's type is a proposition. `isProp?` decides it from the syntax where
it can: a `Sort`, a `∀` (a proposition when its body is), or a term headed
by a constant or a bound variable whose type, with as many binders
stripped as the head takes arguments, is a `Sort`, a `∀`, or a type that
cannot unfold to a `Sort`. Where it cannot, a head that is a definition
and may unfold, it answers `none`, and the gatherer asks its oracle: the
extractor asks Lean's `isProp`, which is the typing judgement `E ⊢ t :
Prop` the end-to-end theorem takes as a parameter. The gatherers are
written over any monad, so the oracle may be Lean's, and the model's is
pure.
-/

namespace Imprimatur.Gather

open Lean

/-- The environment as the gatherer sees it: a pure view, taken once. -/
structure Env where
  /-- A constant's declaration. -/
  find? : Name → Option ConstantInfo
  /-- A structure's fields, in order; none for any other name. -/
  fields : Name → Array Name := fun _ => #[]
  /-- Whether a name is a structure's. -/
  isStructure : Name → Bool := fun _ => false
  /-- A free variable's type, when the terms are read in a local context
  (the extractor's, under the binders it has opened); none in the model. -/
  fvarType? : FVarId → Option Expr := fun _ => none
  /-- Whether a constant is `@[reducible]`, for `Typing.whnfR`. -/
  reducible : Name → Bool := fun _ => false
  /-- A metavariable's type, when the terms have holes whose types are
  known (a skeleton's, `Imprimatur.Skeleton`); none otherwise. -/
  mvarType? : MVarId → Option Expr := fun _ => none

/-- What a binder of a statement is to the sentence. -/
inductive Role where
  /-- A variable, *let x ∈ T*. -/
  | var
  /-- A hypothesis, its type a proposition. -/
  | hyp
  /-- An instance binder: the notation decides whether it is said. -/
  | inst
  deriving DecidableEq, Repr, Inhabited

/-- A binder of a statement's telescope, its type over the binders before
it (de Bruijn). -/
structure Binder where
  /-- The name. -/
  name : Name
  /-- The type. -/
  type : Expr
  /-- The binder info. -/
  bi : BinderInfo
  /-- Its role. -/
  role : Role
  deriving Inhabited

/-- The parts of a statement: its binders, and its conclusion over them. -/
structure Parts where
  /-- The binders, outermost first. -/
  binders : Array Binder
  /-- The conclusion, over the binders. -/
  concl : Expr
  deriving Inhabited

/-- A `let` or `have` at the value, a `letFun` likewise, metadata dropped:
what the views read through. -/
def unLet? (e : Expr) : Option Expr :=
  match e with
  | .letE _ _ v b _ => some (b.instantiate1 v)
  | .mdata _ e => some e
  | .app (.app (.app (.app (.const ``letFun _) _) _) v) f =>
    some (match f with | .lam _ _ b _ => b.instantiate1 v | _ => .app f v)
  | _ => none

/-- `Sort l` is `Prop`: the level normalises to zero. -/
def isPropSort (l : Level) : Bool := l.normalize.isZero

/-- A type with `n` leading `∀` binders stripped; none if it has fewer
without unfolding. The binders' variables are left loose, for the caller
to instantiate with the arguments. -/
def stripForalls (t : Expr) : Nat → Option Expr
  | 0 => some t
  | n + 1 =>
    match t with
    | .forallE _ _ b _ => stripForalls b n
    | .mdata _ e => stripForalls e (n + 1)
    | _ => none

/-- The fuel the readings and the renderer run with: each step of a reading
that is not structural on the term (a `let` read through, a binder opened)
spends one, and a term's reading takes a step per subterm at most. Every
function on the formula path is total over its fuel
(docs/verified-extraction.md, phase F), and this is more than any term a
development states will spend. -/
def maxFuel : Nat := 1000000

/-- Whether a term whose type is `ty` is a proposition: `ty` is a `Sort`,
and the sort is `Prop`; a `∀`, a literal, a variable (a type a binder
gives, which no unfolding makes a `Sort`), or a term headed by an inductive
type, a constructor, an axiom or an opaque constant is no `Sort`, so the
term is no proposition; a term headed by a definition, a recursor, a
projection or a redex may unfold to a `Sort`, and is undecided. -/
def propOfType (env : Env) : Expr → Option Bool
  | .sort l => some (isPropSort l)
  | .forallE .. => some false
  | .mdata _ e => propOfType env e
  | .lit _ => some false
  | .bvar _ | .fvar _ => some false
  | .mvar _ | .letE .. | .lam .. => none
  | e@(.app ..) | e@(.const ..) | e@(.proj ..) =>
    match e.getAppFn with
    | .const c _ =>
      match env.find? c with
      | some (.inductInfo _) | some (.ctorInfo _) | some (.axiomInfo _) | some (.opaqueInfo _) => some false
      | _ => none
    | .bvar _ | .fvar _ | .sort _ | .lit _ => some false
    | _ => none

/-- Whether the type `t` is a proposition, decided from its syntax, in a
context of binder types (outermost first) that its loose variables refer
to; `none` where only unfolding would tell (see the module docs). -/
def isProp? (env : Env) (ctx : Array Expr) (t : Expr) (fuel : Nat := maxFuel) : Option Bool :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
  match t with
  | .mdata _ e => isProp? env ctx e fuel
  | .sort _ => some false
  | .forallE _ d b _ => isProp? env (ctx.push d) b fuel
  | .letE _ _ v b _ => isProp? env ctx (b.instantiate1 v) fuel
  | .lam .. | .lit _ => some false
  | .mvar m => (env.mvarType? m).bind (propOfType env)
  | _ =>
    -- The head's type with as many binders stripped as there are arguments,
    -- at the arguments: the type of `t`, unless the head's type needs
    -- unfolding to show its binders.
    let args := t.getAppArgs
    let typeOf (headTy : Expr) : Option Bool :=
      (stripForalls headTy args.size).bind fun body => propOfType env (body.instantiateRev args)
    match t.getAppFn with
    | .const c us =>
      match env.find? c with
      | some ci => typeOf (ci.type.instantiateLevelParams ci.levelParams us)
      | none => none
    | .bvar i => (ctx[ctx.size - 1 - i]?).bind typeOf
    | .fvar f => (env.fvarType? f).bind typeOf
    | .mvar m => (env.mvarType? m).bind typeOf
    | _ => none

/-- The sort a type ends in, when its binders end in a `Sort` without
unfolding: an inductive type's type, to tell a predicate (`Prop`) from a
type. -/
def conclusionSort? : Expr → Option Level
  | .sort l => some l
  | .forallE _ _ b _ => conclusionSort? b
  | .mdata _ e => conclusionSort? e
  | _ => none

/-- The binders of a statement's type, each with its role, and the
conclusion, lets read through. `prop ctx t` says whether the type `t`,
over the binder types `ctx`, is a proposition: `isProp?` with an oracle for
what it leaves undecided. -/
def statement {m : Type → Type} [Monad m] (prop : Array Expr → Expr → m Bool) (type : Expr)
    (acc : Array Binder := #[]) (fuel : Nat := maxFuel) : m Parts :=
  match fuel with
  | 0 => pure { binders := acc, concl := type }
  | fuel + 1 => do
  match type with
  | .forallE n t b bi =>
    let role ← if bi.isInstImplicit then pure .inst
      else if ← prop (acc.map (·.type)) t then pure .hyp else pure .var
    statement prop b (acc.push { name := n, type := t, bi, role }) fuel
  | e =>
    match unLet? e with
    | some e' => statement prop e' acc fuel
    | none => return { binders := acc, concl := e }

/-- The conjuncts of `a ∧ (b ∧ c)`. -/
def conjuncts : Expr → Array Expr
  | .app (.app (.const ``And _) a) b => #[a] ++ conjuncts b
  | e => #[e]

/-- One step of a conclusion's shape, as the prose view says it. -/
inductive ConclStep where
  /-- A formula. -/
  | formula (e : Expr)
  /-- Conjuncts, numbered. -/
  | conjuncts (es : Array Expr)
  /-- *lhs if and only if rhs*. -/
  | iff (lhs rhs : Expr)
  /-- *there is x such that body*, the body over the binder. -/
  | exists_ (name : Name) (type : Expr) (bi : BinderInfo) (body : Expr)
  deriving Inhabited

/-- The shape of a conclusion, one step: lets read through; `∃ h : p, q`
over a proof the body does not mention is `p ∧ q`; `∃ x, p` is *there is*;
a conjunction is its conjuncts; `↔` is *if and only if*; anything else a
formula. `prop ctx t` as for `statement`, `ctx` the binder types in
scope. -/
def conclStep {m : Type → Type} [Monad m] (prop : Array Expr → Expr → m Bool) (ctx : Array Expr)
    (e : Expr) (fuel : Nat := maxFuel) : m ConclStep :=
  match fuel with
  | 0 => pure (.formula e)
  | fuel + 1 => do
  if let some e' := unLet? e then return ← conclStep prop ctx e' fuel
  if e.isAppOfArity ``Exists 2 then
    if let .lam n t b bi := e.appArg! then
      if (← prop ctx t) && !b.hasLooseBVar 0 then
        return ← conclStep prop ctx (mkApp2 (mkConst ``And) t (b.lowerLooseBVars 1 1)) fuel
      return .exists_ n t bi b
  let cs := conjuncts e
  if cs.size > 1 then return .conjuncts cs
  if e.isAppOfArity ``Iff 2 then return .iff e.appFn!.appArg! e.appArg!
  return .formula e

/-- A constructor's premises, by position among its binders: the explicit
binders whose types are propositions. The notation may hide one (a premise
convention), which is not the term's to decide. -/
def premises (p : Parts) : Array Nat :=
  (p.binders.toList.zipIdx.filter fun (b, _) => b.bi.isExplicit && b.role == .hyp).map (·.2) |>.toArray

/-- The type of a constant applied to arguments, without unfolding: its
type with as many binders stripped, at the arguments. None if the type has
fewer binders at its top. -/
def appType (env : Env) (c : Name) (us : List Level) (args : Array Expr) : Option Expr := do
  let ci ← env.find? c
  let body ← stripForalls (ci.type.instantiateLevelParams ci.levelParams us) args.size
  return body.instantiateRev args

/-- A structure's fields with their projections' types at the parameters
and the instance, each over the parameters and `self`; none for a name that
is no structure or whose projection is not declared. -/
def fieldTypes (env : Env) (structName : Name) (us : List Level) (params : Array Expr) (self : Expr) :
    Option (Array (Name × Expr)) :=
  (env.fields structName).mapM fun f => do
    let ty ← appType env (structName ++ f) us (params.push self)
    return (f, ty)

end Imprimatur.Gather
