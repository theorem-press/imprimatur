/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Imprimatur.Gather

/-!
# Reading a term's type off its structure

The renderer asks a few things of a term's type: the sort of a subterm, for
the grammar's holes (`sortKey`); whether a chain's operands share a type;
the target of a cast it shows; the type a projection returns. Lean's
`inferType` answers them with the elaborator; this module answers them by
reading the types the term carries (docs/verified-extraction.md, phase D):
a constant's declared type at its arguments, a bound variable's binder
type, a `Sort`, and so on, with reducible definitions unfolded by the
environment's view, under fuel. Nothing here is type inference: a term
that does not carry its type (a metavariable, a head whose type needs more
unfolding than the fuel allows) gets `none`, and the caller asks Lean. The
extractor compares the two in its check mode (`Imprimatur.ReadCheck`).
-/

namespace Imprimatur.Typing

open Lean Imprimatur.Gather

/-- Head reduction, under fuel: `let`s and metadata read through, a λ
applied reduced, a constant `delta` admits unfolded at its arguments, a
projection of a constructor's application reduced to the field. `none`
when the fuel runs out: the caller asks Lean. -/
def whnf (env : Env) (delta : Name → Bool) (e : Expr) (fuel : Nat := 64) : Option Expr :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match e with
    | .mdata _ e => whnf env delta e fuel
    | .letE _ _ v b _ => whnf env delta (b.instantiate1 v) fuel
    | _ =>
      let f := e.getAppFn
      let args := e.getAppArgs
      match f with
      | .lam .. => if args.isEmpty then some e else whnf env delta e.headBeta fuel
      | .const c us =>
        if delta c then
          match env.find? c with
          | some (.defnInfo d) =>
            whnf env delta ((d.value.instantiateLevelParams d.levelParams us).beta args) fuel
          | _ => some e
        else some e
      | .proj s i x =>
        match whnf env delta x fuel with
        | some x' =>
          match x'.getAppFn with
          | .const ctor _ =>
            match env.find? ctor with
            | some (.ctorInfo ci) =>
              if ci.induct == s then
                match x'.getAppArgs[ci.numParams + i]? with
                | some field => whnf env delta (mkAppN field args) fuel
                | none => some e
              else some e
            | _ => some e
          | _ => some e
        | none => none
      | _ => some e

/-- Reducible definitions unfolded: Lean's `whnfR`. -/
def whnfR (env : Env) (e : Expr) : Option Expr := whnf env env.reducible e

/-- Every definition unfolded: Lean's `whnf` at default transparency, less
the recursors and matchers it also reduces, which stay as they are. -/
def whnfD (env : Env) (e : Expr) : Option Expr := whnf env (fun _ => true) e

/-- The type of a term, read off its structure, in a context of binder types
(outermost first): a constant's declared type at its universe levels; an
application's head's type with a binder stripped at each argument,
reducible definitions unfolded where a binder is not showing; a bound
variable's binder type; a free variable's, from the view's local context; a
`Sort`'s; a λ's as the `∀` of its body's type; a `∀`'s as the sort its
domain's and body's sorts give; a literal's; a projection's as its field's
type at the structure's arguments. `none` for a metavariable, or where the
reading would need more than the fuel allows. -/
def typeOf (env : Env) (ctx : Array Expr) (e : Expr) (fuel : Nat := Gather.maxFuel) : Option Expr :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
  match e with
  | .bvar i => (ctx[ctx.size - 1 - i]?).map (·.liftLooseBVars 0 (i + 1))
  | .fvar f => env.fvarType? f
  | .mvar m => env.mvarType? m
  | .sort l => some (.sort (.succ l))
  | .const c us => (env.find? c).map fun ci => ci.type.instantiateLevelParams ci.levelParams us
  | .app .. => do
    let mut ty ← typeOf env ctx e.getAppFn fuel
    for a in e.getAppArgs do
      let ty' ← whnfR env ty
      match ty' with
      | .forallE _ _ b _ => ty := b.instantiate1 a
      | _ => none
    return ty
  | .lam x t b bi => do
    let bt ← typeOf env (ctx.push t) b fuel
    return .forallE x t bt bi
  | .forallE _ t b _ => do
    let st ← typeOf env ctx t fuel >>= whnfR env
    let sb ← typeOf env (ctx.push t) b fuel >>= whnfR env
    match st, sb with
    | .sort u, .sort v => some (.sort (mkLevelIMax' u v))
    | _, _ => none
  | .letE _ _ v b _ => typeOf env ctx (b.instantiate1 v) fuel
  | .lit (.natVal _) => some (mkConst ``Nat)
  | .lit (.strVal _) => some (mkConst ``String)
  | .mdata _ e => typeOf env ctx e fuel
  | .proj s i x => do
    let xt ← typeOf env ctx x fuel >>= whnfR env
    let .const s' us := xt.getAppFn | none
    guard (s' == s)
    let f ← (env.fields s)[i]?
    appType env (s ++ f) us (xt.getAppArgs.push x)

/-- Whether a type, whose head is a constant, is another type by definition: a
function type (`Set α`, `Matrix R C α`), or one with another head (`def
Amount := Int`). It is what every definition unfolded makes of it, when that
is decided: a `∀` or a term with another head, or the type itself if it
unfolds no further. -/
def unfoldedType? (env : Env) (t : Expr) : Option (Option Expr) :=
  match whnfD env t with
  | none => none
  | some f =>
    if f.isForall then some (some f)
    else
      -- Decided only when nothing more could unfold: a head that is a
      -- definition is fuel run out; a recursor or a matcher Lean would
      -- reduce, which this reading does not.
      match f.getAppFn with
      | .const c _ =>
        match env.find? c with
        | some (.inductInfo _) | some (.ctorInfo _) | some (.axiomInfo _) | some (.opaqueInfo _) =>
          if t.getAppFn.constName? == some c then some none else some (some f)
        | _ => none
      | .sort _ | .fvar _ | .mvar _ | .lit _ => some (some f)
      | _ => none

/-- The sort of an expression of type `t`, as `Notation.sortKey` computes it
with the elaborator (DESIGN §18.3), read off the type: `Prop` and `Sort`;
the head constant of the type, every definition unfolded, with its type
arguments; `(A → B)` for a function type, a type that is one by definition
included; `?m` for a metavariable, `'x` for a free variable; `*` when
unknown. `none` where the reading cannot decide what the elaborator would,
so the caller asks it: a type's unfolding that outruns the fuel, an
argument whose type the term does not carry. -/
def sortKey (env : Env) (ctx : Array Expr) (t : Expr) (fuel : Nat := Gather.maxFuel) : Option String :=
  match fuel with
  | 0 => none
  | fuel + 1 => do
  let t ← whnfR env t
  match t with
  | .sort .zero => return "Prop"
  | .sort u => return if u.isNeverZero then "Sort" else "Sort*"
  | .forallE _ d b _ =>
    if b.hasLooseBVars then return "*"
    let d ← sortKey env ctx d fuel
    let b ← sortKey env ctx b fuel
    return if d == "*" && b == "*" then "*" else s!"({d} → {b})"
  | _ =>
    if t.getAppFn.isConst then
      match unfoldedType? env t with
      | none => none
      | some (some f) => return ← sortKey env ctx f fuel
      | some none => pure ()
    match t.getAppFn with
    | .const n _ =>
      let mut args : Array String := #[]
      for x in t.getAppArgs do
        let xt ← typeOf env ctx x >>= whnfR env
        if xt.isSort then args := args.push (← sortKey env ctx x fuel)
      return if args.isEmpty then n.toString else s!"{n}({", ".intercalate args.toList})"
    | .mvar m => return s!"?{m.name}"
    | .fvar f => return s!"'{f.name}"
    | _ => return "*"

end Imprimatur.Typing
