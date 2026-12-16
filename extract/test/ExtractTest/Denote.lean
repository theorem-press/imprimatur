/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Imprimatur
import Testkit

/-!
# Unit tests of what a reading denotes (DESIGN §18.4)

Readings over the core pack, denoted against `Init` alone: the term built,
whether it is well typed, and whether it agrees with an expression at
reducible transparency or by skeleton.
-/

open Testkit Imprimatur Imprimatur.Validate Lean Meta

namespace ExtractTest.DenoteTests

/-- A leaf, or a node with children. -/
def l (n : String) : Reading := .node n []
/-- See `l`. -/
def n (name : String) (kids : List Reading) : Reading := .node name kids

/-- Run a `MetaM` computation in an environment with `Init`. -/
unsafe def runMeta {α : Type} (env : Environment) (x : MetaM α) : IO α := do
  let (a, _) ← (x.run' {} {}).toIO { fileName := "<denote>", fileMap := default } { env }
  return a

/-- The cases, over `a b : ℕ` and `p : Prop`, as booleans named for the
check each stands for. -/
unsafe def cases (env : Environment) : IO (Array (String × Bool)) := runMeta env do
  let rules := Packs.core ++ Packs.logic
  let nat := mkConst ``Nat
  withLocalDeclD `a nat fun a => withLocalDeclD `b nat fun b =>
  withLocalDeclD `p (mkSort Level.zero) fun p => do
    let atoms : Array Atom := #[
      { tex := "a", sort := "Nat", fvar := some a.fvarId!, name := "a", expr := some a },
      { tex := "b", sort := "Nat", fvar := some b.fvarId!, name := "b", expr := some b },
      { tex := "p", sort := "Prop", fvar := some p.fvarId!, name := "p", expr := some p },
      { tex := "0", sort := "Nat", expr := some (mkRawNatLit 0) },
      { tex := "1", sort := "Nat", expr := some (mkRawNatLit 1) },
      { tex := "2", sort := "Nat", expr := some (mkRawNatLit 2) },
      { tex := "4", sort := "Nat", expr := some (mkRawNatLit 4) }]
    let denote (r : Reading) : MetaM (Option (Expr × Array MVarId × Denote.Denotation)) := do
      match ← Denote.run rules atoms r with
      | .ok d => pure (some (d.term, d.insts, d))
      | .error _ => pure none
    let prop := mkSort Level.zero
    let mut out := #[]
    -- `a + b` denotes `a + b`, well typed as a natural, and is it.
    let some (c, insts, d) ← denote (n "HAdd.hAdd" [l "a", l "b"]) | return #[("extract/denote/a+b", false)]
    out := out.push ("extract/denote/a+b-typed", ← Denote.wellTyped c insts (some nat))
    out := out.push ("extract/denote/a+b-agrees", ← Denote.agrees (← mkAppM ``HAdd.hAdd #[a, b]) d)
    out := out.push ("extract/denote/a+b-not-b+a", !(← Denote.agrees (← mkAppM ``HAdd.hAdd #[b, a]) d))
    -- `2 + 2` is `4`: with instances unfolded, Lean computes on literals,
    -- and `a + 0` is `a` by its support for offsets of naturals; but
    -- `a · 1` is not `a`, since `Nat.mul` is not unfolded.
    let some (c, insts, d) ← denote (n "HAdd.hAdd" [l "2", l "2"]) | return #[("extract/denote/2+2", false)]
    out := out.push ("extract/denote/2+2-typed", ← Denote.wellTyped c insts (some nat))
    out := out.push ("extract/denote/2+2-is-4", ← Denote.agrees (mkNatLit 4) d)
    let some (_, _, d) ← denote (n "HMul.hMul" [l "a", l "1"]) | return #[("extract/denote/a*1", false)]
    out := out.push ("extract/denote/a*1-not-a", !(← Denote.agrees a d))
    -- `a ≠ b` is `¬ a = b`: `Ne` is reducible.
    let some (c, insts, d) ← denote (n "Ne" [l "a", l "b"]) | return #[("extract/denote/ne", false)]
    out := out.push ("extract/denote/ne-typed", ← Denote.wellTyped c insts (some prop))
    out := out.push ("extract/denote/ne-is-not-eq", ← Denote.agrees (mkNot (← mkAppM ``Eq #[a, b])) d)
    -- `a = 2` is well typed as a proposition, and not as a natural.
    let some (c, insts, d) ← denote (n "Eq" [l "a", l "2"]) | return #[("extract/denote/eq", false)]
    out := out.push ("extract/denote/eq-typed", ← Denote.wellTyped c insts (some prop))
    out := out.push ("extract/denote/eq-not-nat", !(← Denote.wellTyped c insts (some nat)))
    out := out.push ("extract/denote/eq-agrees", ← Denote.agrees (← mkAppM ``Eq #[a, mkNatLit 2]) d)
    -- `a = p` compares a natural with a proposition: no denotation fits, or
    -- an ill-typed one.
    let ill : Bool ← do
      match ← denote (n "Eq" [l "a", l "p"]) with
      | none => pure true
      | some (c, insts, _) => do
        let ok ← Denote.wellTyped c insts (some prop)
        pure (!ok)
    out := out.push ("extract/denote/ill-typed", ill)
    -- `(a : ℤ) = b` rendered as `a = b` reads at ℕ, and that is not the
    -- formula: the casts tell them apart, and the renderer shows them
    -- (`Render.Ctx.explicit`); with them shown, `(a : ℤ) = (b : ℤ)` reads
    -- as the formula through Lean's own coercion (the `ascription` form).
    let int := mkConst ``Int
    let cast (x : Expr) : MetaM Expr := mkAppOptM ``Nat.cast #[some int, none, some x]
    let orig ← mkAppM ``Eq #[← cast a, ← cast b]
    let some (c, insts, d) ← denote (n "Eq" [l "a", l "b"]) | return #[("extract/denote/cast", false)]
    out := out.push ("extract/denote/cast-typed", ← Denote.wellTyped c insts (some prop))
    out := out.push ("extract/denote/cast-differs", !(← Denote.agrees orig d))
    let shown := n "Eq" [n "ascription" [l "a", l "Int"], n "ascription" [l "b", l "Int"]]
    match ← denote shown with
    | none => out := out.push ("extract/denote/ascription", false)
    | some (c, insts, d) =>
      out := out.push ("extract/denote/ascription-typed", ← Denote.wellTyped c insts (some prop))
      out := out.push ("extract/denote/ascription-agrees", ← Denote.agrees orig d)
    out := out.push ("extract/denote/cast-not-plus", !(← Denote.agrees (← mkAppM ``Eq #[← cast a, ← cast (← mkAppM ``HAdd.hAdd #[b, b])]) d))
    -- `a` where an integer is expected is `↑a`: the whole reading is fit to
    -- the type expected, through Lean's coercion.
    match ← Denote.run rules atoms (l "a") (some int) with
    | .error _ => out := out.push ("extract/denote/fit-whole", false)
    | .ok d =>
      out := out.push ("extract/denote/fit-whole-typed", ← Denote.wellTyped d.term d.insts (some int))
      out := out.push ("extract/denote/fit-whole-agrees", ← Denote.agrees (← cast a) d)
    -- `∀ x : ℕ, x = x` by the built-in form, with the bound variable named by the text.
    let r := n "∀" [l "x", l "\\mathbb{N}", n "Eq" [l "x", l "x"]]
    let atoms' := atoms.push { tex := "\\mathbb{N}", sort := "Sort", expr := some nat }
    match ← Denote.run rules atoms' r with
    | .error _ => out := out.push ("extract/denote/forall", false)
    | .ok d =>
      let c := d.term
      out := out.push ("extract/denote/forall-typed", ← Denote.wellTyped c d.insts (some prop))
      let orig ← withLocalDeclD `y nat fun y => do mkForallFVars #[y] (← mkAppM ``Eq #[y, y])
      out := out.push ("extract/denote/forall-agrees", ← Denote.agrees orig d)
    -- A rule's node that no rule reads is no denotation.
    out := out.push ("extract/denote/unknown", (← denote (n "Nowhere.nothing" [l "a"])).isNone)
    -- With `Option.some` hidden by a rule: `∃ S, g S = S ∧ S = a`, where
    -- `g : ℕ → Option ℕ`, reads with `S` a natural, as its second use has
    -- it, and the first use through `some`; the first use alone would make
    -- `S` an option, and the second ill typed.
    let hide (c : Name) (vars : Array (Name × String)) (template : String) (sort : String)
        (prec : Nat := 1024) : NotationRule :=
      { pat := .app c (vars.map (.var ·.1)), template, prec, assoc := "left", sort, holeSorts := vars }
    let rules' := rules.push (hide ``Option.some #[(`x, "*")] "#x" "*")
      |>.push (hide ``HAppend.hAppend #[(`a, "?α"), (`b, "?β")] "#a \\mathbin{+\\!\\!+} #b" "?α" 65)
    let optNat ← mkAppM ``Option #[nat]
    let listInt ← mkAppM ``List #[int]
    let gTy ← mkArrow nat optNat
    let more : Array (String × Bool) ← withLocalDeclD `g gTy fun g => withLocalDeclD `ys listInt fun ys => do
      let mut out : Array (String × Bool) := #[]
      let atoms' := atoms.push { tex := "g", sort := "*", fvar := some g.fvarId!, name := "g", expr := some g }
        |>.push { tex := "ys", sort := "*", fvar := some ys.fvarId!, name := "ys", expr := some ys }
      let r := n "∃" [l "S", n "And" [n "Eq" [n "app" [l "g", l "S"], l "S"], n "Eq" [l "S", l "a"]]]
      match ← Denote.run rules' atoms' r (some prop) with
      | .error _ => out := out.push ("extract/denote/postponed-some", false)
      | .ok d =>
        out := out.push ("extract/denote/postponed-some-typed", ← Denote.wellTyped d.term d.insts (some prop))
        let orig ← withLocalDeclD `S nat fun S => do
          let eq1 ← mkAppM ``Eq #[mkApp g S, ← mkAppM ``Option.some #[S]]
          let eq2 ← mkAppM ``Eq #[S, a]
          mkAppM ``Exists #[← mkLambdaFVars #[S] (mkAnd eq1 eq2)]
        out := out.push ("extract/denote/postponed-some-agrees", ← Denote.agrees orig d)
      -- `[a] ++ ys` with `ys : List ℤ`: the holes of `++` have their own
      -- type variables, which the default instance of `HAppend` ties, so
      -- the literal's element is cast to ℤ.
      let r := n "HAppend.hAppend" [n "list" [l "a"], l "ys"]
      match ← Denote.run rules' atoms' r (some listInt) with
      | .error _ => out := out.push ("extract/denote/default-group", false)
      | .ok d =>
        out := out.push ("extract/denote/default-group-typed", ← Denote.wellTyped d.term d.insts (some listInt))
        let orig ← mkAppM ``HAppend.hAppend #[← mkAppM ``List.cons #[← cast a, ← mkAppOptM ``List.nil #[some int]], ys]
        out := out.push ("extract/denote/default-group-agrees", ← Denote.agrees orig d)
      return out
    return out ++ more

/-- Terms interned into the bundle's table and decoded again are the terms
they were (`Imprimatur.Record`, `Imprimatur.Audit`): closed terms, terms
over a scope, a `let`, a literal, a projection, a universe parameter, and
a hole with its type. -/
unsafe def codec (env : Environment) : IO (Array (String × Bool)) := runMeta env do
  Record.reset
  let nat := mkConst ``Nat
  let u := Level.param `u
  let samples : Array (String × Expr) := #[
    ("extract/record/round-trip/app", mkAppN (mkConst ``Nat.add) #[mkNatLit 1, mkNatLit 2]),
    ("extract/record/round-trip/lambda", .lam `x nat (mkAppN (mkConst ``Nat.succ) #[.bvar 0]) .default),
    ("extract/record/round-trip/pi-implicit",
      .forallE `α (.sort (.succ u)) (.forallE `a (.bvar 0) (.bvar 1) .instImplicit) .implicit),
    ("extract/record/round-trip/let", .letE `y nat (mkNatLit 3) (mkAppN (mkConst ``Nat.add) #[.bvar 0, .bvar 0]) false),
    ("extract/record/round-trip/have", .letE `y nat (mkNatLit 3) (mkAppN (mkConst ``Nat.add) #[.bvar 0, .bvar 0]) true),
    ("extract/record/round-trip/string", .lit (.strVal "a \"quoted\" string")),
    ("extract/record/round-trip/proj",
      .proj ``_root_.Prod 0 (mkAppN (mkConst ``_root_.Prod.mk [.zero, .zero]) #[nat, nat, mkNatLit 1, mkNatLit 2])),
    ("extract/record/round-trip/const-levels", mkConst ``List.nil [.max u .zero])]
  let mut out := #[]
  for (name, e) in samples do
    let (i, _) ← (Record.term e).run {}
    let memo ← IO.mkRef {}
    let e' ← Audit.term { terms := ← Record.table } memo i
    out := out.push (name, e.equal e')
  -- Over a scope: a formula with free variables, recorded as its binders.
  let inScope ← withLocalDeclD `a nat fun a => withLocalDecl `b .implicit nat fun b => do
    let e := mkAppN (mkConst ``Nat.add) #[a, b]
    let (f, _) ← (do
        let scope ← Record.scope
        let t ← Record.term e
        pure (scope, t) : Record.InternM MetaM _).run {}
    let (scope, t) := f
    let memo ← IO.mkRef {}
    let back ← Audit.withScope { terms := ← Record.table } memo scope.toList fun c => do
      let e' ← Audit.term c memo t
      -- The decoded term is over the audit's own variables: compare abstracted.
      return (← mkLambdaFVars c.fvars e').equal (← mkLambdaFVars #[a, b] e)
    return back && scope.size == 2 && scope[1]!.bi == "i"
  out := out.push ("extract/record/scope", inScope)
  -- A hole: recorded with its type, decoded as a fresh metavariable of it.
  let m ← mkFreshExprMVar nat
  let (i, l) ← (Record.term (mkAppN (mkConst ``Nat.succ) #[m])).run {}
  let memo ← IO.mkRef {}
  let mut c : Audit.Ctx := { terms := ← Record.table }
  for (n, t) in l.holes do
    c := { c with holes := c.holes.insert n (← mkFreshExprMVar (← Audit.term c memo t)) }
  let e' ← Audit.term c memo i
  out := out.push ("extract/record/hole", l.holes.size == 1 && e'.isApp && e'.appArg!.isMVar &&
    (← inferType e'.appArg!).equal nat)
  return out

/-- The gatherer's syntactic test for a proposition (`Gather.isProp?`,
docs/verified-extraction.md, phase C): decided where the head's type says,
undecided where only unfolding would, and never against Lean. -/
unsafe def propCases (env : Environment) : IO (Array (String × Bool)) := runMeta env do
  let genv : Gather.Env := { find? := env.find? }
  let nat := mkConst ``Nat
  let prop := mkSort .zero
  let one := mkNatLit 1
  let eq := mkAppN (mkConst ``Eq [.succ .zero]) #[nat, one, one]
  let cases : Array (String × Array Expr × Expr × Option Bool) := #[
    ("extract/gather/prop/type", #[], nat, some false),
    ("extract/gather/prop/eq", #[], eq, some true),
    ("extract/gather/prop/forall-prop", #[], .forallE `n nat (mkAppN (mkConst ``Eq [.succ .zero]) #[nat, .bvar 0, .bvar 0]) .default, some true),
    ("extract/gather/prop/forall-type", #[], .forallE `n nat prop .default, some false),
    ("extract/gather/prop/decidable", #[], mkApp (mkConst ``Decidable) eq, some false),
    ("extract/gather/prop/nonempty", #[], mkApp (mkConst ``Nonempty [.succ .zero]) nat, some true),
    ("extract/gather/prop/sort-param", #[], mkSort (.param `u), some false),
    ("extract/gather/prop/prop-itself", #[], prop, some false),
    ("extract/gather/prop/bvar-prop", #[prop], .bvar 0, some true),
    ("extract/gather/prop/bvar-type", #[mkSort (.succ .zero)], .bvar 0, some false),
    ("extract/gather/prop/bvar-pred", #[.forallE `n nat prop .default], mkApp (.bvar 0) one, some true),
    ("extract/gather/prop/bvar-term", #[mkSort (.succ .zero), .bvar 0], .bvar 0, some false),
    ("extract/gather/prop/id-prop", #[], mkAppN (mkConst ``id [.zero]) #[prop, mkConst ``True], some true),
    ("extract/gather/prop/id-type", #[], mkAppN (mkConst ``id [.succ .zero]) #[mkSort (.succ .zero), nat], some false),
    ("extract/gather/prop/let", #[], .letE `p prop (mkConst ``True) (.bvar 0) false, some true),
    ("extract/gather/prop/undecided-def", #[.forallE `n nat (mkApp (mkConst ``Function.const [.zero, .succ .zero]) nat) .default],
      mkApp (.bvar 0) one, none)]
  let mut out := #[]
  for (name, ctx, t, expected) in cases do
    let got := Gather.isProp? genv ctx t
    out := out.push (name, got == expected)
    -- Where decided, Lean agrees.
    if let some b := got then
      let lean ← Render.withBinderTypes ctx.toList #[] fun xs => isProp (t.instantiateRev xs)
      out := out.push (name ++ "/lean-agrees", b == lean)
  return out

/-- A reading's skeleton (`Imprimatur.Skeleton`, docs/verified-extraction.md,
phase E): the denotation refines one of the reading's candidates; another
reading's does not; a hole is refined by anything; a coercion around the
term, and a value wrapped as a function from a proof, are allowed. -/
unsafe def skeletonCases (env : Environment) : IO (Array (String × Bool)) := runMeta env do
  let rules := Packs.core ++ Packs.logic
  let nat := mkConst ``Nat
  let int := mkConst ``Int
  withLocalDeclD `a nat fun a => withLocalDeclD `b nat fun b => do
    let atoms : Array Atom := #[
      { tex := "a", sort := "Nat", fvar := some a.fvarId!, name := "a", expr := some a },
      { tex := "b", sort := "Nat", fvar := some b.fvarId!, name := "b", expr := some b },
      { tex := "1", sort := "Nat", name := "1", expr := some (mkNatLit 1) }]
    let inputs : Skeleton.Inputs := { env := ← Render.gatherEnv, rules, atoms }
    let coeTable := Skeleton.coercionTable (← getEnv) rules
    let coe := Skeleton.coercions coeTable
    let mut out := #[]
    let add := n "HAdd.hAdd" [l "a", l "b"]
    let mul := n "HMul.hMul" [l "a", l "b"]
    let skels := Skeleton.candidates inputs add
    out := out.push ("extract/skeleton/candidates", !skels.isEmpty)
    match ← Denote.run rules atoms add (some nat) with
    | .ok d =>
      let den ← instantiateMVars d.term
      out := out.push ("extract/skeleton/add-refines", skels.any (Skeleton.refines coe · den))
      out := out.push ("extract/skeleton/mul-does-not",
        !(Skeleton.candidates inputs mul).any (Skeleton.refines coe · den))
    | .error e => out := out.push (s!"extract/skeleton/add-refines ({e})", false)
    -- A hole is refined by anything; a constant only by itself.
    out := out.push ("extract/skeleton/hole", Skeleton.refines coe (.mvar ⟨`h⟩) (mkApp2 (mkConst ``Nat.add) a b))
    out := out.push ("extract/skeleton/const", Skeleton.refines coe nat nat && !Skeleton.refines coe nat int)
    -- A coercion around the term: `↑a : ℤ` refines `a`, by Lean's registry
    -- of coercions; a function declared one refines likewise, undeclared not.
    let cast ← mkAppOptM ``Nat.cast #[some int, none, some a]
    let succ := mkApp (mkConst ``Nat.succ) a
    let coe' : Name → Option (Nat × Nat) := fun c => if c == ``Nat.succ then some (1, 0) else coe c
    out := out.push ("extract/skeleton/coercion",
      Skeleton.refines coe a cast && Skeleton.refines coe' a succ && !Skeleton.refines coe a succ)
    -- A value wrapped as a function from a proof.
    let wrapped := Expr.lam `h (mkConst ``True) a .default
    out := out.push ("extract/skeleton/proof-function", Skeleton.refines coe a wrapped)
    -- A numeral's skeleton is `OfNat.ofNat` at holes; the denotation fills them.
    match ← Denote.run rules atoms (n "HAdd.hAdd" [l "a", l "1"]) (some nat) with
    | .ok d =>
      let den ← instantiateMVars d.term
      out := out.push ("extract/skeleton/numeral",
        (Skeleton.candidates inputs (n "HAdd.hAdd" [l "a", l "1"])).any (Skeleton.refines coe · den))
    | .error e => out := out.push (s!"extract/skeleton/numeral ({e})", false)
    return out

/-- All the denotation tests. -/
unsafe def tests : TestM Unit := group "denote" do
  initSearchPath (← findSysroot)
  let env ← Compat.importPrivate #[`Init]
  for (name, ok) in ← cases env do
    check name ok
  for (name, ok) in ← codec env do
    check name ok
  for (name, ok) in ← propCases env do
    check name ok
  for (name, ok) in ← skeletonCases env do
    check name ok

end ExtractTest.DenoteTests
