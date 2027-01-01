/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Completion.Ways

/-!
# What a way to complete a reading is

The rules, apart from any algorithm. `σ` says what stands in each hole. Types are
compared by an equality that is given, `Equality`: all that is asked of it is stated
there. Nothing here says how to find a completion.
-/

namespace Completion

/-- A term with its holes filled by `σ`. -/
abbrev Term.sub (σ : Nat → Term) (t : Term) : Term := t.mapHoles σ

/-- **What is assumed of Lean's equality.** `Eqv` is equality of terms, `TEq` equality of
types, and `Ty u d` says that `u` is a `d`. -/
structure Equality (T : Table) where
  /-- two terms are equal -/
  Eqv : Term → Term → Prop
  /-- two types are equal, as types -/
  TEq : Term → Term → Prop
  /-- a term has a type -/
  Ty : Term → Term → Prop
  -- an equivalence, kept by every construction, that unfolds
  /-- a term is equal to itself -/
  refl : ∀ a, Eqv a a
  /-- equality goes both ways -/
  symm : ∀ {a b}, Eqv a b → Eqv b a
  /-- equality goes from one to the next -/
  trans : ∀ {a b c}, Eqv a b → Eqv b c → Eqv a c
  /-- it is kept by application -/
  app : ∀ {f f' a a'}, Eqv f f' → Eqv a a' → Eqv (.app f a) (.app f' a')
  /-- it is kept by λ -/
  lam : ∀ {d d' b b'}, Eqv d d' → Eqv b b' → Eqv (.lam d b) (.lam d' b')
  /-- it is kept by function types -/
  pi : ∀ {k d d' b b'}, Eqv d d' → Eqv b b' → Eqv (.pi k d b) (.pi k d' b')
  /-- it is kept by fields -/
  proj : ∀ {s i e e'}, Eqv e e' → Eqv (.proj s i e) (.proj s i e')
  /-- it is kept by ascriptions -/
  asc : ∀ {t t' e e'}, Eqv t t' → Eqv e e' → Eqv (.asc t e) (.asc t' e')
  /-- it is kept where a variable is bound -/
  bind : ∀ {b b'} x, Eqv b b' → Eqv (b.close x) (b'.close x)
  /-- a definition is equal to its value -/
  delta : ∀ {n c v}, T.const n = some c → c.value = some v → Eqv (.const n) v
  /-- of a closed argument: `inst` puts it under binders as it is -/
  beta : ∀ d b a, a.closed = true → Eqv (.app (.lam d b) a) (b.inst a)
  /-- a field of a structure that is written out is what is written there -/
  field : ∀ {s i n e v c}, e.head = .const c → T.ctor c = some n → e.args[n + i]? = some v → Eqv (.proj s i e) v
  -- type formers are apart from all else, and determine their arguments
  /-- a type former is equal to nothing with another head -/
  former : ∀ {a b h h'}, Eqv a b → headOf T a = some h → headOf T b = some h' → (h.former || h'.former) = true → h = h'
  /-- equal types with one former have equal arguments -/
  args : ∀ {a b h}, Eqv a b → headOf T a = some h → headOf T b = some h → h.former = true → h ≠ .pi →
    ∀ (i : Nat) (x y : Term), a.args[i]? = some x → b.args[i]? = some y → Eqv x y
  /-- equal function types take the same -/
  dom : ∀ {k k' d d' r r'}, Eqv (.pi k d r) (.pi k' d' r') → Eqv d d'
  /-- equal function types return the same -/
  cod : ∀ {k k' d d' r r'}, Eqv (.pi k d r) (.pi k' d' r') → ∀ n, Eqv (r.inst (.free (probe n))) (r'.inst (.free (probe n)))
  /-- numerals are equal only to themselves -/
  num : ∀ {n m}, Eqv (.num n) (.num m) → n = m
  /-- strings are equal only to themselves -/
  str : ∀ {s t}, Eqv (.str s) (.str t) → s = t
  -- of types, all that has a head is apart from what has another
  /-- equality of types goes both ways -/
  tsymm : ∀ {a b}, TEq a b → TEq b a
  /-- types that are equal are equal as terms -/
  terms : ∀ {a b}, TEq a b → Eqv a b
  /-- a type may be replaced by an equal term -/
  resp : ∀ {a a' b}, Eqv a a' → TEq a b → TEq a' b
  /-- types with different heads are apart -/
  clash : ∀ {a b h h'}, TEq a b → headOf T a = some h → headOf T b = some h' → h = h'
  /-- equal types with one head have equal arguments, a type's as a type -/
  targs : ∀ {a b h}, TEq a b → headOf T a = some h → headOf T b = some h → h ≠ .pi →
    ∀ (i : Nat) (x y : Term), a.args[i]? = some x → b.args[i]? = some y →
      if (kindsOf T h).getD i false then TEq x y else Eqv x y
  /-- equal function types take equal types -/
  tdom : ∀ {k k' d d' r r'}, TEq (.pi k d r) (.pi k' d' r') → TEq d d'
  /-- equal function types return equal types -/
  tcod : ∀ {k k' d d' r r'}, TEq (.pi k d r) (.pi k' d' r') → ∀ n, TEq (r.inst (.free (probe n))) (r'.inst (.free (probe n)))
  /-- equal function types return the same of an argument -/
  tinst : ∀ {k k' d d' r r' u}, TEq (.pi k d r) (.pi k' d' r') → Ty u d' → Eqv (r.inst u) (r'.inst u)
  /-- no type stands inside itself -/
  apart : ∀ {a b}, TEq a b → Term.inside T a b = false

variable {T : Table} (J : Equality T)

/-- **Instances.** `u` is the instance of `X`: it is a variable in scope, or the table's. -/
inductive Inst (Γ : Scope) (X u : Term) : Prop where
  /-- a variable in scope, which the page gives a type -/
  | scope (x : Nat) (B : Term) : (x, B) ∈ Γ → x < quiet → J.TEq B X → J.Eqv (.free x) u → Inst Γ X u
  /-- an instance of the table, its variables filled -/
  | table (Y t : Term) (σ : Nat → Term) : (Y, t) ∈ T.insts → (∀ i, (σ i).closed = true) →
      J.TEq X (Y.sub σ) → J.Eqv u (t.sub σ) → Inst Γ X u

/-- A function's type given its arguments: what it takes, and what it returns. -/
def Term.given : List Term → Term → Option (List (Kind × Term) × Term)
  | [], t => some ([], t)
  | u :: us, .pi c d b => (Term.given us (b.inst u)).map fun (ds, r) => ((c, d) :: ds, r)
  | _ :: _, _ => none

/-- **Conversions.** `Converted Γ π X m t B C u C'`: the term `t` of type `B`, with the
conversions `C`, becomes `u` of type `X`, with the conversions `C'`, by at most `m` more. -/
inductive Converted (Γ : Scope) (π : List Nat) (X : Term) : Nat → Term → Term → List Site → Term → List Site → Prop where
  /-- as it is -/
  | done {m t B C} : J.TEq B X → Converted Γ π X m t B C t C
  /-- one conversion, and then what is left -/
  | step {m t B C u C'} (f : Conv) (c : Const) (ts : List Term) (Xs : List (Kind × Term)) (Y : Term) (κ : Kind) (Z : Term) :
      f ∈ T.convs → T.const f.fn = some c → ts.length = f.args → (∀ t ∈ ts, t.closed = true) →
      Term.given ts c.type = some (Xs, Y) → ts[f.at_]? = some t → Xs[f.at_]? = some (κ, Z) →
      J.TEq B Z → (∀ (j : Nat) X' t', Xs[j]? = some (Kind.inst, X') → ts[j]? = some t' → Inst J Γ X' t') →
      Converted Γ π X m ((Term.const f.fn).apps ts) Y (⟨π, f.fn⟩ :: C) u C' →
      Converted Γ π X (m + 1) t B C u C'

/-- **Completions.** `Completes σ Γ q π t B C`: the reading `q`, which stands at `π`, may be
completed to the term `t` of type `B`, where `σ` fills its holes, with the conversions `C`.
What has no entry in the tables may be of any type. -/
inductive Completes (σ : Nat → Term) : Scope → Reading → List Nat → Term → Term → List Site → Prop where
  /-- a variable, of the type in scope -/
  | free {Γ x π B} : B.closed = true → (∀ B', Γ.find x = some B' → B' = B) → Completes σ Γ (.free x) π (.free x) B []
  /-- a constant, of its type -/
  | const {Γ n π B} : B.closed = true → (∀ c, T.const n = some c → c.type = B) → Completes σ Γ (.const n) π (.const n) B []
  /-- a sort -/
  | sort {Γ π} : Completes σ Γ .sort π .sort .sort []
  /-- a numeral -/
  | num {Γ n π} : Completes σ Γ (.num n) π (.num n) (.const T.nat) []
  /-- a string -/
  | str {Γ s π} : Completes σ Γ (.str s) π (.str s) (.const T.string) []
  /-- what the page leaves out, of any type -/
  | gap {Γ i π B} : B.closed = true → Completes σ Γ (.gap i) π (σ i) B []
  /-- an argument that the page hides; an instance is one that the document gives -/
  | hid {Γ q i π t B C} (κ : Kind) (X Y : Term) :
      Completes σ Γ q (2 :: π) t B C → J.TEq B (.pi κ X Y) → J.Ty (σ i) X → (Y.inst (σ i)).closed = true →
      (∀ X' Y', J.TEq B (.pi .inst X' Y') → Inst J Γ X' (σ i)) →
      Completes σ Γ (.hid q i) π (.app t (σ i)) (Y.inst (σ i)) C
  /-- an application, its argument converted where that is allowed -/
  | app {Γ q₁ q₂ π t B C s B' C₁ u C₂} (κ : Kind) (X Y : Term) :
      Completes σ Γ q₁ (2 :: π) t B C → J.TEq B (.pi κ X Y) →
      Completes σ Γ q₂ (3 :: π) s B' C₁ → Converted J Γ (3 :: π) X (allow T q₁) s B' C₁ u C₂ → J.Ty u X →
      X.closed = true → (Y.inst u).closed = true →
      Completes σ Γ (.app q₁ q₂) π (.app t u) (Y.inst u) (C ++ C₂)
  /-- a λ, its body under one variable more -/
  | lam {Γ x q₁ q₂ π t B C u B' C₁} :
      Completes σ Γ q₁ (0 :: π) t B C → J.TEq B .sort → Completes σ ((x, t) :: Γ) q₂ (1 :: π) u B' C₁ →
      Completes σ Γ (.lam x q₁ q₂) π (.lamOf x t u) (.pi .plain t (B'.close x)) (C ++ C₁)
  /-- a function type that names its variable -/
  | pi {Γ κ x q₁ q₂ π t B C u B' C₁} :
      Completes σ Γ q₁ (0 :: π) t B C → J.TEq B .sort → Completes σ ((x, t) :: Γ) q₂ (1 :: π) u B' C₁ → J.TEq B' .sort →
      Completes σ Γ (.pi κ x q₁ q₂) π (.piOf κ x t u) .sort (C ++ C₁)
  /-- a function type that does not, or an implication -/
  | imp {Γ κ q₁ q₂ π t B C u B' C₁} :
      Completes σ Γ q₁ (0 :: π) t B C → J.TEq B .sort → Completes σ Γ q₂ (1 :: π) u B' C₁ → J.TEq B' .sort →
      Completes σ Γ (.imp κ q₁ q₂) π (.pi κ t u) .sort (C ++ C₁)
  /-- a type that the page shows -/
  | asc {Γ q₁ q₂ π t B C s B' C₁ u C₂} :
      Completes σ Γ q₁ (0 :: π) t B C → J.TEq B .sort → Completes σ Γ q₂ (1 :: π) s B' C₁ →
      Converted J Γ (1 :: π) t convs s B' C₁ u C₂ →
      Completes σ Γ (.asc q₁ q₂) π u t (C ++ C₂)

/-- What is asked of the tables: that their terms are closed, and have no hole but for
the variables of the instances. -/
structure Table.Clean (T : Table) : Prop where
  /-- of the constants' types -/
  type : ∀ n c, T.const n = some c → c.type.top = 0 ∧ c.type.closed = true
  /-- of the definitions -/
  value : ∀ n c v, T.const n = some c → c.value = some v → v.top = 0 ∧ v.closed = true
  /-- of the instances, which have holes for their variables -/
  insts : ∀ g t, (g, t) ∈ T.insts → g.closed = true ∧ t.closed = true
  /-- a conversion's function takes as many arguments as it is given -/
  convs : ∀ c K, c ∈ T.convs → T.const c.fn = some K → c.args ≤ K.type.arity

end Completion
