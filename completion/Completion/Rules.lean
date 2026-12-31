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

/-- **Instances.** `u` is the instance of `d`: it is a variable in scope, or the table's. -/
inductive Inst (Γ : Scope) (d u : Term) : Prop where
  /-- a variable in scope, which the page gives a type -/
  | scope (x : Nat) (t : Term) : (x, t) ∈ Γ → x < quiet → J.TEq t d → J.Eqv (.free x) u → Inst Γ d u
  /-- an instance of the table, its variables filled -/
  | table (g t : Term) (ρ : Nat → Term) : (g, t) ∈ T.insts → (∀ i, (ρ i).closed = true) →
      J.TEq d (g.sub ρ) → J.Eqv u (t.sub ρ) → Inst Γ d u

/-- A function's type given its arguments: what it takes, and what it returns. -/
def Term.given : List Term → Term → Option (List (Kind × Term) × Term)
  | [], t => some ([], t)
  | u :: us, .pi c d b => (Term.given us (b.inst u)).map fun (ds, r) => ((c, d) :: ds, r)
  | _ :: _, _ => none

/-- **Conversions.** `Converted Γ path d k t A C u D`: the term `t` of type `A`, with the
conversions `C`, becomes `u` of type `d`, with the conversions `D`, by at most `k` more. -/
inductive Converted (Γ : Scope) (path : List Nat) (d : Term) : Nat → Term → Term → List Site → Term → List Site → Prop where
  /-- as it is -/
  | done {k t A C} : J.TEq A d → Converted Γ path d k t A C t C
  /-- one conversion, and then what is left -/
  | step {k t A C u D} (c : Conv) (K : Const) (us : List Term) (ds : List (Kind × Term)) (R : Term) (q : Kind) (S : Term) :
      c ∈ T.convs → T.const c.fn = some K → us.length = c.args → (∀ u ∈ us, u.closed = true) →
      Term.given us K.type = some (ds, R) → us[c.at_]? = some t → ds[c.at_]? = some (q, S) →
      J.TEq A S → (∀ (j : Nat) g u, ds[j]? = some (Kind.inst, g) → us[j]? = some u → Inst J Γ g u) →
      Converted Γ path d k ((Term.const c.fn).apps us) R (⟨path, c.fn⟩ :: C) u D →
      Converted Γ path d (k + 1) t A C u D

/-- **Completions.** `Completes σ Γ e path t A C`: the reading `e` may be completed to the
term `t` of type `A`, where `σ` fills its holes, with the conversions `C`. What has no
entry in the tables may be of any type. -/
inductive Completes (σ : Nat → Term) : Scope → Reading → List Nat → Term → Term → List Site → Prop where
  /-- a variable, of the type in scope -/
  | free {Γ x path A} : A.closed = true → (∀ B, Γ.find x = some B → B = A) → Completes σ Γ (.free x) path (.free x) A []
  /-- a constant, of its type -/
  | const {Γ c path A} : A.closed = true → (∀ k, T.const c = some k → k.type = A) → Completes σ Γ (.const c) path (.const c) A []
  /-- a sort -/
  | sort {Γ path} : Completes σ Γ .sort path .sort .sort []
  /-- a numeral -/
  | num {Γ n path} : Completes σ Γ (.num n) path (.num n) (.const T.nat) []
  /-- a string -/
  | str {Γ s path} : Completes σ Γ (.str s) path (.str s) (.const T.string) []
  /-- what the page leaves out, of any type -/
  | gap {Γ i path A} : A.closed = true → Completes σ Γ (.gap i) path (σ i) A []
  /-- an argument that the page hides; an instance is one that the document gives -/
  | hid {Γ f i path t F C} (k : Kind) (d r : Term) :
      Completes σ Γ f (2 :: path) t F C → J.TEq F (.pi k d r) → J.Ty (σ i) d → (r.inst (σ i)).closed = true →
      (∀ d' r', J.TEq F (.pi .inst d' r') → Inst J Γ d' (σ i)) →
      Completes σ Γ (.hid f i) path (.app t (σ i)) (r.inst (σ i)) C
  /-- an application, its argument converted where that is allowed -/
  | app {Γ f a path t F C s S C₁ u C₂} (k : Kind) (d r : Term) :
      Completes σ Γ f (2 :: path) t F C → J.TEq F (.pi k d r) →
      Completes σ Γ a (3 :: path) s S C₁ → Converted J Γ (3 :: path) d (allow T f) s S C₁ u C₂ → J.Ty u d →
      d.closed = true → (r.inst u).closed = true →
      Completes σ Γ (.app f a) path (.app t u) (r.inst u) (C ++ C₂)
  /-- a λ, its body under one variable more -/
  | lam {Γ x d b path t S C u B C₁} :
      Completes σ Γ d (0 :: path) t S C → J.TEq S .sort → Completes σ ((x, t) :: Γ) b (1 :: path) u B C₁ →
      Completes σ Γ (.lam x d b) path (.lamOf x t u) (.pi .plain t (B.close x)) (C ++ C₁)
  /-- a function type that names its variable -/
  | pi {Γ k x d b path t S C u B C₁} :
      Completes σ Γ d (0 :: path) t S C → J.TEq S .sort → Completes σ ((x, t) :: Γ) b (1 :: path) u B C₁ → J.TEq B .sort →
      Completes σ Γ (.pi k x d b) path (.piOf k x t u) .sort (C ++ C₁)
  /-- a function type that does not, or an implication -/
  | imp {Γ k d b path t S C u B C₁} :
      Completes σ Γ d (0 :: path) t S C → J.TEq S .sort → Completes σ Γ b (1 :: path) u B C₁ → J.TEq B .sort →
      Completes σ Γ (.imp k d b) path (.pi k t u) .sort (C ++ C₁)
  /-- a type that the page shows -/
  | asc {Γ d e path t S C s A C₁ u C₂} :
      Completes σ Γ d (0 :: path) t S C → J.TEq S .sort → Completes σ Γ e (1 :: path) s A C₁ →
      Converted J Γ (1 :: path) t convs s A C₁ u C₂ →
      Completes σ Γ (.asc d e) path u t (C ++ C₂)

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
