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

/-- **What is assumed of Lean's equality.** In a scope, `Eqv` is equality of terms, `TEq`
equality of types, and `Ty u d` says that `u` is a `d`. Equality is partial: a term is
equal to itself only if it is typed, and `Eqv Γ a a` says that it is. So the laws are asked
of typed terms alone. -/
structure Equality (T : Table) where
  /-- two terms are equal -/
  Eqv : Scope → Term → Term → Prop
  /-- two types are equal, as types -/
  TEq : Scope → Term → Term → Prop
  /-- a term has a type -/
  Ty : Scope → Term → Term → Prop
  -- a partial equivalence
  /-- equality goes both ways -/
  symm : ∀ {Γ a b}, Eqv Γ a b → Eqv Γ b a
  /-- equality goes from one to the next -/
  trans : ∀ {Γ a b c}, Eqv Γ a b → Eqv Γ b c → Eqv Γ a c
  -- the parts of a typed term are typed
  /-- the function of a typed application is typed -/
  fn : ∀ {Γ f a}, Eqv Γ (.app f a) (.app f a) → Eqv Γ f f
  /-- the argument of a typed application is typed -/
  arg : ∀ {Γ f a}, Eqv Γ (.app f a) (.app f a) → Eqv Γ a a
  /-- what a typed field is a field of is typed -/
  whole : ∀ {Γ s i e}, Eqv Γ (.proj s i e) (.proj s i e) → Eqv Γ e e
  -- it is kept by every construction of a typed term, and unfolds
  /-- it is kept by application -/
  app : ∀ {Γ f f' a a'}, Eqv Γ f f' → Eqv Γ a a' → Eqv Γ (.app f a) (.app f a) → Eqv Γ (.app f a) (.app f' a')
  /-- it is kept by fields -/
  proj : ∀ {Γ s i e e'}, Eqv Γ e e' → Eqv Γ (.proj s i e) (.proj s i e) → Eqv Γ (.proj s i e) (.proj s i e')
  /-- what fills a hole of a typed term is typed, where what fills its holes is closed: a
  filler with a loose variable may be typed only under the binders of the term -/
  filler : ∀ {Γ} {σ : Nat → Term} (t : Term), (∀ i ∈ t.holes [], (σ i).closed = true) → Eqv Γ (t.mapHoles σ) (t.mapHoles σ) →
    ∀ i ∈ t.holes [], Eqv Γ (σ i) (σ i)
  /-- it is kept where equal terms fill the holes of one term -/
  fills : ∀ {Γ} {σ τ : Nat → Term} (t : Term), (∀ i ∈ t.holes [], Eqv Γ (σ i) (τ i)) →
    Eqv Γ (t.mapHoles σ) (t.mapHoles σ) → Eqv Γ (t.mapHoles σ) (t.mapHoles τ)
  /-- it is kept where equal terms are put for the bound variable of one term -/
  inst : ∀ {Γ u u'} (r : Term), Eqv Γ u u' → Eqv Γ (r.inst u) (r.inst u) → Eqv Γ (r.inst u) (r.inst u')
  /-- it is kept by a λ that names its variable -/
  lamOf : ∀ {Γ x d d' b b'}, Eqv Γ d d' → Eqv Γ b b' → Eqv Γ (.lamOf x d b) (.lamOf x d b) → Eqv Γ (.lamOf x d b) (.lamOf x d' b')
  /-- and by a function type that does -/
  piOf : ∀ {Γ k x d d' b b'}, Eqv Γ d d' → Eqv Γ b b' → Eqv Γ (.piOf k x d b) (.piOf k x d b) → Eqv Γ (.piOf k x d b) (.piOf k x d' b')
  /-- and by a function type over a variable that is bound, where it is the type of a `fun`
  that names the variable: that says that `b` is typed with the variable a `d` -/
  pic : ∀ {Γ k x d d' b b' u}, Eqv Γ d d' → Eqv Γ b b' → Ty Γ (.lamOf x d u) (.pi k d (b.close x)) →
    Eqv Γ (.pi k d (b.close x)) (.pi k d' (b'.close x))
  /-- and by one that binds none -/
  arrow : ∀ {Γ k d d' b b'}, Eqv Γ d d' → Eqv Γ b b' → Eqv Γ (.pi k d b) (.pi k d b) → Eqv Γ (.pi k d b) (.pi k d' b')
  /-- a definition is equal to its value -/
  delta : ∀ {Γ n c v}, T.const n = some c → c.value = some v → Eqv Γ (.const n) (.const n) → Eqv Γ (.const n) v
  /-- of a closed argument: `inst` puts it under binders as it is -/
  beta : ∀ {Γ} d b a, a.closed = true → Eqv Γ (.app (.lam d b) a) (.app (.lam d b) a) → Eqv Γ (.app (.lam d b) a) (b.inst a)
  /-- a field of a structure that is written out is what is written there, where the field is
  of the structure that the constructor makes -/
  field : ∀ {Γ s i n e v c}, e.head = .const c → T.ctor c = some (s, n) → e.args[n + i]? = some v →
    Eqv Γ (.proj s i e) (.proj s i e) → Eqv Γ (.proj s i e) v
  -- type formers are apart from all else, and determine their arguments
  /-- a type former is equal to nothing with another head -/
  former : ∀ {Γ a b h h'}, Eqv Γ a b → headOf T a = some h → headOf T b = some h' → (h.former || h'.former) = true → h = h'
  /-- equal types with one former have equal arguments; nothing is asked of the levels of
  equal sorts -/
  args : ∀ {Γ a b h}, Eqv Γ a b → headOf T a = some h → headOf T b = some h → h.former = true → h ≠ .pi → h ≠ .sort →
    ∀ (i : Nat) (x y : Term), a.args[i]? = some x → b.args[i]? = some y → Eqv Γ x y
  /-- equal function types take the same -/
  dom : ∀ {Γ k k' d d' r r'}, Eqv Γ (.pi k d r) (.pi k' d' r') → Eqv Γ d d'
  /-- equal function types that do not depend on what they take return the same -/
  cod : ∀ {Γ k k' d d' r r'}, Eqv Γ (.pi k d r) (.pi k' d' r') → r.uses 0 = false → r'.uses 0 = false →
    ∀ u, Eqv Γ (r.inst u) (r'.inst u)
  /-- numerals are equal only to themselves -/
  num : ∀ {Γ n m}, Eqv Γ (.num n) (.num m) → n = m
  /-- strings are equal only to themselves -/
  str : ∀ {Γ s t}, Eqv Γ (.str s) (.str t) → s = t
  -- of types, all that has a head is apart from what has another
  /-- equality of types goes both ways -/
  tsymm : ∀ {Γ a b}, TEq Γ a b → TEq Γ b a
  /-- types that are equal are equal as terms -/
  terms : ∀ {Γ a b}, TEq Γ a b → Eqv Γ a b
  /-- a type may be replaced by an equal term -/
  resp : ∀ {Γ a a' b}, Eqv Γ a a' → TEq Γ a b → TEq Γ a' b
  /-- types with different heads are apart -/
  clash : ∀ {Γ a b h h'}, TEq Γ a b → headOf T a = some h → headOf T b = some h' → h.apart h' = false
  /-- equal types with one head have equal arguments, a type's as a type -/
  targs : ∀ {Γ a b h}, TEq Γ a b → headOf T a = some h → headOf T b = some h → h ≠ .pi → h ≠ .sort →
    ∀ (i : Nat) (x y : Term), a.args[i]? = some x → b.args[i]? = some y →
      if (kindsOf T h).getD i false then TEq Γ x y else Eqv Γ x y
  /-- equal function types take equal types -/
  tdom : ∀ {Γ k k' d d' r r'}, TEq Γ (.pi k d r) (.pi k' d' r') → TEq Γ d d'
  /-- equal function types that do not depend on what they take return equal types -/
  tcod : ∀ {Γ k k' d d' r r'}, TEq Γ (.pi k d r) (.pi k' d' r') → r.uses 0 = false → r'.uses 0 = false →
    ∀ u, TEq Γ (r.inst u) (r'.inst u)
  /-- what has a type is typed -/
  tyl : ∀ {Γ u d}, Ty Γ u d → Eqv Γ u u
  /-- and so is the type -/
  tyr : ∀ {Γ u d}, Ty Γ u d → Eqv Γ d d
  /-- a term of a type is of any equal type -/
  tyc : ∀ {Γ u d d'}, Ty Γ u d → TEq Γ d d' → Ty Γ u d'
  /-- equal function types return equal types of a variable -/
  ttinst : ∀ {Γ k k' d d' r r' x}, TEq Γ (.pi k d r) (.pi k' d' r') → Ty Γ (.free x) d' → TEq Γ (r.inst (.free x)) (r'.inst (.free x))
  /-- equal function types return the same of an argument -/
  tinst : ∀ {Γ k k' d d' r r' u}, TEq Γ (.pi k d r) (.pi k' d' r') → Ty Γ u d' → Eqv Γ (r.inst u) (r'.inst u)

variable {T : Table} (J : Equality T)

/-- A type is a sort, at some level. -/
def Equality.Sorted (Θ : Scope) (B : Term) : Prop := ∃ l, J.TEq Θ B (.app .sort l)

/-- **Instances.** Equalities hold in the scope `Θ`, which has every variable that the
completion binds; `Γ` has those in scope here. `u` is the instance of `X`: it is a variable in scope, or the table's. -/
inductive Inst (Θ Γ : Scope) (X u : Term) : Prop where
  /-- a variable in scope, which the page gives a type -/
  | scope (x : Nat) (B : Term) : (x, B) ∈ Γ → x < quiet → J.TEq Θ B X → J.Eqv Θ (.free x) u → Inst Θ Γ X u
  /-- an instance of the table, its variables filled -/
  | table (Y t : Term) (σ : Nat → Term) : (Y, t) ∈ T.insts → (∀ i, (σ i).closed = true) →
      J.TEq Θ X (Y.sub σ) → J.Eqv Θ u (t.sub σ) → Inst Θ Γ X u

/-- A function's type given its arguments: what it takes, and what it returns. -/
def Term.given : List Term → Term → Option (List (Kind × Term) × Term)
  | [], t => some ([], t)
  | u :: us, .pi c d b => (Term.given us (b.inst u)).map fun (ds, r) => ((c, d) :: ds, r)
  | _ :: _, _ => none

/-- **Conversions.** `Converted Θ Γ π X m t B C u C'`: the term `t` of type `B`, with the
conversions `C`, becomes `u` of type `X`, with the conversions `C'`, by at most `m` more. -/
inductive Converted (Θ Γ : Scope) (π : List Nat) (X : Term) : Nat → Term → Term → List Site → Term → List Site → Prop where
  /-- as it is -/
  | done {m t B C} : J.TEq Θ B X → Converted Θ Γ π X m t B C t C
  /-- one conversion, and then what is left -/
  | step {m t B C u C'} (f : Conv) (c : Const) (ts : List Term) (Xs : List (Kind × Term)) (Y : Term) (κ : Kind) (Z : Term) :
      f ∈ T.convs → T.const f.fn = some c → ts.length = f.args → (∀ t ∈ ts, t.closed = true) →
      Term.given ts c.type = some (Xs, Y) → J.Ty Θ ((Term.const f.fn).apps ts) Y → ts[f.at_]? = some t → Xs[f.at_]? = some (κ, Z) →
      J.TEq Θ B Z → (∀ (j : Nat) X' t', Xs[j]? = some (Kind.inst, X') → ts[j]? = some t' → Inst J Θ Γ X' t') →
      Converted Θ Γ π X m ((Term.const f.fn).apps ts) Y (⟨π, f.fn⟩ :: C) u C' →
      Converted Θ Γ π X (m + 1) t B C u C'

/-- **Completions.** `Completes Θ σ Γ q π t B C`: the reading `q`, which stands at `π`, may be
completed to the term `t` of type `B`, where `σ` fills its holes, with the conversions `C`.
What has no entry in the tables may be of any type. -/
inductive Completes (Θ : Scope) (σ : Nat → Term) : Scope → Reading → List Nat → Term → Term → List Site → Prop where
  /-- a variable, of the type in scope -/
  | free {Γ x π B} : B.closed = true → (∀ B', Γ.find x = some B' → B' = B) → J.Ty Θ (.free x) B → Completes Θ σ Γ (.free x) π (.free x) B []
  /-- a constant, of its type -/
  | const {Γ n π B} : B.closed = true → (∀ c, T.const n = some c → c.type = B) → J.Ty Θ (.const n) B → Completes Θ σ Γ (.const n) π (.const n) B []
  /-- a sort -/
  | sort {Γ π} : J.Ty Θ .sort T.sortType → Completes Θ σ Γ .sort π .sort T.sortType []
  /-- a numeral -/
  | num {Γ n π} : J.Ty Θ (.num n) (.const T.nat) → Completes Θ σ Γ (.num n) π (.num n) (.const T.nat) []
  /-- a string -/
  | str {Γ s π} : J.Ty Θ (.str s) (.const T.string) → Completes Θ σ Γ (.str s) π (.str s) (.const T.string) []
  /-- what the page leaves out, of any type -/
  | gap {Γ i π B} : B.closed = true → J.Ty Θ (σ i) B → Completes Θ σ Γ (.gap i) π (σ i) B []
  /-- an argument that the page hides; an instance is one that the document gives -/
  | hid {Γ q i π t B C} (κ : Kind) (X Y : Term) :
      Completes Θ σ Γ q (2 :: π) t B C → J.TEq Θ B (.pi κ X Y) → J.Ty Θ (σ i) X → (Y.inst (σ i)).closed = true →
      (∀ X' Y', J.TEq Θ B (.pi .inst X' Y') → Inst J Θ Γ X' (σ i)) → J.Ty Θ (.app t (σ i)) (Y.inst (σ i)) →
      Completes Θ σ Γ (.hid q i) π (.app t (σ i)) (Y.inst (σ i)) C
  /-- an application, its argument converted where that is allowed -/
  | app {Γ q₁ q₂ π t B C s B' C₁ u C₂} (κ : Kind) (X Y : Term) :
      Completes Θ σ Γ q₁ (2 :: π) t B C → J.TEq Θ B (.pi κ X Y) →
      Completes Θ σ Γ q₂ (3 :: π) s B' C₁ → Converted J Θ Γ (3 :: π) X (allow T q₁) s B' C₁ u C₂ → J.Ty Θ u X →
      X.closed = true → (Y.inst u).closed = true → J.Ty Θ (.app t u) (Y.inst u) →
      Completes Θ σ Γ (.app q₁ q₂) π (.app t u) (Y.inst u) (C ++ C₂)
  /-- a λ, its body under one variable more -/
  | lam {Γ x q₁ q₂ π t B C u B' C₁} :
      Completes Θ σ Γ q₁ (0 :: π) t B C → J.Sorted Θ B → Completes Θ σ ((x, t) :: Γ) q₂ (1 :: π) u B' C₁ →
      J.Ty Θ (.free x) t → J.Ty Θ (.lamOf x t u) (.pi .plain t (B'.close x)) →
      Completes Θ σ Γ (.lam x q₁ q₂) π (.lamOf x t u) (.pi .plain t (B'.close x)) (C ++ C₁)
  /-- a function type that names its variable: a type of some sort -/
  | pi {Γ κ x q₁ q₂ π t B C u B' C₁} (l : Term) :
      Completes Θ σ Γ q₁ (0 :: π) t B C → J.Sorted Θ B → Completes Θ σ ((x, t) :: Γ) q₂ (1 :: π) u B' C₁ → J.Sorted Θ B' →
      J.Ty Θ (.free x) t → l.closed = true → J.Ty Θ (.piOf κ x t u) (.app .sort l) →
      Completes Θ σ Γ (.pi κ x q₁ q₂) π (.piOf κ x t u) (.app .sort l) (C ++ C₁)
  /-- a function type that does not, or an implication -/
  | imp {Γ κ q₁ q₂ π t B C u B' C₁} (l : Term) :
      Completes Θ σ Γ q₁ (0 :: π) t B C → J.Sorted Θ B → Completes Θ σ Γ q₂ (1 :: π) u B' C₁ → J.Sorted Θ B' →
      l.closed = true → J.Ty Θ (.pi κ t u) (.app .sort l) →
      Completes Θ σ Γ (.imp κ q₁ q₂) π (.pi κ t u) (.app .sort l) (C ++ C₁)
  /-- a type that the page shows -/
  | asc {Γ q₁ q₂ π t B C s B' C₁ u C₂} :
      Completes Θ σ Γ q₁ (0 :: π) t B C → J.Sorted Θ B → Completes Θ σ Γ q₂ (1 :: π) s B' C₁ →
      Converted J Θ Γ (1 :: π) t convs s B' C₁ u C₂ → J.Ty Θ u t →
      Completes Θ σ Γ (.asc q₁ q₂) π u t (C ++ C₂)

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

/-- What a completion builds has its type. -/
theorem Completes.typed {T : Table} {J : Equality T} {Θ : Scope} {σ : Nat → Term} {Γ : Scope} {q : Reading} {π : List Nat} {t B : Term} {C : List Site}
    (h : Completes J Θ σ Γ q π t B C) : J.Ty Θ t B := by
  cases h <;> assumption

end Completion
