/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Completion.Unify

/-!
# Conversion

Two terms are convertible when they unfold to a common one: by β, by unfolding a
definition, and by taking a field of a structure that is written out. This module proves
that unfolding is confluent (Tait and Martin-Löf's proof, as Takahashi has it).
`Model.lean` shows that conversion has all the laws of `Equality`.
-/

namespace Completion

variable {T : Table}

/-! ## Substitution under binders -/

/-- Make room for a binder at `k`. -/
def Term.lift : Term → (k : Nat) → Term
  | .var i, k => if i ≥ k then .var (i + 1) else .var i
  | .app f a, k => .app (f.lift k) (a.lift k)
  | .lam d b, k => .lam (d.lift k) (b.lift (k + 1))
  | .pi c d b, k => .pi c (d.lift k) (b.lift (k + 1))
  | .proj s i e, k => .proj s i (e.lift k)
  | .asc t e, k => .asc (t.lift k) (e.lift k)
  | t, _ => t

/-- `Term.inst`, of a term that may have loose variables. -/
def Term.put : Term → (v : Term) → (k : Nat) → Term
  | .var i, v, k => if i = k then v else if i > k then .var (i - 1) else .var i
  | .app f a, v, k => .app (f.put v k) (a.put v k)
  | .lam d b, v, k => .lam (d.put v k) (b.put (v.lift 0) (k + 1))
  | .pi c d b, v, k => .pi c (d.put v k) (b.put (v.lift 0) (k + 1))
  | .proj s i e, v, k => .proj s i (e.put v k)
  | .asc t e, v, k => .asc (t.put v k) (e.put v k)
  | t, _, _ => t

theorem lift_lift (t : Term) : ∀ j k, j ≤ k → (t.lift j).lift (k + 1) = (t.lift k).lift j := by
  induction t with
  | var i =>
    intro j k h; simp only [Term.lift]
    by_cases h1 : i ≥ j <;> by_cases h2 : i ≥ k <;> simp only [h1, h2, ite_true, ite_false, Term.lift] <;>
      (repeat' split) <;> first | rfl | (exfalso; omega)
  | app f a hf ha => intro j k h; simp only [Term.lift, hf j k h, ha j k h]
  | lam d b hd hb => intro j k h; simp only [Term.lift, hd j k h, hb (j + 1) (k + 1) (by omega)]
  | pi c d b hd hb => intro j k h; simp only [Term.lift, hd j k h, hb (j + 1) (k + 1) (by omega)]
  | proj s i e he => intro j k h; simp only [Term.lift, he j k h]
  | asc t e ht he => intro j k h; simp only [Term.lift, ht j k h, he j k h]
  | _ => intros; rfl

theorem put_lift (t : Term) : ∀ v k, (t.lift k).put v k = t := by
  induction t with
  | var i =>
    intro v k; simp only [Term.lift]
    by_cases h : i ≥ k <;> simp only [h, ite_true, ite_false, Term.put] <;> (repeat' split) <;> first | rfl | (exfalso; omega)
  | app f a hf ha => intro v k; simp only [Term.lift, Term.put, hf, ha]
  | lam d b hd hb => intro v k; simp only [Term.lift, Term.put, hd, hb]
  | pi c d b hd hb => intro v k; simp only [Term.lift, Term.put, hd, hb]
  | proj s i e he => intro v k; simp only [Term.lift, Term.put, he]
  | asc t e ht he => intro v k; simp only [Term.lift, Term.put, ht, he]
  | _ => intros; rfl

theorem lift_put (t : Term) : ∀ v j k, j ≤ k → (t.put v j).lift k = (t.lift (k + 1)).put (v.lift k) j := by
  induction t with
  | var i =>
    intro v j k h; simp only [Term.put, Term.lift]
    by_cases h1 : i = j <;> by_cases h2 : i > j <;> by_cases h3 : i ≥ k + 1 <;> simp only [h1, h2, h3, ite_true, ite_false, Term.put, Term.lift] <;>
      (repeat' split) <;> first | rfl | (exfalso; omega) | (simp only [Term.var.injEq]; omega) | simp [Term.put]
  | app f a hf ha => intro v j k h; simp only [Term.lift, Term.put, hf v j k h, ha v j k h]
  | lam d b hd hb => intro v j k h; simp only [Term.lift, Term.put, hd v j k h, hb _ (j + 1) (k + 1) (by omega), lift_lift v 0 k (by omega)]
  | pi c d b hd hb => intro v j k h; simp only [Term.lift, Term.put, hd v j k h, hb _ (j + 1) (k + 1) (by omega), lift_lift v 0 k (by omega)]
  | proj s i e he => intro v j k h; simp only [Term.lift, Term.put, he v j k h]
  | asc t e ht he => intro v j k h; simp only [Term.lift, Term.put, ht v j k h, he v j k h]
  | _ => intros; rfl

theorem lift_put' (t : Term) : ∀ v j k, k ≤ j → (t.put v j).lift k = (t.lift k).put (v.lift k) (j + 1) := by
  induction t with
  | var i =>
    intro v j k h; simp only [Term.put, Term.lift]
    by_cases h1 : i = j <;> by_cases h2 : i > j <;> by_cases h3 : i ≥ k <;> simp only [h1, h2, h3, ite_true, ite_false, Term.put, Term.lift] <;>
      (repeat' split) <;> first | rfl | (exfalso; omega) | (simp only [Term.var.injEq]; omega) | simp [Term.put]
  | app f a hf ha => intro v j k h; simp only [Term.lift, Term.put, hf v j k h, ha v j k h]
  | lam d b hd hb => intro v j k h; simp only [Term.lift, Term.put, hd v j k h, hb _ (j + 1) (k + 1) (by omega), lift_lift v 0 k (by omega)]
  | pi c d b hd hb => intro v j k h; simp only [Term.lift, Term.put, hd v j k h, hb _ (j + 1) (k + 1) (by omega), lift_lift v 0 k (by omega)]
  | proj s i e he => intro v j k h; simp only [Term.lift, Term.put, he v j k h]
  | asc t e ht he => intro v j k h; simp only [Term.lift, Term.put, ht v j k h, he v j k h]
  | _ => intros; rfl

theorem put_put (t : Term) : ∀ u v j k, j ≤ k → (t.put u j).put v k = (t.put (v.lift j) (k + 1)).put (u.put v k) j := by
  induction t with
  | var i =>
    intro u v j k h; simp only [Term.put]
    by_cases h1 : i = j
    · subst h1; rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]; simp [Term.put]
    · rw [ite_eq_right h1]
      by_cases h2 : i > j
      · rw [ite_eq_left h2]
        by_cases h3 : i = k + 1
        · subst h3; rw [ite_eq_left rfl]; simp only [Term.put]; rw [ite_eq_left (by omega), put_lift]
        · rw [ite_eq_right h3]
          by_cases h4 : i > k + 1
          · rw [ite_eq_left h4]; simp only [Term.put]
            rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
          · rw [ite_eq_right h4]; simp only [Term.put]
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h1, ite_eq_left h2]
      · rw [ite_eq_right h2, ite_eq_right (by omega), ite_eq_right (by omega)]; simp only [Term.put]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h1, ite_eq_right h2]
  | app f a hf ha => intro u v j k h; simp only [Term.put, hf u v j k h, ha u v j k h]
  | lam d b hd hb =>
    intro u v j k h
    simp only [Term.put, hd u v j k h, hb _ _ (j + 1) (k + 1) (by omega), lift_lift v 0 j (by omega), lift_put' u v k 0 (by omega)]
  | pi c d b hd hb =>
    intro u v j k h
    simp only [Term.put, hd u v j k h, hb _ _ (j + 1) (k + 1) (by omega), lift_lift v 0 j (by omega), lift_put' u v k 0 (by omega)]
  | proj s i e he => intro u v j k h; simp only [Term.put, he u v j k h]
  | asc t e ht he => intro u v j k h; simp only [Term.put, ht u v j k h, he u v j k h]
  | _ => intros; rfl

theorem close_lift (x : Nat) (t : Term) : ∀ j k, j ≤ k → (t.lift j).close x (k + 1) = (t.close x k).lift j := by
  induction t with
  | var i =>
    intro j k h; simp only [Term.lift, Term.close]
    by_cases h1 : i ≥ j <;> by_cases h2 : i ≥ k <;> simp only [h1, h2, ite_true, ite_false, Term.lift, Term.close] <;>
      (repeat' split) <;> first | rfl | (exfalso; omega)
  | free i => intro j k h; simp only [Term.lift, Term.close]; split <;> (simp only [Term.lift]; try rw [ite_eq_left h])
  | app f a hf ha => intro j k h; simp only [Term.lift, Term.close, hf j k h, ha j k h]
  | lam d b hd hb => intro j k h; simp only [Term.lift, Term.close, hd j k h, hb (j + 1) (k + 1) (by omega)]
  | pi c d b hd hb => intro j k h; simp only [Term.lift, Term.close, hd j k h, hb (j + 1) (k + 1) (by omega)]
  | proj s i e he => intro j k h; simp only [Term.lift, Term.close, he j k h]
  | asc t e ht he => intro j k h; simp only [Term.lift, Term.close, ht j k h, he j k h]
  | _ => intros; rfl

theorem close_put (x : Nat) (t : Term) : ∀ v j k, j ≤ k → (t.put v j).close x k = (t.close x (k + 1)).put (v.close x k) j := by
  induction t with
  | var i =>
    intro v j k h; simp only [Term.put, Term.close]
    by_cases h1 : i = j <;> by_cases h2 : i > j <;> by_cases h3 : i ≥ k + 1 <;> simp only [h1, h2, h3, ite_true, ite_false, Term.put, Term.close] <;>
      (repeat' split) <;> first | rfl | (exfalso; omega) | (simp only [Term.var.injEq]; omega) | simp [Term.put]
  | free i =>
    intro v j k h; simp only [Term.put, Term.close]; split
    · simp only [Term.put]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
    · rfl
  | app f a hf ha => intro v j k h; simp only [Term.close, Term.put, hf v j k h, ha v j k h]
  | lam d b hd hb => intro v j k h; simp only [Term.close, Term.put, hd v j k h, hb _ (j + 1) (k + 1) (by omega), close_lift x v 0 k (by omega)]
  | pi c d b hd hb => intro v j k h; simp only [Term.close, Term.put, hd v j k h, hb _ (j + 1) (k + 1) (by omega), close_lift x v 0 k (by omega)]
  | proj s i e he => intro v j k h; simp only [Term.close, Term.put, he v j k h]
  | asc t e ht he => intro v j k h; simp only [Term.close, Term.put, ht v j k h, he v j k h]
  | _ => intros; rfl

theorem lift_closed (t : Term) : ∀ k, t.closed k = true → t.lift k = t := by
  induction t with
  | var i => intro k h; simp only [Term.closed, decide_eq_true_eq] at h; simp only [Term.lift]; rw [ite_eq_right (by omega)]
  | app f a hf ha => intro k h; simp only [Term.closed, Bool.and_eq_true] at h; simp only [Term.lift, hf k h.1, ha k h.2]
  | lam d b hf ha => intro k h; simp only [Term.closed, Bool.and_eq_true] at h; simp only [Term.lift, hf k h.1, ha _ h.2]
  | pi c d b hf ha => intro k h; simp only [Term.closed, Bool.and_eq_true] at h; simp only [Term.lift, hf k h.1, ha _ h.2]
  | proj s i e he => intro k h; simp only [Term.lift, he k h]
  | asc t e hf ha => intro k h; simp only [Term.closed, Bool.and_eq_true] at h; simp only [Term.lift, hf k h.1, ha k h.2]
  | _ => intros; rfl

theorem put_eq_inst {v : Term} (hv : v.closed = true) (t : Term) : ∀ k, t.put v k = t.inst v k := by
  induction t with
  | var i => intro k; rfl
  | app f a hf ha => intro k; simp only [Term.put, Term.inst, hf, ha]
  | lam d b hd hb => intro k; simp only [Term.put, Term.inst, hd, lift_closed v 0 hv, hb]
  | pi c d b hd hb => intro k; simp only [Term.put, Term.inst, hd, lift_closed v 0 hv, hb]
  | proj s i e he => intro k; simp only [Term.put, Term.inst, he]
  | asc t e ht he => intro k; simp only [Term.put, Term.inst, ht, he]
  | _ => intros; rfl

theorem put_closed {t : Term} (h : t.closed = true) (v : Term) (k : Nat) : t.put v k = t := by
  have key : ∀ (t : Term) (v : Term) k, t.closed k = true → t.put v k = t := by
    intro t
    induction t with
    | var i => intro v k h; simp only [Term.closed, decide_eq_true_eq] at h; simp only [Term.put]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    | app f a hf ha => intro v k h; simp only [Term.closed, Bool.and_eq_true] at h; simp only [Term.put, hf v k h.1, ha v k h.2]
    | lam d b hf ha => intro v k h; simp only [Term.closed, Bool.and_eq_true] at h; simp only [Term.put, hf v k h.1, ha _ _ h.2]
    | pi c d b hf ha => intro v k h; simp only [Term.closed, Bool.and_eq_true] at h; simp only [Term.put, hf v k h.1, ha _ _ h.2]
    | proj s i e he => intro v k h; simp only [Term.put, he v k h]
    | asc t e hf ha => intro v k h; simp only [Term.closed, Bool.and_eq_true] at h; simp only [Term.put, hf v k h.1, ha v k h.2]
    | _ => intros; rfl
  exact key t v k (Term.closed_mono h (Nat.zero_le _))

/-- Whether a term has no variable of a scope. -/
def Term.pure : Term → Bool
  | .free _ => false
  | .app f a => f.pure && a.pure
  | .lam d b | .pi _ d b => d.pure && b.pure
  | .proj _ _ e => e.pure
  | .asc t e => t.pure && e.pure
  | _ => true

theorem close_pure (x : Nat) (t : Term) : ∀ k, t.closed k = true → t.pure = true → t.close x k = t := by
  induction t with
  | var i => intro k h _; simp only [Term.closed, decide_eq_true_eq] at h; simp only [Term.close]; rw [ite_eq_right (by omega)]
  | free i => intro k _ h; cases h
  | app f a hf ha => intro k h p; simp only [Term.closed, Term.pure, Bool.and_eq_true] at h p; simp only [Term.close, hf k h.1 p.1, ha k h.2 p.2]
  | lam d b hf ha => intro k h p; simp only [Term.closed, Term.pure, Bool.and_eq_true] at h p; simp only [Term.close, hf k h.1 p.1, ha _ h.2 p.2]
  | pi c d b hf ha => intro k h p; simp only [Term.closed, Term.pure, Bool.and_eq_true] at h p; simp only [Term.close, hf k h.1 p.1, ha _ h.2 p.2]
  | proj s i e he => intro k h p; simp only [Term.close, he k h p]
  | asc t e hf ha => intro k h p; simp only [Term.closed, Term.pure, Bool.and_eq_true] at h p; simp only [Term.close, hf k h.1 p.1, ha k h.2 p.2]
  | _ => intros; rfl

/-! ## Parallel reduction -/

/-- What is asked of the tables: a definition's value is closed, with no variable; and a
type former or a constructor is no definition. -/
structure Table.Sane (T : Table) : Prop where
  /-- a definition's value is closed, and speaks of no variable or hole -/
  value : ∀ n c v, T.const n = some c → c.value = some v → v.closed = true ∧ v.pure = true
  /-- what is equal to no other constant has no definition -/
  rigid : ∀ n c, T.const n = some c → c.rigid = true → c.value = none
  /-- a constructor has no definition -/
  ctor : ∀ n m c, T.ctor n = some m → T.const n = some c → c.value = none

/-- Unfolding, at any number of places at once. -/
inductive Par (T : Table) : Term → Term → Prop where
  /-- a hole, as it is -/
  | hole i : Par T (.hole i) (.hole i)
  /-- a bound variable, as it is -/
  | var i : Par T (.var i) (.var i)
  /-- a variable in scope, as it is -/
  | free i : Par T (.free i) (.free i)
  /-- a sort, as it is -/
  | sort : Par T .sort .sort
  /-- a constant, as it is -/
  | const n : Par T (.const n) (.const n)
  /-- a numeral, as it is -/
  | num n : Par T (.num n) (.num n)
  /-- a string, as it is -/
  | str s : Par T (.str s) (.str s)
  /-- in both parts of an application -/
  | app {f f' a a'} : Par T f f' → Par T a a' → Par T (.app f a) (.app f' a')
  /-- in both parts of a λ -/
  | lam {d d' b b'} : Par T d d' → Par T b b' → Par T (.lam d b) (.lam d' b')
  /-- in both parts of a function type -/
  | pi {k d d' b b'} : Par T d d' → Par T b b' → Par T (.pi k d b) (.pi k d' b')
  /-- in the structure of a field -/
  | proj {s i e e'} : Par T e e' → Par T (.proj s i e) (.proj s i e')
  /-- in both parts of an ascription -/
  | asc {t t' e e'} : Par T t t' → Par T e e' → Par T (.asc t e) (.asc t' e')
  /-- β -/
  | beta {d b b' a a'} : Par T b b' → Par T a a' → Par T (.app (.lam d b) a) (b'.put a' 0)
  /-- a definition unfolded -/
  | delta {n c v} : T.const n = some c → c.value = some v → Par T (.const n) v
  /-- a sort at a level is a sort: conversion does not tell the levels apart -/
  | level {l} : Par T (.app .sort l) .sort
  /-- a field of a structure that is written out -/
  | field {s i e e' c n v} : Par T e e' → e.head = .const c → T.ctor c = some (s, n) → e'.args[n + i]? = some v → Par T (.proj s i e) v

theorem Par.refl : ∀ t : Term, Par T t t
  | .hole i => .hole i | .var i => .var i | .free i => .free i | .sort => .sort | .const n => .const n | .num n => .num n | .str s => .str s
  | .app f a => .app (.refl f) (.refl a)
  | .lam d b => .lam (.refl d) (.refl b)
  | .pi _ d b => .pi (.refl d) (.refl b)
  | .proj _ _ e => .proj (.refl e)
  | .asc t e => .asc (.refl t) (.refl e)

/-- Lists related place by place. -/
inductive All₂ {α : Type} (R : α → α → Prop) : List α → List α → Prop where
  /-- of no terms -/
  | nil : All₂ R [] []
  /-- of one term more -/
  | cons {a b as bs} : R a b → All₂ R as bs → All₂ R (a :: as) (b :: bs)

theorem All₂.snoc {α : Type} {R : α → α → Prop} {as bs : List α} {a b : α} (h : All₂ R as bs) (hab : R a b) : All₂ R (as ++ [a]) (bs ++ [b]) := by
  induction h with
  | nil => exact .cons hab .nil
  | cons h _ ih => exact .cons h ih

theorem All₂.get {α : Type} {R : α → α → Prop} {as bs : List α} (h : All₂ R as bs) : ∀ {i : Nat} {b : α}, bs[i]? = some b → ∃ a, as[i]? = some a ∧ R a b := by
  induction h with
  | nil => intro i b h; simp at h
  | cons h _ ih =>
    intro i b hb
    cases i with
    | zero => cases hb; exact ⟨_, rfl, h⟩
    | succ i => exact ih hb

theorem All₂.get' {α : Type} {R : α → α → Prop} {as bs : List α} (h : All₂ R as bs) : ∀ {i : Nat} {a : α}, as[i]? = some a → ∃ b, bs[i]? = some b ∧ R a b := by
  induction h with
  | nil => intro i b h; simp at h
  | cons h _ ih =>
    intro i b hb
    cases i with
    | zero => cases hb; exact ⟨_, rfl, h⟩
    | succ i => exact ih hb

/-- A constant that is no definition stays at the head. -/
theorem Par.headConst {e e' : Term} (h : Par T e e') : ∀ {c}, e.head = .const c → (∀ k, T.const c = some k → k.value = none) →
    e'.head = .const c ∧ All₂ (Par T) e.args e'.args := by
  induction h with
  | const n => intro c hc _; exact ⟨hc, .nil⟩
  | app _ ha ih _ => intro c hc hv; rw [Term.args_app, Term.args_app]; exact ⟨(ih hc hv).1, (ih hc hv).2.snoc ha⟩
  | beta => intro c hc _; cases hc
  | delta hk hv => intro c hc h; cases hc; rw [h _ hk] at hv; cases hv
  | field => intro c hc _; cases hc
  | _ => intro c hc _; cases hc

theorem Par.headFree {e e' : Term} (h : Par T e e') : ∀ {x}, e.head = .free x → e'.head = .free x := by
  induction h with
  | free i => intro x hx; exact hx
  | app _ _ ih _ => intro x hx; exact ih hx
  | _ => intro x hx; cases hx

/-- What is done to a term under binders, and passes through applications. -/
theorem spine_map {g : Term → Term} (happ : ∀ f a, g (.app f a) = .app (g f) (g a)) (hc : ∀ c, g (.const c) = .const c)
    {e : Term} {c : Nat} (h : e.head = .const c) : (g e).head = .const c ∧ (g e).args = e.args.map g := by
  induction e with
  | app f a hf _ =>
    rw [happ, Term.args_app, Term.args_app, (hf h).2]
    exact ⟨(hf h).1, by simp⟩
  | const n => cases h; rw [hc]; exact ⟨rfl, rfl⟩
  | _ => cases h

theorem Par.lift (hT : T.Sane) {t t' : Term} (h : Par T t t') : ∀ k, Par T (t.lift k) (t'.lift k) := by
  induction h with
  | var i => intro k; simp only [Term.lift]; split <;> exact .var _
  | app _ _ hf ha => intro k; exact .app (hf k) (ha k)
  | lam _ _ hf ha => intro k; exact .lam (hf k) (ha _)
  | pi _ _ hf ha => intro k; exact .pi (hf k) (ha _)
  | proj _ he => intro k; exact .proj (he k)
  | asc _ _ hf ha => intro k; exact .asc (hf k) (ha k)
  | @beta d b b' a a' _ _ hb ha => intro k; rw [lift_put b' a' 0 k (by omega)]; exact .beta (hb _) (ha k)
  | delta hk hv => intro k; rw [lift_closed _ k (Term.closed_mono (hT.value _ _ _ hk hv).1 (Nat.zero_le _))]; exact .delta hk hv
  | @field s i e e' c n v he hc hn hv ih =>
    intro k
    have hv' := fun x hx => hT.ctor c _ x hn hx
    have h1 := spine_map (g := fun t => Term.lift t k) (fun _ _ => rfl) (fun _ => rfl) hc
    have h2 := spine_map (g := fun t => Term.lift t k) (fun _ _ => rfl) (fun _ => rfl) (he.headConst hc hv').1
    exact .field (ih k) h1.1 hn (by rw [h2.2, List.getElem?_map, hv]; rfl)
  | level => intro k; exact .level
  | _ => intro k; exact .refl _

theorem Par.put (hT : T.Sane) {t t' : Term} (h : Par T t t') : ∀ {v v'} k, Par T v v' → Par T (t.put v k) (t'.put v' k) := by
  induction h with
  | var i => intro v v' k hv; simp only [Term.put]; split; · exact hv
             split <;> exact .var _
  | app _ _ hf ha => intro v v' k hv; exact .app (hf k hv) (ha k hv)
  | lam _ _ hf ha => intro v v' k hv; exact .lam (hf k hv) (ha _ (hv.lift hT 0))
  | pi _ _ hf ha => intro v v' k hv; exact .pi (hf k hv) (ha _ (hv.lift hT 0))
  | proj _ he => intro v v' k hv; exact .proj (he k hv)
  | asc _ _ hf ha => intro v v' k hv; exact .asc (hf k hv) (ha k hv)
  | @beta d b b' a a' _ _ hb ha =>
    intro v v' k hv
    rw [put_put b' a' v' 0 k (by omega)]
    exact .beta (hb _ (hv.lift hT 0)) (ha k hv)
  | delta hk hv => intro v v' k _; rw [put_closed (hT.value _ _ _ hk hv).1]; exact .delta hk hv
  | @field s i e e' c n x he hc hn hx ih =>
    intro v v' k hv
    have hv' := fun x hx => hT.ctor c _ x hn hx
    have h1 := spine_map (g := fun t => Term.put t v k) (fun _ _ => rfl) (fun _ => rfl) hc
    have h2 := spine_map (g := fun t => Term.put t v' k) (fun _ _ => rfl) (fun _ => rfl) (he.headConst hc hv').1
    exact .field (ih k hv) h1.1 hn (by rw [h2.2, List.getElem?_map, hx]; rfl)
  | level => intro v v' k _; exact .level
  | _ => intro v v' k _; exact .refl _

theorem Par.close (hT : T.Sane) (x : Nat) {t t' : Term} (h : Par T t t') : ∀ k, Par T (t.close x k) (t'.close x k) := by
  induction h with
  | var i => intro k; exact .refl _
  | free i => intro k; exact .refl _
  | app _ _ hf ha => intro k; exact .app (hf k) (ha k)
  | lam _ _ hf ha => intro k; exact .lam (hf k) (ha _)
  | pi _ _ hf ha => intro k; exact .pi (hf k) (ha _)
  | proj _ he => intro k; exact .proj (he k)
  | asc _ _ hf ha => intro k; exact .asc (hf k) (ha k)
  | @beta d b b' a a' _ _ hb ha => intro k; rw [close_put x b' a' 0 k (by omega)]; exact .beta (hb _) (ha k)
  | delta hk hv =>
    intro k
    have := hT.value _ _ _ hk hv
    rw [close_pure x _ k (Term.closed_mono this.1 (Nat.zero_le _)) this.2]; exact .delta hk hv
  | @field s i e e' c n v he hc hn hv ih =>
    intro k
    have hv' := fun x hx => hT.ctor c _ x hn hx
    have h1 := spine_map (g := fun t => Term.close x t k) (fun _ _ => rfl) (fun _ => rfl) hc
    have h2 := spine_map (g := fun t => Term.close x t k) (fun _ _ => rfl) (fun _ => rfl) (he.headConst hc hv').1
    exact .field (ih k) h1.1 hn (by rw [h2.2, List.getElem?_map, hv]; rfl)
  | level => intro k; exact .level
  | _ => intro k; exact .refl _

/-! ## Confluence -/

/-- The field `i` of a structure `s` that is written out, as `e` is; `d` is what `e`
unfolds to. -/
def fieldOf (T : Table) (s i : Nat) (e d : Term) : Option Term :=
  match e.head with
  | .const c => (T.ctor c).bind fun (s', n) => if s' = s then d.args[n + i]? else none
  | _ => none

/-- Every unfolding at once. -/
def dev (T : Table) : Term → Term
  | .const n => match (T.const n).bind (·.value) with
    | some v => v
    | none => .const n
  | .app (.lam _ b) a => (dev T b).put (dev T a) 0
  | .app .sort _ => .sort
  | .app f a => .app (dev T f) (dev T a)
  | .lam d b => .lam (dev T d) (dev T b)
  | .pi k d b => .pi k (dev T d) (dev T b)
  | .proj s i e => match fieldOf T s i e (dev T e) with
    | some v => v
    | none => .proj s i (dev T e)
  | .asc t e => .asc (dev T t) (dev T e)
  | t => t

theorem Par.dev (hT : T.Sane) {t t' : Term} (h : Par T t t') : Par T t' (dev T t) := by
  induction h with
  | const n =>
    unfold Completion.dev
    split
    · next v hv =>
      cases hk : T.const n with
      | none => rw [hk] at hv; cases hv
      | some k => rw [hk] at hv; exact .delta hk hv
    · exact .const n
  | @app f f' a a' hf ha ihf iha =>
    cases hf with
    | lam hd hb =>
      unfold Completion.dev
      unfold Completion.dev at ihf
      cases ihf with
      | lam _ hb' => exact .beta hb' iha
    | beta hb hc => unfold Completion.dev; exact .app ihf iha
    | sort => unfold Completion.dev; exact .level
    | _ => unfold Completion.dev; exact .app ihf iha
  | lam _ _ hd hb => exact .lam hd hb
  | pi _ _ hd hb => exact .pi hd hb
  | asc _ _ hd hb => exact .asc hd hb
  | @proj s i e e' he ih =>
    unfold Completion.dev
    split
    · next v hv =>
      unfold fieldOf at hv
      split at hv
      · next c hc =>
        cases hn : T.ctor c with
        | none => rw [hn] at hv; cases hv
        | some sn =>
          obtain ⟨s', n⟩ := sn
          rw [hn] at hv
          have hv : (if s' = s then _ else none) = some v := hv
          split at hv
          case isFalse => cases hv
          rename_i hs; subst hs
          exact .field ih (he.headConst hc fun x hx => hT.ctor c _ x hn hx).1 hn (by assumption)
      · cases hv
    · exact .proj ih
  | @beta d b b' a a' _ _ hb ha => unfold Completion.dev; exact hb.put hT 0 ha
  | delta hk hv =>
    unfold Completion.dev
    rw [hk]
    show Par T _ (match _ with | some v => v | none => _)
    simp only [Option.bind_some, hv]; exact .refl _
  | @field s i e e' c n v he hc hn hv ih =>
    have hv' := fun x hx => hT.ctor c _ x hn hx
    obtain ⟨h1, h2⟩ := he.headConst hc hv'
    obtain ⟨h3, h4⟩ := ih.headConst h1 hv'
    obtain ⟨w, hw, hvw⟩ := h4.get' hv
    unfold Completion.dev
    have : fieldOf T s i e (Completion.dev T e) = some w := by unfold fieldOf; rw [hc]; show (T.ctor c).bind _ = _; rw [hn]; show (if s = s then _ else none) = _; rw [ite_eq_left rfl]; exact hw
    rw [this]; exact hvw
  | _ => exact .refl _

/-- Unfolding, any number of times. -/
inductive Steps (T : Table) : Term → Term → Prop where
  /-- no step -/
  | refl {a} : Steps T a a
  /-- one step, and more -/
  | step {a b c} : Par T a b → Steps T b c → Steps T a c

theorem Steps.one {a b : Term} (h : Par T a b) : Steps T a b := .step h .refl

theorem Steps.trans {a b c : Term} (h : Steps T a b) (h' : Steps T b c) : Steps T a c := by
  induction h with
  | refl => exact h'
  | step h _ ih => exact .step h (ih h')

theorem strip (hT : T.Sane) {a b c : Term} (h : Par T a b) (h' : Steps T a c) : ∃ d, Steps T b d ∧ Par T c d := by
  induction h' generalizing b with
  | refl => exact ⟨b, .refl, h⟩
  | step h1 _ ih =>
    obtain ⟨d, h2, h3⟩ := ih (h1.dev hT)
    exact ⟨d, .step (h.dev hT) h2, h3⟩

/-- **Unfolding is confluent.** -/
theorem confluent (hT : T.Sane) {a b c : Term} (h : Steps T a b) (h' : Steps T a c) : ∃ d, Steps T b d ∧ Steps T c d := by
  induction h generalizing c with
  | refl => exact ⟨c, h', .refl⟩
  | step h _ ih =>
    obtain ⟨d, h1, h2⟩ := strip hT h h'
    obtain ⟨e, h3, h4⟩ := ih h1
    exact ⟨e, h3, .step h2 h4⟩

end Completion
