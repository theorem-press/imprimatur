/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Completion.Unify

/-!
# New holes, instances, and conversions
-/

namespace Completion

open Std (HashMap)

variable {T : Table} {J : Equality T} {σ : Nat → Term}

/-! ## Numbers over all holes -/

theorem le_foldl (hs : List Nat) : ∀ n, n ≤ hs.foldl (fun n i => max n (i + 1)) n ∧ ∀ i ∈ hs, i < hs.foldl (fun n i => max n (i + 1)) n := by
  induction hs with
  | nil => intro n; exact ⟨Nat.le_refl _, fun i h => by cases h⟩
  | cons j hs ih =>
    intro n
    have := ih (max n (j + 1))
    refine ⟨by simp only [List.foldl_cons]; omega, fun i hi => ?_⟩
    simp only [List.foldl_cons]
    cases hi with
    | head => omega
    | tail _ hi => exact this.2 i hi

theorem le_above (n : Nat) (asg : Asg) (hs : List Nat) : n ≤ above n asg hs := by
  have := (le_foldl hs (max n asg.bound)).1; unfold above; omega

theorem bound_above (n : Nat) (asg : Asg) (hs : List Nat) : asg.bound ≤ above n asg hs := by
  have := (le_foldl hs (max n asg.bound)).1; unfold above; omega

theorem mem_above {n : Nat} {asg : Asg} {hs : List Nat} {i : Nat} (h : i ∈ hs) : i < above n asg hs :=
  (le_foldl hs (max n asg.bound)).2 i h

theorem Term.holes_acc (t : Term) : ∀ acc i, i ∈ acc → i ∈ t.holes acc := by
  induction t with
  | hole j =>
    intro acc i hi; simp only [Term.holes]; split
    · exact hi
    · exact List.mem_append_left _ hi
  | app f a hf ha => intro acc i hi; exact ha _ _ (hf _ _ hi)
  | lam d b hd hb => intro acc i hi; exact hb _ _ (hd _ _ hi)
  | pi c d b hd hb => intro acc i hi; exact hb _ _ (hd _ _ hi)
  | proj s j e he => intro acc i hi; exact he _ _ hi
  | asc t e ht he => intro acc i hi; exact he _ _ (ht _ _ hi)
  | _ => intro acc i hi; exact hi

theorem Term.sub_holes {σ τ : Nat → Term} (t : Term) : ∀ acc, (∀ i ∈ t.holes acc, σ i = τ i) → t.sub σ = t.sub τ := by
  induction t with
  | hole j =>
    intro acc h
    refine h j ?_
    simp only [Term.holes]; split
    · next c => exact List.contains_iff_mem.mp c
    · simp
  | app f a hf ha =>
    intro acc h; simp only [Term.sub, Term.mapHoles] at *
    rw [hf acc fun i hi => h i (a.holes_acc _ i hi), ha _ h]
  | lam d b hd hb =>
    intro acc h; simp only [Term.sub, Term.mapHoles] at *
    rw [hd acc fun i hi => h i (b.holes_acc _ i hi), hb _ h]
  | pi c d b hd hb =>
    intro acc h; simp only [Term.sub, Term.mapHoles] at *
    rw [hd acc fun i hi => h i (b.holes_acc _ i hi), hb _ h]
  | proj s j e he => intro acc h; simp only [Term.sub, Term.mapHoles] at *; rw [he _ h]
  | asc t e ht he =>
    intro acc h; simp only [Term.sub, Term.mapHoles] at *
    rw [ht acc fun i hi => h i (e.holes_acc _ i hi), he _ h]
  | _ => intros; rfl

theorem Term.holes_top (t : Term) : ∀ acc i, i ∈ t.holes acc → i ∈ acc ∨ i < t.top := by
  induction t with
  | hole j =>
    intro acc i hi; simp only [Term.holes] at hi; split at hi
    · exact .inl hi
    · rcases List.mem_append.mp hi with h | h
      · exact .inl h
      · right; simp only [List.mem_singleton] at h; subst h; exact Nat.lt_succ_self _
  | app f a hf ha =>
    intro acc i hi; simp only [Term.top]
    rcases ha _ _ hi with h | h
    · rcases hf _ _ h with h | h
      · exact .inl h
      · exact .inr (by omega)
    · exact .inr (by omega)
  | lam d b hf ha =>
    intro acc i hi; simp only [Term.top]
    rcases ha _ _ hi with h | h
    · rcases hf _ _ h with h | h
      · exact .inl h
      · exact .inr (by omega)
    · exact .inr (by omega)
  | pi c d b hf ha =>
    intro acc i hi; simp only [Term.top]
    rcases ha _ _ hi with h | h
    · rcases hf _ _ h with h | h
      · exact .inl h
      · exact .inr (by omega)
    · exact .inr (by omega)
  | proj s j e he => intro acc i hi; exact he _ _ hi
  | asc t e hf ha =>
    intro acc i hi; simp only [Term.top]
    rcases ha _ _ hi with h | h
    · rcases hf _ _ h with h | h
      · exact .inl h
      · exact .inr (by omega)
    · exact .inr (by omega)
  | _ => intro acc i hi; exact .inl hi

/-- `σ'` is `σ` below `n`. -/
def Below (n : Nat) (σ σ' : Nat → Term) : Prop := ∀ i, i < n → σ' i = σ i

theorem Below.refl (n : Nat) (σ : Nat → Term) : Below n σ σ := fun _ _ => rfl

theorem Below.trans {n m : Nat} {σ σ' σ'' : Nat → Term} (h : Below n σ σ') (h' : Below m σ' σ'') (hm : n ≤ m) : Below n σ σ'' :=
  fun i hi => (h' i (by omega)).trans (h i hi)

theorem Below.mono {n m : Nat} {σ σ' : Nat → Term} (h : Below m σ σ') (hm : n ≤ m) : Below n σ σ' := fun i hi => h i (by omega)

theorem Below.sub {n : Nat} {σ σ' : Nat → Term} (h : Below n σ σ') {t : Term} (ht : ∀ i ∈ t.holes [], i < n) : t.sub σ' = t.sub σ :=
  Term.sub_holes t [] fun i hi => h i (ht i hi)

theorem Sat.below {Θ : Scope} {n : Nat} {σ σ' : Nat → Term} {asg : Asg} (hs : Sat J Θ σ asg) (h : Below n σ σ') (hn : asg.bound ≤ n) : Sat J Θ σ' asg := by
  intro i v hv
  have ok := asg.ok i v hv
  rw [h i (by omega), Term.sub_congr (σ := σ') (τ := σ) v fun j hj => h j (by omega)]
  exact hs i v hv

/-- `σ` with new values from `m` on. -/
def extend (σ : Nat → Term) (m : Nat) (ρ : Nat → Term) : Nat → Term := fun i => if i < m then σ i else ρ (i - m)

theorem extend_below (σ : Nat → Term) (m : Nat) (ρ : Nat → Term) : Below m σ (extend σ m ρ) := fun _ hi => ite_eq_left hi

theorem extend_new (σ : Nat → Term) (m : Nat) (ρ : Nat → Term) (j : Nat) : extend σ m ρ (m + j) = ρ j := by
  unfold extend; rw [ite_eq_right (by omega)]; congr 1; omega

theorem extend_closed {ρ : Nat → Term} (hσ : Closed σ) (m : Nat) (hρ : Closed ρ) : Closed (extend σ m ρ) := by
  intro i; unfold extend; split
  · exact hσ i
  · exact hρ _

/-! ## Instances -/

/-- The scope of the algorithm is that of the rules. -/
inductive Scoped (J : Equality T) (σ : Nat → Term) (Θ : Scope) : Scope → Scope → Prop where
  /-- nothing in scope -/
  | nil : Scoped J σ Θ [] []
  /-- one variable more, its types equal -/
  | cons {x t t' Γ Δ} : J.Eqv Θ (t.sub σ) t' → t'.closed = true → Scoped J σ Θ Γ Δ → Scoped J σ Θ ((x, t) :: Γ) ((x, t') :: Δ)

theorem Scoped.mem {Γ Δ Θ : Scope} (h : Scoped J σ Θ Γ Δ) {x : Nat} {t' : Term} (hx : (x, t') ∈ Δ) :
    ∃ t, (x, t) ∈ Γ ∧ J.Eqv Θ (t.sub σ) t' := by
  induction h with
  | nil => cases hx
  | cons e _ _ ih =>
    cases hx with
    | head => exact ⟨_, List.mem_cons_self .., e⟩
    | tail _ hx => obtain ⟨t, ht, e⟩ := ih hx; exact ⟨t, List.mem_cons_of_mem _ ht, e⟩

theorem Scoped.find {Γ Δ Θ : Scope} (h : Scoped J σ Θ Γ Δ) (x : Nat) :
    (Γ.find x = none ∧ Δ.find x = none) ∨ ∃ t t', Γ.find x = some t ∧ Δ.find x = some t' ∧ J.Eqv Θ (t.sub σ) t' ∧ t'.closed = true := by
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons y t t' Γ Δ e c _ ih =>
    unfold Scope.find at *
    simp only [List.lookup]
    cases hxy : x == y with
    | true => exact .inr ⟨t, t', rfl, rfl, e, c⟩
    | false => exact ih

theorem Scope.mem_holes {Γ : Scope} {x : Nat} {t : Term} (h : (x, t) ∈ Γ) {i : Nat} (hi : i ∈ t.holes []) : i ∈ Γ.holes := by
  induction Γ with
  | nil => cases h
  | cons p Γ ih =>
    show i ∈ p.2.holes [] ++ Scope.holes Γ
    cases h with
    | head => exact List.mem_append_left _ hi
    | tail _ h => exact List.mem_append_right _ (ih h)

theorem Scoped.congr {σ' : Nat → Term} {Γ Δ Θ : Scope} (h : Scoped J σ Θ Γ Δ) (hk : ∀ i ∈ Γ.holes, σ' i = σ i) : Scoped J σ' Θ Γ Δ := by
  induction h with
  | nil => exact .nil
  | cons e c _ ih =>
    refine .cons ?_ c (ih fun i hi => hk i (List.mem_append_right _ hi))
    rw [Term.sub_holes _ [] fun i hi => hk i (List.mem_append_left _ hi)]
    exact e

theorem apart_no {Θ : Scope} {a b : Term} (h : apart T a b = true) (hab : J.TEq Θ (a.sub σ) (b.sub σ)) : False := by
  unfold apart at h
  split at h
  · next ha hb =>
    have := J.clash hab (headOf_sub ha σ) (headOf_sub hb σ)
    rw [h] at this; cases this
  · cases h

theorem solve_ok (hT : T.Clean) (hσ : Closed σ) {Γ Δ Θ : Scope} (hΓ : Scoped J σ Θ Γ Δ) {n : Nat} {w : Way} (hw : Sat J Θ σ w.asg)
    {i : Nat} {d : Term} (h : Inst J Θ Δ (d.sub σ) (σ i)) :
    ∃ asg σ', { w with asg } ∈ solve T Γ n w i d ∧ Closed σ' ∧ Below (above n w.asg (i :: d.holes [] ++ w.holes)) σ σ' ∧ Sat J Θ σ' asg := by
  cases h with
  | scope x t' hx hq ht hu =>
    obtain ⟨t, hx, e⟩ := hΓ.mem hx
    obtain ⟨asg₁, e₁, s₁⟩ := (unify_ok hT hσ depth).1 true w.asg t d hw (J.resp (J.symm e) ht)
    obtain ⟨asg₂, e₂, s₂⟩ := (unify_ok hT hσ depth).1 false asg₁ (.hole i) (.free x) s₁ (J.symm hu)
    refine ⟨asg₂, σ, ?_, hσ, .refl _ _, s₂⟩
    unfold solve
    refine List.mem_append_left _ (List.mem_filterMap.mpr ⟨(x, t), hx, ?_⟩)
    dsimp only
    split
    · next ha =>
      exfalso
      rw [Bool.or_eq_true, decide_eq_true_eq] at ha
      rcases ha with ha | ha
      · omega
      have ed : J.Eqv Θ (d.sub σ) ((whnf T w.asg depth (fill w.asg depth d)).sub σ) :=
        J.next (fill_eqv hσ hw depth d (J.right (J.terms ht))) (whnf_eqv hT hσ hw depth _)
      exact apart_no ha (J.resp ed (J.tsymm (J.resp (J.symm e) ht)))
    · simp only [e₁, e₂, Option.bind_some, Option.map_some]
  | table g t ρ hg hρ hd hu =>
    let m := above n w.asg (i :: d.holes [] ++ w.holes)
    have hm : Below m σ (extend σ m ρ) := extend_below σ m ρ
    have hc : Closed (extend σ m ρ) := extend_closed hσ m hρ
    have hs : Sat J Θ (extend σ m ρ) w.asg := hw.below hm (bound_above ..)
    have up : ∀ t : Term, (t.mapHoles fun j => .hole (m + j)).sub (extend σ m ρ) = t.sub ρ := by
      intro t; rw [Term.sub_sub]
      exact Term.sub_congr t fun j _ => extend_new σ m ρ j
    have hd' : (d.sub (extend σ m ρ)) = d.sub σ := hm.sub fun j hj => mem_above (List.mem_append_left _ (List.mem_cons_of_mem _ hj))
    have hi : extend σ m ρ i = σ i := hm i (mem_above (List.mem_append_left _ (List.mem_cons_self ..)))
    have ed : J.Eqv Θ (d.sub σ) ((whnf T w.asg depth (fill w.asg depth d)).sub (extend σ m ρ)) := by
      rw [← hd']; exact J.next (fill_eqv hc hs depth d (by rw [hd']; exact J.left (J.terms hd))) (whnf_eqv hT hc hs depth _)
    have hg' : J.TEq Θ ((whnf T w.asg depth (fill w.asg depth d)).sub (extend σ m ρ)) ((g.mapHoles fun j => .hole (m + j)).sub (extend σ m ρ)) := by
      rw [up]; exact J.resp ed hd
    obtain ⟨asg₁, e₁, s₁⟩ := (unify_ok hT hc depth).1 true w.asg _ _ hs hg'
    obtain ⟨asg₂, e₂, s₂⟩ := (unify_ok hT hc depth).1 false asg₁ (.hole i) (t.mapHoles fun j => .hole (m + j)) s₁
      (show J.Eqv Θ (extend σ m ρ i) _ by rw [up, hi]; exact hu)
    refine ⟨asg₂, _, ?_, hc, hm, s₂⟩
    unfold solve
    refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨(g, t), hg, ?_⟩)
    dsimp only
    split
    · next ha =>
      exfalso
      have hgρ : J.TEq Θ ((whnf T w.asg depth (fill w.asg depth d)).sub (extend σ m ρ)) (g.sub ρ) := J.resp ed hd
      unfold apart at ha
      split at ha
      · next h1 h2 =>
        have := J.clash hgρ (headOf_sub h1 _) (headOf_sub h2 ρ)
        rw [ha] at this; cases this
      · cases ha
    · simp only [show above n w.asg (i :: d.holes [] ++ w.holes) = m from rfl, e₁, e₂, Option.bind_some, Option.map_some]

theorem settle_ok (hT : T.Clean) {Γ Δ Θ : Scope} {n : Nat} (hn : ∀ i ∈ Γ.holes, i < n) (gs : List (Nat × Term)) :
    ∀ {σ : Nat → Term} {w : Way}, Closed σ → Scoped J σ Θ Γ Δ → Sat J Θ σ w.asg → (∀ g ∈ gs, g.1 < n ∧ ∀ i ∈ g.2.holes [], i < n) →
    (∀ g ∈ gs, Inst J Θ Δ (g.2.sub σ) (σ g.1)) →
    ∃ asg σ', { w with asg } ∈ settle T Γ n gs w ∧ Closed σ' ∧ Below n σ σ' ∧ (∀ i ∈ w.holes, σ' i = σ i) ∧ Sat J Θ σ' asg := by
  induction gs with
  | nil => intro σ w hσ _ hw _ _; exact ⟨w.asg, σ, List.mem_singleton.mpr rfl, hσ, .refl _ _, fun _ _ => rfl, hw⟩
  | cons g gs ih =>
    intro σ w hσ hΓ hw hb hi
    obtain ⟨asg₁, σ₁, m₁, c₁, b₁, s₁⟩ := solve_ok hT hσ hΓ (n := n) hw (hi g (List.mem_cons_self ..))
    have bn : Below n σ σ₁ := b₁.mono (le_above ..)
    obtain ⟨asg₂, σ₂, m₂, c₂, b₂, k₂, s₂⟩ := ih (w := { w with asg := asg₁ }) c₁
      (hΓ.congr fun i hi => bn i (hn i hi)) s₁ (fun g hg => hb g (List.mem_cons_of_mem _ hg)) (fun g' hg => by
        have h := hi g' (List.mem_cons_of_mem _ hg)
        have hb := hb g' (List.mem_cons_of_mem _ hg)
        rw [bn.sub hb.2, bn _ hb.1]; exact h)
    refine ⟨asg₂, σ₂, List.mem_flatMap.mpr ⟨_, m₁, m₂⟩, c₂, bn.trans b₂ (Nat.le_refl _), fun i hi => ?_, s₂⟩
    rw [k₂ i hi]
    exact b₁ i (mem_above (List.mem_append_right _ hi))

end Completion
