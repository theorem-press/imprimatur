/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Completion.Search
import Completion.Check

/-!
# The page determines the statement

`decode` finds what a formula says from the page and the tables, without the statement.
Here: any completion of the formula's reading that the rules allow has all of its
conversions, and is the same term unless it has more; and where `decode` finds none,
there is none.
-/

namespace Completion

variable {T : Table} {J : Equality T} {σ : Nat → Term}

/-- The term `t`, with the conversions `C`, completes the reading `e` at the type `τ`, if
one is given. -/
def Reads (J : Equality T) (σ : Nat → Term) (Γ : Scope) (e : Reading) (τ : Option Term) (t : Term) (C : List Site) : Prop :=
  ∃ s S C₁, Completes J σ Γ e [] s S C₁ ∧ match τ with
    | some τ => Converted J Γ [] τ convs s S C₁ t C
    | none => t = s ∧ C = C₁

/-- What is asked of a formula's scope and type: that they are closed, with no hole. -/
structure Plain (Γ : Scope) (τ : Option Term) : Prop where
  /-- the types in scope are closed, and have no hole -/
  scope : ∀ x t, (x, t) ∈ Γ → t.top = 0 ∧ t.closed = true
  /-- the formula's type has no hole -/
  type : ∀ t, τ = some t → t.top = 0

theorem no_holes {t : Term} (h : t.top = 0) : ∀ i ∈ t.holes [], False := fun i hi =>
  (t.holes_top [] i hi).elim (fun h => by cases h) fun h => by omega

theorem Plain.scoped {Γ : Scope} (h : ∀ x t, (x, t) ∈ Γ → t.top = 0 ∧ t.closed = true) (σ : Nat → Term) : Scoped J σ Γ Γ ∧ ∀ i ∈ Γ.holes, False := by
  induction Γ with
  | nil => exact ⟨.nil, fun _ h => by cases h⟩
  | cons p Γ ih =>
    obtain ⟨x, t⟩ := p
    have ht := h x t (List.mem_cons_self ..)
    have ih := ih fun x t h' => h x t (List.mem_cons_of_mem _ h')
    refine ⟨.cons (by rw [Term.sub_none ht.1]; exact J.refl _) ht.2 ih.1, fun i hi => ?_⟩
    exact (List.mem_append.mp hi).elim (no_holes ht.1 i) (ih.2 i)

theorem completions_ok (hT : T.Clean) {Γ : Scope} {e : Reading} {τ : Option Term} (hp : Plain Γ τ) {ws : List Way}
    (h : completions T Γ e τ = some ws) (hσ : Closed σ) {t : Term} {C : List Site} (hr : Reads J σ Γ e τ t C) :
    ∃ w ∈ ws, ∃ σ', Closed σ' ∧ Sat J σ' w.asg ∧ Among w.sites C ∧ (Among C w.sites → J.Eqv (w.term.sub σ') t) := by
  obtain ⟨s, S, C₁, hc, hr⟩ := hr
  have empty : Sat J σ {} := by intro i v hv; simp at hv
  have hΓ := fun σ => Plain.scoped (J := J) hp.scope σ
  unfold completions at h
  obtain ⟨vs, hvs, h⟩ := Option.bind_eq_some_iff.mp h
  cases τ with
  | none =>
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨w, hw, σ₁, c₁, _, cov⟩ := finds (J := J) hT e hvs hσ empty (hΓ σ).1
      (fun i hi => by change false = true at hi; cases hi) (fun i hi => Nat.lt_of_lt_of_le (mem_above (List.mem_append_left _ (List.mem_append_left _ hi))) (le_above ..))
      (fun i hi => ((hΓ σ).2 i hi).elim) (fun _ _ h => by cases h) trivial hc
    obtain ⟨w₂, m₂, σ₂, c₂, _, cov₂⟩ := prune_ok (keep := fun _ => false) c₁ hw cov
    have := cap_some h; subst this
    exact ⟨w₂, m₂, σ₂, c₂, cov₂.sat, cov₂.among, fun h => cov₂.term (.inr h)⟩
  | some τ =>
    have ht := hp.type τ rfl
    dsimp only at hr hvs h
    generalize hN : above 0 {} (e.holes ++ Γ.holes ++ τ.holes []) = N at hvs h
    have hw : ∃ σ₁, Closed σ₁ ∧ Below N σ σ₁ ∧ Wanted J σ₁ S (wants T Γ N {} τ) := by
      unfold wants; split
      · obtain ⟨x, hx, σ₁, c₁, b₁, _, t₁⟩ := sources_ok (J := J) hT (n := N) (fun i hi => ((hΓ σ).2 i hi).elim) hr hσ (hΓ σ).1 empty (Term.sub_none ht)
        exact ⟨σ₁, c₁, b₁, [], S, rfl, J.refl _, x, hx, t₁⟩
      · exact ⟨σ, hσ, .refl _ _, trivial⟩
    obtain ⟨σ₁, c₁, b₁, hW⟩ := hw
    have he : ∀ i ∈ e.holes, i < N := fun i hi => hN ▸ mem_above (List.mem_append_left _ (List.mem_append_left _ hi))
    have hbind : (some τ).bind (wants T Γ N {}) = wants T Γ N {} τ := rfl
    rw [hbind] at hvs h
    generalize wants T Γ N {} τ = want at hvs h hW
    generalize hH : Want.holes want ++ τ.holes [] = hs at hvs h
    obtain ⟨w, hw, σ₂, c₂, k₂, cov⟩ := finds (J := J) hT e hvs c₁ (by intro i v hv; simp at hv) (hΓ σ₁).1
      (fun i hi => mem_above (List.contains_iff_mem.mp hi)) (fun i hi => Nat.lt_of_lt_of_le (he i hi) (le_above ..))
      (fun i hi => ((hΓ σ).2 i hi).elim)
      (fun k ds e d hd i hi => by
        subst e; subst hH
        exact List.contains_iff_mem.mpr (List.mem_append_left _ (List.mem_flatMap.mpr ⟨d, hd, hi⟩)))
      hW (hc.congr fun i hi => b₁ i (he i hi))
    obtain ⟨v, mv, σ₃, c₃, _, s₃, a₃, t₃⟩ := fit_ok (J := J) (Δ := Γ) hT (Γ := Γ) (d := τ) (n := above N {} hs)
      (fun i hi => ((hΓ σ).2 i hi).elim) (fun i hi => (no_holes ht i hi).elim) hr False c₂ (hΓ σ₂).1 (Term.sub_none ht) cov.sat cov.type cov.among
      (fun h => cov.term (.inr (h.elim False.elim id)))
    -- the type is `τ`, whatever it was
    have cv : Covers J σ₃ false { v with type := v.type } t (v.type.sub σ₃) C := ⟨s₃, J.refl _, a₃, fun h => t₃ (.inr (h.elim (by intro h; cases h) id))⟩
    obtain ⟨w₂, m₂, σ₄, c₄, _, cov₂⟩ := prune_ok (keep := fun _ => false) c₃ (List.mem_flatMap.mpr ⟨w, hw, mv⟩) cv
    have := cap_some h; subst this
    exact ⟨w₂, m₂, σ₄, c₄, cov₂.sat, cov₂.among, fun h => cov₂.term (.inr h)⟩

/-- **A reading that is refused cannot be completed.** -/
theorem refused (hT : T.Clean) {Γ : Scope} {e : Reading} {τ : Option Term} (hp : Plain Γ τ) (h : completions T Γ e τ = some []) :
    ¬ ∃ σ t C, Closed σ ∧ Reads J σ Γ e τ t C := by
  rintro ⟨σ, t, C, hσ, hr⟩
  obtain ⟨w, hw, _⟩ := completions_ok hT hp h hσ hr
  cases hw

/-- **What the page says is the least that it could.** Any completion `t` of the reading
that the rules allow has every conversion of the one that `decode` finds; and if it has
no more, it is that one. The holes that are left in it are those for proofs. -/
theorem least (hT : T.Clean) {Γ : Scope} {e : Reading} {τ : Option Term} (hp : Plain Γ τ) {w : Way} (h : decode T Γ e τ = .ok w) :
    (fill w.asg depth w.term).open_ T = [] ∧
    ∀ σ t C, Closed σ → Reads J σ Γ e τ t C →
      Among w.sites C ∧ (Among C w.sites → ∃ σ', Closed σ' ∧ J.Eqv t ((fill w.asg depth w.term).sub σ')) := by
  unfold decode at h
  split at h
  · cases h
  · cases h
  · next v hv =>
    dsimp only at h
    split at h
    · cases h
    · next hl =>
      cases h
      refine ⟨by simpa using hl, fun σ t C hσ hr => ?_⟩
      obtain ⟨w', hw, σ', c, s, a, ht⟩ := completions_ok hT hp hv hσ hr
      have : w' = w := by simpa using hw
      subst this
      exact ⟨a, fun h => ⟨σ', c, J.trans (J.symm (ht h)) (fill_eqv s depth _)⟩⟩
  · cases h

theorem decode_error {Γ : Scope} {e : Reading} {τ : Option Term} {v : Verdict} (h : decode T Γ e τ = .error v) : v.isOne = false := by
  unfold decode at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h

/-- **The page determines the statement.** If the check passes, the statement `s` is what
the page says; that is found without `s`; and it is the least completion of the reading. -/
theorem determined (hT : T.Clean) {Γ : Scope} {e : Reading} {s : Term} {τ : Option Term} (hp : Plain Γ τ) (h : (check T Γ e s τ).isOne = true) :
    ∃ w, decode T Γ e τ = .ok w ∧ same T w.asg 10000 false w.term s = true ∧
    ∀ σ t C, Closed σ → Reads J σ Γ e τ t C →
      Among w.sites C ∧ (Among C w.sites → ∃ σ', Closed σ' ∧ J.Eqv t ((fill w.asg depth w.term).sub σ')) := by
  unfold check at h
  split at h
  · next v hv => rw [decode_error hv] at h; cases h
  · next w hw =>
    refine ⟨w, hw, ?_, (least hT hp hw).2⟩
    split at h
    · assumption
    · cases h

end Completion
