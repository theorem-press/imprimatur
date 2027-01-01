/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Completion.Convert

/-!
# The search misses no way to complete a reading
-/

namespace Completion

open Std (HashMap)

variable {T : Table} {J : Equality T} {σ : Nat → Term} {Θ : Scope}

/-! ## Assignments, by the holes that they speak of -/

theorem mem_holes_map {l : List (Nat × Term)} {i : Nat} {v : Term} (h : (i, v) ∈ l) :
    i ∈ l.foldr (fun p acc => p.1 :: p.2.holes [] ++ acc) [] ∧ ∀ j ∈ v.holes [], j ∈ l.foldr (fun p acc => p.1 :: p.2.holes [] ++ acc) [] := by
  induction l with
  | nil => cases h
  | cons p l ih =>
    simp only [List.foldr_cons]
    cases h with
    | head => exact ⟨List.mem_append_left _ (List.mem_cons_self ..), fun j hj => List.mem_append_left _ (List.mem_cons_of_mem _ hj)⟩
    | tail _ h => exact ⟨List.mem_append_right _ (ih h).1, fun j hj => List.mem_append_right _ ((ih h).2 j hj)⟩

theorem Asg.mem_list {asg : Asg} {i : Nat} {v : Term} : (i, v) ∈ asg.map.toList ↔ asg.map[i]? = some v :=
  HashMap.mem_toList_iff_getElem?_eq_some

/-- Application, from the side that is typed. -/
theorem Equality.app_r (J : Equality T) {f f' a a' : Term} (hf : J.Eqv Θ f' f) (ha : J.Eqv Θ a' a) (w : J.Eqv Θ (.app f a) (.app f a)) :
    J.Eqv Θ (.app f' a') (.app f a) :=
  J.symm (J.app (J.symm hf) (J.symm ha) w)

theorem Sat.holes {σ' : Nat → Term} {asg : Asg} (h : Sat J Θ σ asg) (hk : ∀ i ∈ asg.holes, σ' i = σ i) : Sat J Θ σ' asg := by
  intro i v hv
  have := mem_holes_map (Asg.mem_list.mpr hv)
  rw [hk i this.1, Term.sub_holes (τ := σ) v [] fun j hj => hk j (this.2 j hj)]
  exact h i v hv

/-! ## Pruning -/

theorem fill_map (asg : Asg) (n : Nat) (t : Term) : fill asg (n + 1) t = t.mapHoles fun i => fill asg (n + 1) (.hole i) := by
  rfl

theorem fill_hole_none {asg : Asg} {i : Nat} (h : asg.map[i]? = none) (n : Nat) : fill asg n (.hole i) = .hole i := by
  cases n with
  | zero => rfl
  | succ n => simp [fill, Term.mapHoles, h]

theorem within_iff {a b : List Site} : within a b = true ↔ Among a b := by
  unfold within Among
  rw [List.all_eq_true]
  constructor
  · intro h s
    by_cases hs : s ∈ a
    · simpa using h s hs
    · rw [List.count_eq_zero_of_not_mem hs]; exact Nat.zero_le _
  · intro h s _; simpa using h s

theorem fill_closed {asg : Asg} : ∀ n (t : Term), t.closed = true → (fill asg n t).closed = true := by
  have key : ∀ (f : Nat → Term), (∀ i, (f i).closed = true) → ∀ (t : Term) k, t.closed k = true → (t.mapHoles f).closed k = true := by
    intro f hf t
    induction t with
    | hole i => intro k _; exact Term.closed_mono (hf i) (Nat.zero_le _)
    | app g a hg ha => intro k h; simp only [Term.closed, Term.mapHoles, Bool.and_eq_true] at *; exact ⟨hg k h.1, ha k h.2⟩
    | lam d b hg ha => intro k h; simp only [Term.closed, Term.mapHoles, Bool.and_eq_true] at *; exact ⟨hg k h.1, ha _ h.2⟩
    | pi c d b hg ha => intro k h; simp only [Term.closed, Term.mapHoles, Bool.and_eq_true] at *; exact ⟨hg k h.1, ha _ h.2⟩
    | proj s i e he => intro k h; simp only [Term.closed, Term.mapHoles] at *; exact he k h
    | asc t e hg ha => intro k h; simp only [Term.closed, Term.mapHoles, Bool.and_eq_true] at *; exact ⟨hg k h.1, ha k h.2⟩
    | _ => intro k h; exact h
  intro n
  induction n with
  | zero => intro t h; exact h
  | succ n ih =>
    intro t h
    unfold fill
    refine key _ (fun i => ?_) t 0 h
    split
    · next v hv => exact ih v (asg.ok i v hv).2.2
    · rfl

/-- **What it is for a way to cover a completion**: `σ` fills its holes so that it has the
completion's type, with no conversion that the completion has not; and if it has them
all, or if the term matters (`exact`), it is the completion. -/
structure Covers (J : Equality T) (Θ : Scope) (σ : Nat → Term) (exact : Bool) (w : Way) (t A : Term) (C : List Site) : Prop where
  /-- what the way has learnt holds -/
  sat : Sat J Θ σ w.asg
  /-- its type is the type -/
  type : J.Eqv Θ (w.type.sub σ) A
  /-- it makes no conversion that the completion does not -/
  among : Among w.sites C
  /-- its term is the term, where that matters -/
  term : exact = true ∨ Among C w.sites → J.Eqv Θ (w.term.sub σ) t

theorem beats_ok (hσ : Closed σ) {keep : Nat → Bool} (hall : ∀ i, keep i = true) {w v : Way} (h : w.beats true keep v = true)
    {t A : Term} {C : List Site} (hv : Covers J Θ σ true v t A C) : Covers J Θ σ true w t A C := by
  unfold Way.beats at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true, Prod.forall, hall,
    Bool.not_true, Bool.false_and, Bool.false_eq_true, or_false, false_or, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have h1 := within_iff.mp h1
  let g : Nat → Term := fun i => (fill w.asg depth (.hole i)).sub σ
  have same : ∀ i, fill w.asg depth (.hole i) = fill v.asg depth (.hole i) := by
    intro i
    cases hw : w.asg.map[i]? with
    | some x => exact h4 i x (Asg.mem_list.mpr hw)
    | none =>
      cases hv' : v.asg.map[i]? with
      | some x => exact h5 i x (Asg.mem_list.mpr hv')
      | none => rw [fill_hole_none hw, fill_hole_none hv']
  have hg : ∀ x : Term, (fill w.asg depth x).sub σ = x.sub g := by
    intro x; rw [show depth = 39 + 1 from rfl, fill_map, Term.sub_sub]; rfl
  -- what fills a hole is equal to the hole filled, if that is typed
  have back : ∀ i, J.Eqv Θ (g i) (g i) → J.Eqv Θ (σ i) (g i) := by
    intro i wi
    have e : g i = (fill v.asg depth (.hole i)).sub σ := by show (fill w.asg depth (.hole i)).sub σ = _; rw [same i]
    rw [e] at wi ⊢
    cases hv' : v.asg.map[i]? with
    | some y => exact fill_eqv hσ hv.sat depth (.hole i) (J.left (hv.sat i y hv'))
    | none => rw [fill_hole_none hv'] at wi ⊢; exact wi
  -- a term is equal to itself filled, if that is typed
  have wb : ∀ x : Term, J.Eqv Θ ((fill w.asg depth x).sub σ) ((fill w.asg depth x).sub σ) → J.Eqv Θ (x.sub σ) ((fill w.asg depth x).sub σ) := by
    intro x wx
    rw [hg] at wx ⊢
    exact J.symm (J.fills x (fun i hi => J.symm (back i (J.filler x (fun i _ => sub_closed hσ _ 0 (fill_closed depth (.hole i) rfl)) wx i hi))) wx)
  refine ⟨?_, ?_, fun s => Nat.le_trans (h1 s) (hv.among s), fun _ => ?_⟩
  · intro i x hx
    have hfill : fill w.asg depth (.hole i) = fill w.asg depth x := by
      unfold Asg.sound at h6
      simp only [List.all_eq_true, Prod.forall, beq_iff_eq] at h6
      exact h6 i x (Asg.mem_list.mpr hx)
    have gx : g i = (fill w.asg depth x).sub σ := by show (fill w.asg depth (.hole i)).sub σ = _; rw [hfill]
    have wg : J.Eqv Θ (g i) (g i) := by
      have e : g i = (fill v.asg depth (.hole i)).sub σ := by show (fill w.asg depth (.hole i)).sub σ = _; rw [same i]
      rw [e]
      cases hv' : v.asg.map[i]? with
      | some y => exact J.right (fill_eqv hσ hv.sat depth (.hole i) (J.left (hv.sat i y hv')))
      | none => exact absurd ((same i).trans (fill_hole_none hv' depth)) (h7 i x (Asg.mem_list.mpr hx))
    have e1 : J.Eqv Θ (x.sub σ) (g i) := by rw [gx] at wg ⊢; exact wb x wg
    exact J.trans (back i wg) (J.symm e1)
  · have e := fill_eqv hσ hv.sat depth v.type (J.left hv.type)
    rw [← h2] at e
    exact J.trans (wb w.type (J.right e)) (J.trans (J.symm e) hv.type)
  · have ht := hv.term (.inl rfl)
    have e := fill_eqv hσ hv.sat depth v.term (J.left ht)
    rw [← h3] at e
    exact J.trans (wb w.term (J.right e)) (J.trans (J.symm e) ht)

theorem pruneInto_ok (hσ : Closed σ) {keep : Nat → Bool} (hall : ∀ i, keep i = true) : ∀ (vs kept : List Way) {w : Way} {t A : Term} {C : List Site},
    w ∈ kept ∨ w ∈ vs → Covers J Θ σ true w t A C →
    ∃ w' ∈ pruneInto true keep kept vs, Covers J Θ σ true w' t A C
  | [], kept, w, t, A, C, hw, h => ⟨w, hw.elim id fun h => absurd h List.not_mem_nil, h⟩
  | v :: vs, kept, w, t, A, C, hw, h => by
    unfold pruneInto
    split
    · next hb =>
      rcases hw with hw | hw
      · exact pruneInto_ok hσ hall vs kept (.inl hw) h
      · cases hw with
        | head =>
          obtain ⟨x, hx, hb⟩ := List.any_eq_true.mp hb
          exact pruneInto_ok hσ hall vs kept (.inl hx) (beats_ok hσ hall hb h)
        | tail _ hw => exact pruneInto_ok hσ hall vs kept (.inr hw) h
    · refine pruneInto_ok hσ hall vs (kept ++ [v]) ?_ h
      rcases hw with hw | hw
      · exact .inl (List.mem_append_left _ hw)
      · cases hw with
        | head => exact .inl (List.mem_append_right _ (List.mem_singleton.mpr rfl))
        | tail _ hw => exact .inr hw

/-- Pruning loses no completion: a way is dropped only for one that is the same. The
filling of the holes is not changed. -/
theorem prune_ok (hσ : Closed σ) {exact : Bool} (hex : exact = true) {keep : Nat → Bool} (hall : ∀ i, keep i = true) {K : Nat → Prop} {ws : List Way} {w : Way} {t A : Term} {C : List Site}
    (hw : w ∈ ws) (h : Covers J Θ σ exact w t A C) :
    ∃ w' ∈ prune exact keep ws, ∃ σ', Closed σ' ∧ (∀ i, K i → σ' i = σ i) ∧ Covers J Θ σ' exact w' t A C := by
  subst hex
  unfold prune
  split
  · exact ⟨w, hw, σ, hσ, fun _ _ => rfl, h⟩
  · exact ⟨w, hw, σ, hσ, fun _ _ => rfl, h⟩
  · obtain ⟨w', m, c⟩ := pruneInto_ok hσ hall _ _ (.inr (List.mem_mergeSort.mpr hw)) h
    exact ⟨w', m, σ, hσ, fun _ _ => rfl, c⟩

theorem cap_some {ws ws' : List Way} (h : cap ws = some ws') : ws' = ws := by
  unfold cap at h; split at h <;> cases h; rfl

theorem mapM_some {α β : Type} {f : α → Option β} : ∀ {l : List α} {out : List β}, l.mapM f = some out → ∀ x ∈ l, ∃ y ∈ out, f x = some y := by
  intro l
  induction l with
  | nil => intro out _ x hx; cases hx
  | cons a l ih =>
    intro out h x hx
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some bs =>
        simp [ha, hl] at h; subst h
        cases hx with
        | head => exact ⟨b, List.mem_cons_self .., ha⟩
        | tail _ hx => obtain ⟨y, hy, e⟩ := ih hl x hx; exact ⟨y, List.mem_cons_of_mem _ hy, e⟩

/-! ## Completions -/

theorem Term.inst_unused (r u u' : Term) : ∀ k, r.uses k = false → r.inst u k = r.inst u' k := by
  induction r with
  | var i => intro k h; simp only [Term.uses, decide_eq_false_iff_not] at h; simp only [Term.inst, ite_eq_right h]
  | app f a hf ha => intro k h; simp only [Term.uses, Bool.or_eq_false_iff] at h; simp only [Term.inst, hf k h.1, ha k h.2]
  | lam d b hf ha => intro k h; simp only [Term.uses, Bool.or_eq_false_iff] at h; simp only [Term.inst, hf k h.1, ha _ h.2]
  | pi c d b hf ha => intro k h; simp only [Term.uses, Bool.or_eq_false_iff] at h; simp only [Term.inst, hf k h.1, ha _ h.2]
  | proj s i e he => intro k h; simp only [Term.uses] at h; simp only [Term.inst, he k h]
  | asc t e hf ha => intro k h; simp only [Term.uses, Bool.or_eq_false_iff] at h; simp only [Term.inst, hf k h.1, ha k h.2]
  | _ => intros; rfl

theorem Term.closed_close (x : Nat) (t : Term) : ∀ k, t.closed k = true → (t.close x k).closed (k + 1) = true := by
  induction t with
  | var i => intro k h; simp only [Term.closed, decide_eq_true_eq] at h; simp only [Term.close]; rw [ite_eq_right (by omega)]; simp only [Term.closed, decide_eq_true_eq]; omega
  | free i => intro k _; simp only [Term.close]; split <;> simp [Term.closed]
  | app f a hf ha => intro k h; simp only [Term.closed, Term.close, Bool.and_eq_true] at *; exact ⟨hf k h.1, ha k h.2⟩
  | lam d b hf ha => intro k h; simp only [Term.closed, Term.close, Bool.and_eq_true] at *; exact ⟨hf k h.1, ha _ h.2⟩
  | pi c d b hf ha => intro k h; simp only [Term.closed, Term.close, Bool.and_eq_true] at *; exact ⟨hf k h.1, ha _ h.2⟩
  | proj s i e he => intro k h; exact he k h
  | asc t e hf ha => intro k h; simp only [Term.closed, Term.close, Bool.and_eq_true] at *; exact ⟨hf k h.1, ha k h.2⟩
  | _ => intro k h; rfl

theorem apps_closed : ∀ (as : List Term) (f : Term), f.closed = true → (∀ a ∈ as, a.closed = true) → (f.apps as).closed = true
  | [], _, h, _ => h
  | a :: as, f, h, ha => apps_closed as (.app f a) (by simp only [Term.closed, Bool.and_eq_true]; exact ⟨h, ha a (List.mem_cons_self ..)⟩)
      fun b hb => ha b (List.mem_cons_of_mem _ hb)

theorem Converted.closed {Δ : Scope} {path : List Nat} {d : Term} {k : Nat} {t A : Term} {C : List Site} {u : Term} {D : List Site}
    (h : Converted J Θ Δ path d k t A C u D) : t.closed = true → u.closed = true := by
  induction h with
  | done => exact id
  | step c K us ds R q S _ _ _ hc _ _ _ _ _ _ _ ih => intro _; exact ih (apps_closed us _ rfl hc)

theorem Completes.closed (hσ : Closed σ) {Δ : Scope} {e : Reading} {path : List Nat} {t A : Term} {C : List Site}
    (h : Completes J Θ σ Δ e path t A C) : t.closed = true ∧ A.closed = true := by
  have both : ∀ {d b : Term}, d.closed = true → b.closed = true → ∀ x, (Term.lamOf x d b).closed = true ∧ (∀ k, (Term.piOf k x d b).closed = true) ∧ (∀ k, (Term.pi k d b).closed = true) := by
    intro d b hd hb x
    have := Term.closed_mono hb (Nat.zero_le 1)
    refine ⟨?_, fun k => ?_, fun k => ?_⟩ <;> simp only [Term.lamOf, Term.piOf, Term.closed, Bool.and_eq_true] <;> simp [hd, this]
  induction h with
  | free hA _ => exact ⟨rfl, hA⟩
  | const hA _ => exact ⟨rfl, hA⟩
  | sort => exact ⟨rfl, rfl⟩
  | num => exact ⟨rfl, rfl⟩
  | str => exact ⟨rfl, rfl⟩
  | gap hA => exact ⟨hσ _, hA⟩
  | hid k d r _ _ _ hr _ _ ih => exact ⟨by simp only [Term.closed, Bool.and_eq_true]; exact ⟨ih.1, hσ _⟩, hr⟩
  | app k d r _ _ _ hc _ _ hr _ ih ih' => exact ⟨by simp only [Term.closed, Bool.and_eq_true]; exact ⟨ih.1, hc.closed ih'.1⟩, hr⟩
  | @lam Γ x d b path t S C u B C₁ _ _ _ _ _ ih ih' =>
    exact ⟨(both ih.1 ih'.1 _).1, by simp only [Term.closed, Bool.and_eq_true]; exact ⟨ih.1, Term.closed_close x B 0 ih'.2⟩⟩
  | pi l _ _ _ _ _ hl _ ih ih' => exact ⟨(both ih.1 ih'.1 _).2.1 _, by simp only [Term.closed, Bool.and_eq_true]; exact ⟨trivial, hl⟩⟩
  | imp l _ _ _ _ hl _ ih ih' => exact ⟨(both ih.1 ih'.1 0).2.2 _, by simp only [Term.closed, Bool.and_eq_true]; exact ⟨trivial, hl⟩⟩
  | asc _ _ _ hc _ ih ih' => exact ⟨hc.closed ih'.1, ih.1⟩

theorem Completes.congr {τ : Nat → Term} {Δ : Scope} {e : Reading} {path : List Nat} {t A : Term} {C : List Site}
    (h : Completes J Θ σ Δ e path t A C) : (∀ i ∈ e.holes, τ i = σ i) → Completes J Θ τ Δ e path t A C := by
  induction h with
  | free hA h ty => intro _; exact .free hA h ty
  | const hA h ty => intro _; exact .const hA h ty
  | sort ty => intro _; exact .sort ty
  | num ty => intro _; exact .num ty
  | str ty => intro _; exact .str ty
  | gap hA ty => intro hi; rw [← hi _ (List.mem_singleton.mpr rfl)]; exact .gap hA (by rw [hi _ (List.mem_singleton.mpr rfl)]; exact ty)
  | hid k d r _ h1 h2 h3 h4 ty ih =>
    intro hi
    rw [← hi _ (List.mem_cons_self ..)] at *
    exact .hid k d r (ih fun i h => hi i (List.mem_cons_of_mem _ h)) h1 h2 h3 h4 ty
  | app k d r _ h1 _ h2 h3 h4 h5 ty ih ih' =>
    intro hi
    exact .app k d r (ih fun i h => hi i (List.mem_append_left _ h)) h1 (ih' fun i h => hi i (List.mem_append_right _ h)) h2 h3 h4 h5 ty
  | lam _ h1 _ tx ty ih ih' =>
    intro hi
    exact .lam (ih fun i h => hi i (List.mem_append_left _ h)) h1 (ih' fun i h => hi i (List.mem_append_right _ h)) tx ty
  | pi l _ h1 _ h2 tx hl ty ih ih' =>
    intro hi
    exact .pi l (ih fun i h => hi i (List.mem_append_left _ h)) h1 (ih' fun i h => hi i (List.mem_append_right _ h)) h2 tx hl ty
  | imp l _ h1 _ h2 hl ty ih ih' =>
    intro hi
    exact .imp l (ih fun i h => hi i (List.mem_append_left _ h)) h1 (ih' fun i h => hi i (List.mem_append_right _ h)) h2 hl ty
  | asc _ h1 _ h2 ty ih ih' =>
    intro hi
    exact .asc (ih fun i h => hi i (List.mem_append_left _ h)) h1 (ih' fun i h => hi i (List.mem_append_right _ h)) h2 ty

/-- What `takes` says of a function's type, where the rules see it as one. -/
theorem takes_ok (hT : T.Clean) (hσ : Closed σ) {n : Nat} {w : Way} (hs : Sat J Θ σ w.asg) {F : Term} (hF : J.Eqv Θ (w.type.sub σ) F)
    {k : Kind} {d r : Term} (h : J.TEq Θ F (.pi k d r)) :
    takes T n w = some none ∨ ∃ q e s, takes T n w = some (some (q, e, s)) ∧ J.TEq Θ F (.pi q (e.sub σ) (s.sub σ)) ∧ J.TEq Θ (.pi q (e.sub σ) (s.sub σ)) (.pi k d r) := by
  have hw := J.next (fill_eqv hσ hs depth w.type (J.left hF)) (whnf_eqv hT hσ hs depth (fill w.asg depth w.type))
  have hw := J.trans (J.symm hF) hw
  unfold takes
  split
  · next q e s he =>
    rw [he] at hw
    have h1 : J.TEq Θ (.pi q (e.sub σ) (s.sub σ)) (.pi k d r) := J.resp hw h
    refine .inr ⟨q, e, s, rfl, ?_, h1⟩
    have h2 : J.TEq Θ (.pi k d r) F := J.tsymm h
    have h3 : J.Eqv Θ (.pi k d r) (.pi q (e.sub σ) (s.sub σ)) := J.symm (J.terms h1)
    exact J.tsymm (J.resp h3 h2)
  · split
    · exact .inl rfl
    · exact .inl rfl
    · next x hno hk =>
      have := Head.eq_of_former (J.clash (J.resp hw h) (headOf_sub hk σ) (show headOf T (.pi k d r) = some .pi from rfl)) (by simp [Head.former])
      exact absurd this hno

/-! ## The search -/

/-- The search finds every completion of `e`: whatever `σ` fills the holes, some way that
is found covers it, once the holes that matter to nothing else are filled anew. -/
def Finds (J : Equality T) (Θ : Scope) (e : Reading) : Prop :=
  ∀ {exact : Bool} {Γ Δ : Scope} {kp keep : Nat → Bool} {n : Nat} {asg : Asg} {path : List Nat} {want : Want} {ws : List Way}
    {σ : Nat → Term} {t A : Term} {C : List Site},
    ways T e exact Γ kp n asg path want = some ws → exact = true → (∀ i, kp i = true) → Closed σ → Sat J Θ σ asg → Scoped J σ Θ Γ Δ →
    (∀ i, keep i = true → i < n) → (∀ i ∈ e.holes, i < n) → (∀ i ∈ Γ.holes, keep i = true) →
    (∀ k ds, want = some (k, ds) → ∀ d ∈ ds, ∀ i ∈ d.holes [], keep i = true) → Wanted J Θ σ A want →
    Completes J Θ σ Δ e path t A C →
    ∃ w ∈ ws, ∃ σ', Closed σ' ∧ (∀ i, keep i = true → σ' i = σ i) ∧ Covers J Θ σ' exact w t A C

/-- A way whose type is a new hole covers whatever its term is. -/
theorem fresh_type (hσ : Closed σ) {keep : Nat → Bool} {n : Nat} {asg : Asg} (hk : ∀ i, keep i = true → i < n) (hs : Sat J Θ σ asg)
    {exact : Bool} {x t A : Term} (hA : A.closed = true) (ty : J.Ty Θ t A) (hx : ∀ i ∈ x.holes [], i < max n asg.bound) (e : x.sub σ = t) :
    ∃ σ', Closed σ' ∧ (∀ i, keep i = true → σ' i = σ i) ∧
      Covers J Θ σ' exact { type := .hole (max n asg.bound), term := x, asg } t A [] := by
  have hb := extend_below σ (max n asg.bound) fun _ => A
  refine ⟨extend σ (max n asg.bound) fun _ => A, extend_closed hσ _ fun _ => hA, fun i hi => hb i (by have := hk i hi; omega),
    hs.below hb (by omega), ?_, .refl _, fun _ => ?_⟩
  · show J.Eqv Θ (extend σ (max n asg.bound) (fun _ => A) (max n asg.bound)) A
    rw [show extend σ (max n asg.bound) (fun _ => A) (max n asg.bound) = A from extend_new σ _ _ 0]; exact J.tyr ty
  · show J.Eqv Θ (x.sub _) t
    rw [hb.sub hx, e]; exact J.tyl ty

theorem contains_or {l : List Nat} {keep : Nat → Bool} {i : Nat} : (l.contains i || keep i) = true ↔ i ∈ l ∨ keep i = true := by
  simp only [Bool.or_eq_true, List.contains_iff_mem]

/-- A type that is a sort is not found to be anything else. -/
theorem sorted_ok (hT : T.Clean) (hσ : Closed σ) {asg : Asg} (hs : Sat J Θ σ asg) {B l : Term} (h : J.TEq Θ (B.sub σ) (.app .sort l)) :
    sorted T asg B = true := by
  have w := J.left (J.terms h)
  have e₁ := fill_eqv hσ hs depth B w
  have e₂ := whnf_eqv hT hσ hs depth (fill asg depth B) (J.right e₁)
  have h' : J.TEq Θ ((whnf T asg depth (fill asg depth B)).sub σ) (.app .sort l) := J.resp (J.trans e₁ e₂) h
  unfold sorted
  split
  · next hd hh =>
    have := Head.eq_of_former (J.clash h' (headOf_sub hh σ) (show headOf T (.app .sort l) = some .sort from rfl)) (by simp [Head.former])
    simp [this]
  · rfl

theorem domain_ok (hT : T.Clean) {d b : Reading} (hd : Finds J Θ d) {exact : Bool} {Γ Δ : Scope} {kp keep : Nat → Bool} {n : Nat}
    {asg : Asg} {path : List Nat} {ws : List Way} (h : ways.domain T d b exact Γ kp n asg path = some ws) (hex : exact = true) (hall : ∀ i, kp i = true) (hσ : Closed σ) (hs : Sat J Θ σ asg)
    (hΓ : Scoped J σ Θ Γ Δ) (hk : ∀ i, keep i = true → i < n) (hn : ∀ i ∈ d.holes, i < n) (hb : ∀ i ∈ b.holes, i < n)
    (hΓk : ∀ i ∈ Γ.holes, keep i = true) {t S : Term} {C : List Site} (hc : Completes J Θ σ Δ d (0 :: path) t S C) (hS : J.Sorted Θ S) :
    ∃ w ∈ ws, ∃ σ', Closed σ' ∧ (∀ i, keep i = true → σ' i = σ i) ∧ (∀ i ∈ b.holes, σ' i = σ i) ∧ Sat J Θ σ' w.asg ∧ Among w.sites C ∧
      (exact = true ∨ Among C w.sites → J.Eqv Θ (w.term.sub σ') t) := by
  unfold ways.domain at h
  obtain ⟨ds, hds, h⟩ := Option.bind_eq_some_iff.mp h
  injection h with h; subst h
  obtain ⟨w, hw, σ₁, c₁, k₁, cov⟩ := hd (keep := fun j => b.holes.contains j || keep j) hds hex (fun j => by simp [hall]) hσ hs hΓ
    (fun i hi => (contains_or.mp hi).elim (hb i) (hk i)) hn (fun i hi => contains_or.mpr (.inr (hΓk i hi)))
    (fun _ _ h => by cases h) trivial hc
  obtain ⟨l, hl⟩ := hS
  exact ⟨w, List.mem_filter.mpr ⟨hw, sorted_ok hT c₁ cov.sat (J.resp (J.symm cov.type) hl)⟩, σ₁, c₁,
    fun i hi => k₁ i (contains_or.mpr (.inr hi)), fun i hi => k₁ i (contains_or.mpr (.inl hi)), cov.sat, cov.among, cov.term⟩

/-- Putting a type and what stands under it together. -/
theorem under_terms {w v : Way} {C C₁ : List Site} {exact : Bool} (hw : Among w.sites C) (hv : Among v.sites C₁)
    (h : exact = true ∨ Among (C ++ C₁) (w.sites ++ v.sites)) : (exact = true ∨ Among C w.sites) ∧ (exact = true ∨ Among C₁ v.sites) :=
  ⟨h.imp id fun h => (Among.parts hw hv h).1, h.imp id fun h => (Among.parts hw hv h).2⟩

theorem Way.type_holes (w : Way) {i : Nat} (h : i ∈ w.type.holes []) : i ∈ w.holes := List.mem_append_left _ h
theorem Way.term_holes (w : Way) {i : Nat} (h : i ∈ w.term.holes []) : i ∈ w.holes := List.mem_append_right _ h

theorem finds_free (x : Nat) : Finds J Θ (.free x) := by
  intro exact Γ Δ kp keep n asg path want ws σ t A C h hex hall hσ hs hΓ hk _ _ _ _ hc
  cases hc with
  | free hA hx ty =>
    unfold ways at h
    rcases hΓ.find x with ⟨h1, _⟩ | ⟨a, a', h1, h2, e, _⟩
    · rw [h1] at h; cases h
      obtain ⟨σ', c, k, cov⟩ := fresh_type (J := J) (exact := exact) (x := .free x) hσ hk hs hA ty (fun i hi => by cases hi) rfl
      exact ⟨_, List.mem_singleton.mpr rfl, σ', c, k, cov⟩
    · rw [h1] at h; cases h
      refine ⟨_, List.mem_singleton.mpr rfl, σ, hσ, fun _ _ => rfl, hs, ?_, .refl _, fun _ => J.tyl ty⟩
      rw [← hx a' h2]; exact e

theorem finds_const (hT : T.Clean) (c : Nat) : Finds J Θ (.const c) := by
  intro exact Γ Δ kp keep n asg path want ws σ t A C h hex hall hσ hs hΓ hk _ _ _ _ hc
  cases hc with
  | const hA hx ty =>
    unfold ways at h
    cases hc : T.const c with
    | none =>
      rw [hc] at h; cases h
      obtain ⟨σ', c, k, cov⟩ := fresh_type (J := J) (exact := exact) (x := .const c) hσ hk hs hA ty (fun i hi => by cases hi) rfl
      exact ⟨_, List.mem_singleton.mpr rfl, σ', c, k, cov⟩
    | some K =>
      rw [hc] at h; cases h
      refine ⟨_, List.mem_singleton.mpr rfl, σ, hσ, fun _ _ => rfl, hs, ?_, .refl _, fun _ => J.tyl ty⟩
      show J.Eqv Θ (K.type.sub σ) A
      rw [Term.sub_none (hT.type c K hc).1, hx K hc]; exact J.tyr ty

theorem finds_gap (i : Nat) : Finds J Θ (.gap i) := by
  intro exact Γ Δ kp keep n asg path want ws σ t A C h hex hall hσ hs hΓ hk hn _ _ _ hc
  cases hc with
  | gap hA ty =>
    unfold ways at h; cases h
    obtain ⟨σ', c, k, cov⟩ := fresh_type (J := J) (exact := exact) (x := .hole i) hσ hk hs hA ty (fun j hj => by
      have : j = i := by simpa [Term.holes] using hj
      subst this
      have := hn j (List.mem_singleton.mpr rfl); omega) rfl
    exact ⟨_, List.mem_singleton.mpr rfl, σ', c, k, cov⟩

theorem want_under {want : Want} {k : Nat} {ds : List Term} (h : want.under = some (k, ds)) : ∃ j, want = some (j, ds) := by
  cases want with
  | none => cases h
  | some p => obtain ⟨j, es⟩ := p; injection h with h; injection h with _ h; exact ⟨j, by rw [h]⟩

theorem Wanted.under {want : Want} {F A : Term} {k : Kind} {d r u : Term} (h : Wanted J Θ σ A want) (hF : J.TEq Θ F (.pi k d r)) (hu : J.Ty Θ u d)
    (hc : u.closed = true) (e : A = r.inst u) : Wanted J Θ σ F want.under := by
  subst e
  cases want with
  | none => trivial
  | some p =>
    obtain ⟨j, ds⟩ := p
    obtain ⟨us, B, hl, hp, hd⟩ := h
    exact ⟨u :: us, B, by simp [hl], ⟨k, d, r, hF, hu, hc, hp⟩, hd⟩

theorem finds_hid (hT : T.Clean) {f : Reading} (hf : Finds J Θ f) (i : Nat) : Finds J Θ (.hid f i) := by
  intro exact Γ Δ kp keep n asg path want ws σ t A C h hex hall hσ hs hΓ hk hn hΓk hw hW hc
  cases hc with
  | @hid _ _ _ _ t F C k d r h1 h2 h3 h4 h5 h6 =>
    unfold ways at h
    obtain ⟨fs, hfs, h⟩ := Option.bind_eq_some_iff.mp h
    have hi : i < n := hn i (List.mem_cons_self ..)
    obtain ⟨w, hwm, σ₁, c₁, k₁, cov⟩ := hf (keep := fun j => decide (j = i) || keep j) hfs hex (fun j => by simp [hall]) hσ hs hΓ
      (fun j hj => by simp only [Bool.or_eq_true, decide_eq_true_eq] at hj; exact hj.elim (fun e => e ▸ hi) (hk j))
      (fun j hj => hn j (List.mem_cons_of_mem _ hj)) (fun j hj => by simp [hΓk j hj])
      (fun k ds e d hd j hj => by obtain ⟨_, e⟩ := want_under e; simp [hw _ ds e d hd j hj])
      (hW.under h2 h3 (hσ i) rfl) h1
    have k₁' : ∀ j, keep j = true → σ₁ j = σ j := fun j hj => k₁ j (by simp [hj])
    have ei : σ₁ i = σ i := k₁ i (by simp)
    -- the way that is found before pruning
    suffices ∃ w' ∈ (fs.flatMap fun w =>
        match takes T n w with
        | none => []
        | some (some (k, d, r)) =>
          let w := { w with type := r.inst (.hole i), term := .app w.term (.hole i) }
          match w.expect T (above n {} (i :: d.holes [])) want with
          | some w => if k = .inst then solve T Γ n w i d else [w]
          | none => []
        | some none => [{ w with type := .hole (above n w.asg w.holes), term := .app w.term (.hole i) }]),
        ∃ σ', Closed σ' ∧ (∀ i, keep i = true → σ' i = σ i) ∧ Covers J Θ σ' exact w' (.app t (σ i)) (r.inst (σ i)) C by
      obtain ⟨w', m', σ', c', k', cov'⟩ := this
      obtain ⟨w₂, m₂, σ₂, c₂, k₂, cov₂⟩ := prune_ok (keep := kp) (K := fun i => keep i = true) c' hex hall m' cov'
      have := cap_some h; subst this
      exact ⟨w₂, m₂, σ₂, c₂, fun j hj => (k₂ j hj).trans (k' j hj), cov₂⟩
    rcases takes_ok hT c₁ (n := n) cov.sat cov.type h2 with e | ⟨q, e, s, et, t1, t2⟩
    · let m := above n w.asg w.holes
      have hb := extend_below σ₁ m fun _ => r.inst (σ i)
      refine ⟨{ w with type := .hole m, term := .app w.term (.hole i) }, List.mem_flatMap.mpr ⟨w, hwm, by rw [e]; exact List.mem_singleton.mpr rfl⟩,
        extend σ₁ m fun _ => r.inst (σ i), extend_closed c₁ m fun _ => h4, fun j hj => ?_, cov.sat.below hb (bound_above ..), ?_, cov.among, fun ht => ?_⟩
      · rw [hb j (Nat.lt_of_lt_of_le (hk j hj) (le_above ..))]; exact k₁' j hj
      · show J.Eqv Θ (extend σ₁ m _ m) _
        rw [show extend σ₁ m (fun _ => r.inst (σ i)) m = r.inst (σ i) from extend_new σ₁ m _ 0]; exact J.tyr h6
      · show J.Eqv Θ (.app (w.term.sub _) (extend σ₁ m _ i)) _
        rw [hb.sub fun j hj => mem_above (w.term_holes hj), hb i (Nat.lt_of_lt_of_le hi (le_above ..)), ei]
        exact J.app_r (cov.term ht) (J.arg (J.tyl h6)) (J.tyl h6)
    · let w₁ : Way := { w with type := s.inst (.hole i), term := .app w.term (.hole i) }
      have ty : J.Eqv Θ (w₁.type.sub σ₁) (r.inst (σ i)) := by
        show J.Eqv Θ ((s.inst (.hole i)).sub σ₁) _
        rw [Term.sub_inst c₁]
        show J.Eqv Θ ((s.sub σ₁).inst (σ₁ i)) _
        rw [ei]; exact J.tinst t2 h3
      have hW₁ : Wanted J Θ σ₁ (r.inst (σ i)) want := by
        cases want with
        | none => trivial
        | some p =>
          obtain ⟨j, ds⟩ := p
          obtain ⟨us, B, hl, hp, d, hd, hB⟩ := hW
          refine ⟨us, B, hl, hp, d, hd, ?_⟩
          rw [Term.sub_holes (τ := σ) d [] fun j hj => k₁' j (hw _ ds rfl d hd j hj)]; exact hB
      obtain ⟨asg₂, σ₂, e₂, c₂, b₂, kw₂, s₂⟩ := Way.expect_ok (J := J) hT c₁ (n := above n {} (i :: e.holes [])) (w := w₁) cov.sat ty hW₁
      have bn₂ : ∀ j, j < n → σ₂ j = σ₁ j := fun j hj => b₂ j (Nat.lt_of_lt_of_le hj (le_above ..))
      have ei₂ : σ₂ i = σ i := by rw [bn₂ i hi, ei]
      -- what the way says is not changed by what is learnt
      have keepw : ∀ {asg' : Asg} {σ' : Nat → Term}, Sat J Θ σ' asg' → (∀ j ∈ w₁.holes, σ' j = σ₁ j) →
          Covers J Θ σ' exact { w₁ with asg := asg' } (.app t (σ i)) (r.inst (σ i)) C := by
        intro asg' σ' hs' hh
        refine ⟨hs', ?_, cov.among, fun ht => ?_⟩
        · show J.Eqv Θ (w₁.type.sub σ') _
          rw [Term.sub_holes (τ := σ₁) w₁.type [] fun j hj => hh j (w₁.type_holes hj)]; exact ty
        · show J.Eqv Θ (w₁.term.sub σ') _
          rw [Term.sub_holes (τ := σ₁) w₁.term [] fun j hj => hh j (w₁.term_holes hj)]
          show J.Eqv Θ (.app (w.term.sub σ₁) (σ₁ i)) _
          rw [ei]; exact J.app_r (cov.term ht) (J.arg (J.tyl h6)) (J.tyl h6)
      by_cases hq : q = .inst
      · subst hq
        have hin : Inst J Θ Δ (e.sub σ₂) (σ₂ i) := by
          rw [ei₂, b₂.sub fun j hj => mem_above (List.mem_cons_of_mem _ hj)]; exact h5 _ _ t1
        obtain ⟨asg₃, σ₃, m₃, c₃, b₃, s₃⟩ := solve_ok (J := J) hT c₂ (n := n)
          (hΓ.congr fun j hj => by rw [bn₂ j (hk j (hΓk j hj)), k₁' j (hΓk j hj)]) (w := { w₁ with asg := asg₂ }) s₂ hin
        refine ⟨{ w₁ with asg := asg₃ }, List.mem_flatMap.mpr ⟨w, hwm, ?_⟩, σ₃, c₃, fun j hj => ?_, keepw s₃ fun j hj => ?_⟩
        · rw [et]; show _ ∈ (match w₁.expect T _ want with | some w => _ | none => _)
          rw [e₂]; exact m₃
        · rw [b₃ j (Nat.lt_of_lt_of_le (hk j hj) (le_above ..)), bn₂ j (hk j hj)]; exact k₁' j hj
        · rw [b₃ j (mem_above (List.mem_append_right _ hj)), kw₂ j hj]
      · refine ⟨{ w₁ with asg := asg₂ }, List.mem_flatMap.mpr ⟨w, hwm, ?_⟩, σ₂, c₂, fun j hj => ?_, keepw s₂ kw₂⟩
        · rw [et]; show _ ∈ (match w₁.expect T _ want with | some w => _ | none => _)
          rw [e₂]; show _ ∈ (if q = .inst then _ else _)
          rw [ite_eq_right hq]; exact List.mem_singleton.mpr rfl
        · rw [bn₂ j (hk j hj)]; exact k₁' j hj

/-- What is wanted of an argument holds of it. -/
theorem aim_ok (hT : T.Clean) {Γ Δ : Scope} {n m : Nat} {fs : List Way} {w : Way} {path : List Nat}
    (hΓm : ∀ i ∈ Γ.holes, i < m) (_hwm : ∀ i ∈ w.asg.holes ++ w.holes, i < m) {σ₁ : Nat → Term} (c₁ : Closed σ₁) (hΓ : Scoped J σ₁ Θ Γ Δ)
    (hw : w ∈ fs) (hs : Sat J Θ σ₁ w.asg) {F : Term} (hF : J.Eqv Θ (w.type.sub σ₁) F) {k : Kind} {d r : Term} (h2 : J.TEq Θ F (.pi k d r))
    {s S : Term} {C : List Site} {u : Term} {C₂ : List Site} {c : Nat} (hc : Converted J Θ Δ path d c s S C u C₂) :
    ∃ σ₂, Closed σ₂ ∧ Below m σ₁ σ₂ ∧ Wanted J Θ σ₂ S (aims T Γ c m (fs.map fun w => (w, takes T n w))) := by
  unfold aims
  split
  · next w' q e x heq =>
    cases fs with
    | nil => cases hw
    | cons v fs =>
      cases fs with
      | cons _ _ => simp at heq
      | nil =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at heq
        have hv : w = v := by simpa using hw
        subst hv
        obtain ⟨rfl, et⟩ := heq
        rcases takes_ok hT c₁ (n := n) hs hF h2 with e' | ⟨q', e', s', et', _, t2⟩
        · rw [e'] at et; cases et
        · rw [et'] at et; cases et
          unfold wants
          split
          · obtain ⟨x, hx, σ₂, c₂, b₂, _, t⟩ := sources_ok (J := J) hT (n := m) hΓm (hc.target (J.symm (J.dom (J.terms t2)))) c₁ hΓ hs rfl
            exact ⟨σ₂, c₂, b₂, [], S, rfl, J.left (J.terms t), x, hx, t⟩
          · exact ⟨σ₁, c₁, .refl _ _, trivial⟩
  · exact ⟨σ₁, c₁, .refl _ _, trivial⟩

theorem mem_mine {asg : Asg} {Γ : Scope} {fs : List Way} {w : Way} (hw : w ∈ fs) :
    (∀ i ∈ asg.holes, i ∈ asg.holes ++ Γ.holes ++ fs.flatMap fun w => w.asg.holes ++ w.holes) ∧
    (∀ i ∈ Γ.holes, i ∈ asg.holes ++ Γ.holes ++ fs.flatMap fun w => w.asg.holes ++ w.holes) ∧
    (∀ i ∈ w.asg.holes ++ w.holes, i ∈ asg.holes ++ Γ.holes ++ fs.flatMap fun w => w.asg.holes ++ w.holes) :=
  ⟨fun _ h => List.mem_append_left _ (List.mem_append_left _ h), fun _ h => List.mem_append_left _ (List.mem_append_right _ h),
    fun _ h => List.mem_append_right _ (List.mem_flatMap.mpr ⟨w, hw, h⟩)⟩

theorem finds_app (hT : T.Clean) {f a : Reading} (hf : Finds J Θ f) (ha : Finds J Θ a) : Finds J Θ (.app f a) := by
  intro exact Γ Δ kp keep n asg path want ws σ t A C h hex hall hσ hs hΓ hk hn hΓk hw hW hc
  cases hc with
  | @app _ _ _ _ t F C s S C₁ u C₂ k d r h1 h2 h3 h4 h5 h6 h7 h8 =>
    unfold ways at h
    obtain ⟨all, hfs, h⟩ := Option.bind_eq_some_iff.mp h
    have hcu : u.closed = true := h4.closed (h3.closed hσ).1
    have hna : ∀ i ∈ a.holes, i < n := fun i hi => hn i (List.mem_append_right _ hi)
    have hnasg : ∀ i ∈ asg.holes, i < max n asg.bound := by
      intro i hi
      have : ∀ (l : List (Nat × Term)), (∀ p ∈ l, p.1 < asg.bound ∧ p.2.top ≤ asg.bound) →
          i ∈ l.foldr (fun p acc => p.1 :: p.2.holes [] ++ acc) [] → i < asg.bound := by
        intro l
        induction l with
        | nil => intro _ h; cases h
        | cons p l ih =>
          intro hl h
          have hp := hl p (List.mem_cons_self ..)
          simp only [List.foldr_cons] at h
          rcases List.mem_append.mp h with h | h
          · cases h with
            | head => exact hp.1
            | tail _ h =>
              rcases p.2.holes_top [] i h with h | h
              · cases h
              · omega
          · exact ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)) h
      have := this asg.map.toList (fun p hp => by
        have := asg.ok p.1 p.2 (Asg.mem_list.mp hp); exact ⟨this.1, this.2.1⟩) hi
      omega
    obtain ⟨w, hwm, σ₁, c₁, k₁, cov⟩ := hf (keep := fun j => (a.holes ++ asg.holes).contains j || keep j) hfs hex (fun j => by simp [hall]) hσ hs hΓ
      (fun j hj => (contains_or.mp hj).elim (fun h => (List.mem_append.mp h).elim (fun h => by have := hna j h; omega) (hnasg j)) fun h => by have := hk j h; omega)
      (fun j hj => by have := hn j (List.mem_append_left _ hj); omega)
      (fun j hj => contains_or.mpr (.inr (hΓk j hj)))
      (fun k ds e d hd j hj => by obtain ⟨_, e⟩ := want_under e; exact contains_or.mpr (.inr (hw _ ds e d hd j hj)))
      (hW.under h2 h5 hcu rfl) h1
    have k₁' : ∀ j, keep j = true → σ₁ j = σ j := fun j hj => k₁ j (contains_or.mpr (.inr hj))
    have ka : ∀ j ∈ a.holes, σ₁ j = σ j := fun j hj => k₁ j (contains_or.mpr (.inl (List.mem_append_left _ hj)))
    have hs₁ : Sat J Θ σ₁ asg := hs.holes fun j hj => k₁ j (contains_or.mpr (.inl (List.mem_append_right _ hj)))
    have hΓ₁ : Scoped J σ₁ Θ Γ Δ := hΓ.congr fun j hj => k₁' j (hΓk j hj)
    obtain ⟨outs, ho, hend⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨fs, hg, hwg⟩ : ∃ g ∈ (if a.hasLam || all.isEmpty then all.map ([·]) else [all]), w ∈ g := by
      split
      · exact ⟨[w], List.mem_map.mpr ⟨w, hwm, rfl⟩, List.mem_singleton.mpr rfl⟩
      · exact ⟨all, List.mem_singleton.mpr rfl, hwm⟩
    obtain ⟨out, hout, hcap⟩ := mapM_some ho fs hg
    clear h hwm
    have h := hcap
    clear hcap
    have hwm := hwg
    dsimp only at h
    obtain ⟨mine₁, mine₂, mine₃⟩ := mem_mine (asg := asg) (Γ := Γ) hwm
    generalize hmine : (asg.holes ++ Γ.holes ++ fs.flatMap fun w => w.asg.holes ++ w.holes) = mine at h mine₁ mine₂ mine₃
    have hlt : ∀ i ∈ mine, i < above n asg mine := fun i hi => mem_above hi
    obtain ⟨σ₂, c₂, b₂, hwant⟩ := aim_ok (J := J) hT (n := n) (fun i hi => hlt i (mine₂ i hi)) (fun i hi => hlt i (mine₃ i hi)) c₁ hΓ₁ hwm cov.sat cov.type h2 h4
    generalize aims T Γ (allow T f) (above n asg mine) (fs.map fun w => (w, takes T n w)) = aim at h hwant
    generalize hmine' : aim.holes ++ mine = mine' at h
    have sub' : ∀ i ∈ mine, i ∈ mine' := fun i hi => hmine' ▸ List.mem_append_right _ hi
    have aim' : ∀ k ds, aim = some (k, ds) → ∀ d ∈ ds, ∀ i ∈ d.holes [], i ∈ mine' := by
      intro k ds e d hd i hi; subst hmine'; subst e
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨d, hd, hi⟩)
    generalize hx : (exact || (fs.map fun w => (w, takes T n w)).any fun p => depends p.2) = exact' at h
    obtain ⟨as, has, h⟩ := Option.bind_eq_some_iff.mp h
    injection h with h
    have ltn : ∀ i, i < n → i < above (above n asg mine) {} mine' := fun i hi => Nat.lt_of_lt_of_le hi (Nat.le_trans (le_above ..) (le_above ..))
    have hs₂ : Sat J Θ σ₂ asg := hs₁.below b₂ (bound_above ..)
    have e₂ : ∀ j, j < n → σ₂ j = σ₁ j := fun j hj => b₂ j (Nat.lt_of_lt_of_le hj (le_above ..))
    obtain ⟨v, hvm, σ₃, c₃, k₃, cov₃⟩ := ha (keep := fun j => mine'.contains j || keep j) has (by rw [← hx, hex]; rfl) (fun j => by simp [hall]) c₂ hs₂ (hΓ₁.congr fun j hj => e₂ j (hk j (hΓk j hj)))
      (fun j hj => (contains_or.mp hj).elim (fun h => mem_above h) fun h => ltn j (hk j h)) (fun j hj => ltn j (hna j hj))
      (fun j hj => contains_or.mpr (.inr (hΓk j hj))) (fun k ds e d hd j hj => contains_or.mpr (.inl (aim' k ds e d hd j hj))) hwant
      (h3.congr fun j hj => by rw [e₂ j (hna j hj), ka j hj])
    have km : ∀ j ∈ mine, σ₃ j = σ₁ j := fun j hj => by
      rw [k₃ j (contains_or.mpr (.inl (sub' j hj))), b₂ j (hlt j hj)]
    have kk : ∀ j, keep j = true → σ₃ j = σ j := fun j hj => by
      rw [k₃ j (contains_or.mpr (.inr hj)), e₂ j (hk j hj), k₁' j hj]
    -- the function's way still holds
    have sw : Sat J Θ σ₃ w.asg := cov.sat.holes fun j hj => km j (mine₃ j (List.mem_append_left _ hj))
    have tw : w.type.sub σ₃ = w.type.sub σ₁ := Term.sub_holes _ [] fun j hj => km j (mine₃ j (List.mem_append_right _ (w.type_holes hj)))
    have ew : w.term.sub σ₃ = w.term.sub σ₁ := Term.sub_holes _ [] fun j hj => km j (mine₃ j (List.mem_append_right _ (w.term_holes hj)))
    obtain ⟨both, eb, sb⟩ := merge_ok (J := J) hT c₃ v.asg.map.toList sw fun p hp => cov₃.sat p.1 p.2 (Asg.mem_list.mp hp)
    suffices ∃ w' ∈ (fs.map fun w => (w, takes T n w)).flatMap fun p => as.flatMap (apply T Γ (allow T f) path (above (above n asg mine) {} mine') p.1 p.2),
        ∃ σ', Closed σ' ∧ (∀ i, keep i = true → σ' i = σ i) ∧ Covers J Θ σ' exact w' (.app t u) (r.inst u) (C ++ C₂) by
      obtain ⟨w', m', σ', c', k', cov'⟩ := this
      obtain ⟨w₂, m₂, σ₂, c₂, k₂, cov₂⟩ := prune_ok (keep := kp) (K := fun i => keep i = true) c' hex hall (List.mem_flatten.mpr ⟨_, hout, h ▸ m'⟩) cov'
      have := cap_some hend; subst this
      exact ⟨w₂, m₂, σ₂, c₂, fun j hj => (k₂ j hj).trans (k' j hj), cov₂⟩
    generalize hM : above (above n asg mine) {} mine' = M at ltn ⊢
    have hexact : exact = true → exact' = true := by intro h; rw [← hx, h]; rfl
    -- the rest is the same whether or not the function's type is known
    have finish : ∀ (e s' : Term) (K : Nat) (σ₄ : Nat → Term), Closed σ₄ → (∀ i, i < n → σ₄ i = σ₃ i) → Sat J Θ σ₄ both →
        v.type.sub σ₄ = v.type.sub σ₃ → v.term.sub σ₄ = v.term.sub σ₃ → w.term.sub σ₄ = w.term.sub σ₃ → n ≤ K →
        (∀ i ∈ e.holes [], i < K) → (∀ i ∈ s'.holes [], i < K) → (∀ i ∈ w.term.holes [], i < K) →
        J.Eqv Θ d (e.sub σ₄) →
        (∀ (x : Term) (σ₅ : Nat → Term), Closed σ₅ → s'.sub σ₅ = s'.sub σ₄ → (exact' = true → J.Eqv Θ (x.sub σ₅) u) → J.Eqv Θ ((s'.inst x).sub σ₅) (r.inst u)) →
        ∃ v' ∈ fit T Γ (3 :: path) e K (allow T f) { v with asg := both }, ∃ σ', Closed σ' ∧ (∀ i, keep i = true → σ' i = σ i) ∧
          Covers J Θ σ' exact { type := s'.inst v'.term, term := .app w.term v'.term, asg := v'.asg, sites := w.sites ++ v'.sites } (.app t u) (r.inst u) (C ++ C₂) := by
      intro e s' K σ₄ c₄ k₄ s₄ q1 q2 q3 hK he hs' hwK hd ht'
      obtain ⟨v', mv, σ₅, c₅, b₅, s₅, a₅, t₅, _⟩ := fit_ok (J := J) (Δ := Δ) hT (Γ := Γ) (fun i hi => Nat.lt_of_lt_of_le (hk i (hΓk i hi)) hK) he
        (h4.target hd) (exact' = true) (w := { v with asg := both }) c₄
        (hΓ.congr fun j hj => by rw [k₄ j (hk j (hΓk j hj)), kk j (hΓk j hj)]) rfl s₄
        (show J.Eqv Θ (v.type.sub σ₄) S by rw [q1]; exact cov₃.type) cov₃.among
        (fun h => show J.Eqv Θ (v.term.sub σ₄) s by rw [q2]; exact cov₃.term h)
      refine ⟨v', mv, σ₅, c₅, fun i hi => ?_, s₅, ht' v'.term σ₅ c₅ (b₅.sub hs') fun h => t₅ (.inl h), Among.append cov.among a₅, fun h => ?_⟩
      · have := hk i hi
        rw [b₅ i (by omega), k₄ i this, kk i hi]
      · obtain ⟨p1, p2⟩ := under_terms cov.among a₅ h
        refine J.app_r ?_ (t₅ (p2.imp hexact id)) (J.tyl h8)
        show J.Eqv Θ (w.term.sub σ₅) t
        rw [b₅.sub hwK, q3, ew]; exact cov.term p1
    rcases takes_ok hT c₃ (n := n) sw (tw ▸ cov.type) h2 with e | ⟨q, e, s', et, t1, t2⟩
    · let K := above M both (w.holes ++ v.holes)
      let ρ : Nat → Term := fun j => if j = 0 then d else r.inst u
      have hρ : Closed ρ := by intro j; show (if j = 0 then d else r.inst u).closed = true; split; exact h6; exact h7
      have hb := extend_below σ₃ K ρ
      have hlt : ∀ i ∈ w.holes ++ v.holes, i < K := fun i hi => mem_above hi
      have hnK : n ≤ K := Nat.le_trans (by rw [← hM]; exact Nat.le_trans (le_above ..) (le_above ..)) (le_above ..)
      have e0 : extend σ₃ K ρ K = d := extend_new σ₃ K ρ 0
      have e1 : extend σ₃ K ρ (K + 1) = r.inst u := extend_new σ₃ K ρ 1
      obtain ⟨v', mv, σ', c', k', cov'⟩ := finish (.hole K) (.hole (K + 1)) (K + 2) _ (extend_closed c₃ K hρ) (fun i hi => hb i (by omega)) (sb.below hb (bound_above ..))
        (hb.sub fun i hi => hlt i (List.mem_append_right _ (v.type_holes hi))) (hb.sub fun i hi => hlt i (List.mem_append_right _ (v.term_holes hi)))
        (hb.sub fun i hi => hlt i (List.mem_append_left _ (w.term_holes hi))) (by omega)
        (fun i hi => by have : i = K := by simpa [Term.holes] using hi
                        omega)
        (fun i hi => by have : i = K + 1 := by simpa [Term.holes] using hi
                        omega)
        (fun i hi => by have := hlt i (List.mem_append_left _ (w.term_holes hi)); omega)
        (show J.Eqv Θ d (extend σ₃ K ρ K) by rw [e0]; exact J.tyr h5)
        (fun x σ₅ _ hh _ => by
          show J.Eqv Θ ((Term.hole (K + 1)).sub σ₅) _
          rw [hh]; show J.Eqv Θ (extend σ₃ K ρ (K + 1)) _; rw [e1]; exact J.tyr h8)
      refine ⟨_, List.mem_flatMap.mpr ⟨(w, takes T n w), List.mem_map.mpr ⟨w, hwm, rfl⟩, List.mem_flatMap.mpr ⟨v, hvm, ?_⟩⟩, σ', c', k', cov'⟩
      dsimp only
      unfold apply
      rw [e, eb]
      exact List.mem_map.mpr ⟨v', mv, rfl⟩
    · let K := above M both (w.holes ++ v.holes ++ (e.holes [] ++ s'.holes []))
      have hlt : ∀ i ∈ w.holes ++ v.holes ++ (e.holes [] ++ s'.holes []), i < K := fun i hi => mem_above hi
      have hnK : n ≤ K := Nat.le_trans (by rw [← hM]; exact Nat.le_trans (le_above ..) (le_above ..)) (le_above ..)
      obtain ⟨v', mv, σ', c', k', cov'⟩ := finish e s' (K + 2) σ₃ c₃ (fun _ _ => rfl) sb rfl rfl rfl (by omega)
        (fun i hi => by have := hlt i (List.mem_append_right _ (List.mem_append_left _ hi)); omega)
        (fun i hi => by have := hlt i (List.mem_append_right _ (List.mem_append_right _ hi)); omega)
        (fun i hi => by have := hlt i (List.mem_append_left _ (List.mem_append_left _ (w.term_holes hi))); omega)
        (J.symm (J.dom (J.terms t2)))
        (fun x σ₅ c₅ hh hxu => by
          refine J.trans ?_ (J.tinst t2 h5)
          rw [Term.sub_inst c₅, hh]
          cases hu : s'.uses with
          | false => rw [Term.inst_unused (s'.sub σ₃) (x.sub σ₅) u 0 (Term.unused_sub c₃ s' 0 hu)]; exact J.left (J.tinst t2 h5)
          | true =>
            refine J.symm (J.inst _ (J.symm (hxu ?_)) (J.left (J.tinst t2 h5)))
            rw [← hx, Bool.or_eq_true]; right
            exact List.any_eq_true.mpr ⟨(w, takes T n w), List.mem_map.mpr ⟨w, hwm, rfl⟩, by dsimp only; rw [et]; exact hu⟩)
      refine ⟨_, List.mem_flatMap.mpr ⟨(w, takes T n w), List.mem_map.mpr ⟨w, hwm, rfl⟩, List.mem_flatMap.mpr ⟨v, hvm, ?_⟩⟩, σ', c', k', cov'⟩
      dsimp only
      unfold apply
      rw [et, eb]
      exact List.mem_map.mpr ⟨v', mv, rfl⟩

/-! ## Binders -/

theorem close_still (x : Nat) (t : Term) : ∀ k, t.sub σ = t → (t.close x k).sub σ = t.close x k := by
  induction t with
  | free i => intro k _; simp only [Term.close]; split <;> rfl
  | var i => intro k _; simp only [Term.close]; split <;> rfl
  | app f a hf ha => intro k h; simp only [Term.sub, Term.mapHoles, Term.close, Term.app.injEq] at *; exact ⟨hf k h.1, ha k h.2⟩
  | lam d b hf ha => intro k h; simp only [Term.sub, Term.mapHoles, Term.close, Term.lam.injEq] at *; exact ⟨hf k h.1, ha _ h.2⟩
  | pi c d b hf ha => intro k h; simp only [Term.sub, Term.mapHoles, Term.close, Term.pi.injEq, true_and] at *; exact ⟨hf k h.1, ha _ h.2⟩
  | proj s i e he => intro k h; simp only [Term.sub, Term.mapHoles, Term.close, Term.proj.injEq, true_and] at *; exact he k h
  | asc t e hf ha => intro k h; simp only [Term.sub, Term.mapHoles, Term.close, Term.asc.injEq] at *; exact ⟨hf k h.1, ha k h.2⟩
  | _ => intro k h; exact h

/-- What is known once the type before a body is completed: the body may be searched. -/
structure Ready (J : Equality T) (Θ : Scope) (σ₁ : Nat → Term) (Γ Δ : Scope) (keep : Nat → Bool) (n : Nat) (w : Way) (Γ' Δ' : Scope) : Prop where
  /-- the scopes agree -/
  scope : Scoped J σ₁ Θ Γ' Δ'
  /-- the new holes are those of the type -/
  holes : ∀ i ∈ Γ'.holes, i ∈ w.holes ++ Γ.holes

theorem body_ok {b : Reading} (hb : Finds J Θ b) {exact : Bool} {Γ Δ Γ' Δ' : Scope} {kp keep : Nat → Bool} {n : Nat} {w : Way} {path : List Nat}
    {ws : List Way} {σ₁ : Nat → Term} (r : Ready J Θ σ₁ Γ Δ keep n w Γ' Δ')
    (h : ways T b exact Γ' (fun j => (w.holes ++ Γ.holes).contains j || kp j) (above n w.asg w.holes) w.asg path none = some ws)
    (hex : exact = true) (hall : ∀ i, kp i = true)
    (c₁ : Closed σ₁) (hs : Sat J Θ σ₁ w.asg) (hk : ∀ i, keep i = true → i < n) (hn : ∀ i ∈ b.holes, i < n) (hΓk : ∀ i ∈ Γ.holes, keep i = true)
    {u B : Term} {C : List Site} (hc : Completes J Θ σ₁ Δ' b path u B C) :
    ∃ v ∈ ws, ∃ σ₂, Closed σ₂ ∧ (∀ i, keep i = true → σ₂ i = σ₁ i) ∧ (∀ i ∈ w.holes, σ₂ i = σ₁ i) ∧ Covers J Θ σ₂ exact v u B C := by
  obtain ⟨v, hv, σ₂, c₂, k₂, cov⟩ := hb (keep := fun j => (w.holes ++ Γ.holes).contains j || keep j) h hex (fun j => by simp [hall]) c₁ hs r.scope
    (fun i hi => (contains_or.mp hi).elim (fun h => (List.mem_append.mp h).elim mem_above fun h => Nat.lt_of_lt_of_le (hk i (hΓk i h)) (le_above ..))
      fun h => Nat.lt_of_lt_of_le (hk i h) (le_above ..))
    (fun i hi => Nat.lt_of_lt_of_le (hn i hi) (le_above ..)) (fun i hi => contains_or.mpr (.inl (r.holes i hi))) (fun _ _ h => by cases h) trivial hc
  exact ⟨v, hv, σ₂, c₂, fun i hi => k₂ i (contains_or.mpr (.inr hi)), fun i hi => k₂ i (contains_or.mpr (.inl (List.mem_append_left _ hi))), cov⟩

/-- Over every variable of a term. -/
def Term.big : Term → Nat
  | .free i => i + 1
  | .app f a => max f.big a.big
  | .lam d b | .pi _ d b => max d.big b.big
  | .proj _ _ e => e.big
  | .asc t e => max t.big e.big
  | _ => 0

/-- A term's variable renamed to a new one, and back. -/
theorem Term.back (x p : Nat) (t : Term) : ∀ k, t.closed k = true → t.big ≤ p →
    (((t.close x k).inst (.free p) k).close p k).inst (.free x) k = t := by
  induction t with
  | var i =>
    intro k h _
    simp only [Term.closed, decide_eq_true_eq] at h
    have h1 : ¬ i ≥ k := by omega
    have h2 : ¬ i = k := by omega
    have h3 : ¬ i > k := by omega
    simp [Term.close, Term.inst, h1, h2, h3]
  | free i =>
    intro k _ h
    simp only [Term.big] at h
    have h1 : ¬ i = p := by omega
    by_cases e : i = x <;> simp [Term.close, Term.inst, e, h1]
  | app f a hf ha => intro k h hb; simp only [Term.closed, Bool.and_eq_true] at h; simp only [Term.big] at hb; simp only [Term.close, Term.inst, hf k h.1 (by omega), ha k h.2 (by omega)]
  | lam d b hf ha => intro k h hb; simp only [Term.closed, Bool.and_eq_true] at h; simp only [Term.big] at hb; simp only [Term.close, Term.inst, hf k h.1 (by omega), ha _ h.2 (by omega)]
  | pi c d b hf ha => intro k h hb; simp only [Term.closed, Bool.and_eq_true] at h; simp only [Term.big] at hb; simp only [Term.close, Term.inst, hf k h.1 (by omega), ha _ h.2 (by omega)]
  | proj s i e he => intro k h hb; simp only [Term.closed] at h; simp only [Term.big] at hb; simp only [Term.close, Term.inst, he k h hb]
  | asc t e hf ha => intro k h hb; simp only [Term.closed, Bool.and_eq_true] at h; simp only [Term.big] at hb; simp only [Term.close, Term.inst, hf k h.1 (by omega), ha k h.2 (by omega)]
  | _ => intro k _ _; rfl

/-- Closing over a variable that is not there does nothing that a value undoes. -/
theorem Term.back_none (p : Nat) (v t : Term) : ∀ k, t.closed k = true → t.big ≤ p → (t.close p k).inst v k = t := by
  induction t with
  | var i =>
    intro k h _
    simp only [Term.closed, decide_eq_true_eq] at h
    have h1 : ¬ i ≥ k := by omega
    have h2 : ¬ i = k := by omega
    have h3 : ¬ i > k := by omega
    simp [Term.close, Term.inst, h1, h2, h3]
  | free i =>
    intro k _ h
    simp only [Term.big] at h
    have h1 : ¬ i = p := by omega
    simp [Term.close, Term.inst, h1]
  | app f a hf ha => intro k h hb; simp only [Term.closed, Bool.and_eq_true] at h; simp only [Term.big] at hb; simp only [Term.close, Term.inst, hf k h.1 (by omega), ha k h.2 (by omega)]
  | lam d b hf ha => intro k h hb; simp only [Term.closed, Bool.and_eq_true] at h; simp only [Term.big] at hb; simp only [Term.close, Term.inst, hf k h.1 (by omega), ha _ h.2 (by omega)]
  | pi c d b hf ha => intro k h hb; simp only [Term.closed, Bool.and_eq_true] at h; simp only [Term.big] at hb; simp only [Term.close, Term.inst, hf k h.1 (by omega), ha _ h.2 (by omega)]
  | proj s i e he => intro k h hb; simp only [Term.closed] at h; simp only [Term.big] at hb; simp only [Term.close, Term.inst, he k h hb]
  | asc t e hf ha => intro k h hb; simp only [Term.closed, Bool.and_eq_true] at h; simp only [Term.big] at hb; simp only [Term.close, Term.inst, hf k h.1 (by omega), ha k h.2 (by omega)]
  | _ => intro k _ _; rfl

theorem Term.inst_close (x : Nat) (t : Term) : ∀ k, t.closed k = true → (t.close x k).inst (.free x) k = t := by
  induction t with
  | free i => intro k _; simp only [Term.close]; split <;> simp_all [Term.inst]
  | var i => intro k h; simp only [Term.closed, decide_eq_true_eq] at h; simp only [Term.close]; rw [ite_eq_right (by omega)]; simp only [Term.inst]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  | app f a hf ha => intro k h; simp only [Term.closed, Bool.and_eq_true] at h; simp only [Term.close, Term.inst, hf k h.1, ha k h.2]
  | lam d b hf ha => intro k h; simp only [Term.closed, Bool.and_eq_true] at h; simp only [Term.close, Term.inst, hf k h.1, ha _ h.2]
  | pi c d b hf ha => intro k h; simp only [Term.closed, Bool.and_eq_true] at h; simp only [Term.close, Term.inst, hf k h.1, ha _ h.2]
  | proj s i e he => intro k h; simp only [Term.close, Term.inst, he k h]
  | asc t e hf ha => intro k h; simp only [Term.closed, Bool.and_eq_true] at h; simp only [Term.close, Term.inst, hf k h.1, ha k h.2]
  | _ => intro k _; rfl

/-- What a function's body is, where its type does not depend on the variable. -/
theorem body_type {x : Nat} {t B a r : Term} {k : Kind} (hB : B.closed = true) (hr : r.closed = true) (hx : J.Ty Θ (.free x) t)
    (h : J.TEq Θ (.pi .plain t (B.close x)) (.pi k a r)) : J.TEq Θ B r := by
  have := J.ttinst h (J.tyc hx (J.tdom h))
  rwa [Term.inst_close x B 0 hB, Term.inst_closed hr] at this

theorem functions_ok (hT : T.Clean) {w : Way} {ds : List Term} {d t R : Term} {σ₁ : Nat → Term} (c₁ : Closed σ₁) (hs : Sat J Θ σ₁ w.asg)
    (hd : d ∈ ds) (h : J.TEq Θ (.pi .plain t R) (d.sub σ₁)) : d ∈ functions T w ds := by
  refine List.mem_filter.mpr ⟨hd, ?_⟩
  have hw := J.next (fill_eqv c₁ hs depth d (J.right (J.terms h))) (whnf_eqv hT c₁ hs depth (fill w.asg depth d))
  have h1 := J.tsymm (J.resp hw (J.tsymm h))
  split
  · rfl
  · rfl
  · next hno hne =>
    exfalso
    cases e : headOf T (whnf T w.asg depth (fill w.asg depth d)) with
    | none => exact hno e
    | some x =>
      have := Head.eq_of_former (J.clash h1 (show headOf T (.pi .plain t R) = some .pi from rfl) (headOf_sub e σ₁)) (by simp [Head.former])
      subst this; exact hne e

theorem inner_ok (hT : T.Clean) {want : Want} {w : Way} {t B : Term} {x : Nat} {σ₁ : Nat → Term} (c₁ : Closed σ₁) (hs : Sat J Θ σ₁ w.asg)
    (hB : B.closed = true) (hx : J.Ty Θ (.free x) t) (hW : Wanted J Θ σ₁ (.pi .plain t (B.close x)) want) : Wanted J Θ σ₁ B (inner T want w) := by
  unfold inner
  split
  · next ds =>
    obtain ⟨us, B', hl, hp, d', hd, h⟩ := hW
    cases us with
    | cons _ _ => cases hl
    | nil =>
    have hd := functions_ok hT c₁ hs hd (J.resp (J.symm hp) h)
    split
    · next d e =>
      have : d' = d := by rw [e] at hd; simpa using hd
      subst this
      split
      · next k a r he =>
        split
        · next hr =>
          have hw := J.next (fill_eqv c₁ hs depth d' (J.right (J.terms h))) (whnf_eqv hT c₁ hs depth (fill w.asg depth d'))
          rw [he] at hw
          have h1 : J.TEq Θ (.pi .plain t (B.close x)) (.pi k (a.sub σ₁) (r.sub σ₁)) :=
            J.tsymm (J.resp hw (J.tsymm (J.resp (J.symm hp) h)))
          have hb := body_type hB (sub_closed c₁ r 0 hr) hx h1
          exact ⟨[], B, rfl, J.left (J.terms hb), r, List.mem_singleton.mpr rfl, hb⟩
        · trivial
      · trivial
    · trivial
  · trivial

/-- `body_ok`, where something is wanted of the body. -/
theorem body_wanted {b : Reading} (hb : Finds J Θ b) {exact : Bool} {Γ Δ Γ' Δ' : Scope} {kp keep : Nat → Bool} {n : Nat} {w : Way} {path : List Nat}
    {aim : Want} {ws : List Way} {σ₁ : Nat → Term} (r : Ready J Θ σ₁ Γ Δ keep n w Γ' Δ')
    (h : ways T b exact Γ' (fun j => (w.holes ++ Γ.holes ++ aim.holes).contains j || kp j) (above n w.asg (w.holes ++ aim.holes)) w.asg path aim = some ws)
    (hex : exact = true) (hall : ∀ i, kp i = true)
    (c₁ : Closed σ₁) (hs : Sat J Θ σ₁ w.asg) (hk : ∀ i, keep i = true → i < n) (hn : ∀ i ∈ b.holes, i < n) (hΓk : ∀ i ∈ Γ.holes, keep i = true)
    {u B : Term} {C : List Site} (hW : Wanted J Θ σ₁ B aim) (hc : Completes J Θ σ₁ Δ' b path u B C) :
    ∃ v ∈ ws, ∃ σ₂, Closed σ₂ ∧ (∀ i, keep i = true → σ₂ i = σ₁ i) ∧ (∀ i ∈ w.holes, σ₂ i = σ₁ i) ∧ Covers J Θ σ₂ exact v u B C := by
  obtain ⟨v, hv, σ₂, c₂, k₂, cov⟩ := hb (keep := fun j => (w.holes ++ Γ.holes ++ aim.holes).contains j || keep j) h hex (fun j => by simp [hall]) c₁ hs r.scope
    (fun i hi => (contains_or.mp hi).elim (fun h => (List.mem_append.mp h).elim
        (fun h => (List.mem_append.mp h).elim (fun h => mem_above (List.mem_append_left _ h)) fun h => Nat.lt_of_lt_of_le (hk i (hΓk i h)) (le_above ..))
        fun h => mem_above (List.mem_append_right _ h))
      fun h => Nat.lt_of_lt_of_le (hk i h) (le_above ..))
    (fun i hi => Nat.lt_of_lt_of_le (hn i hi) (le_above ..)) (fun i hi => contains_or.mpr (.inl (List.mem_append_left _ (r.holes i hi))))
    (fun k ds e d hd i hi => contains_or.mpr (.inl (List.mem_append_right _ (by subst e; exact List.mem_flatMap.mpr ⟨d, hd, hi⟩)))) hW hc
  exact ⟨v, hv, σ₂, c₂, fun i hi => k₂ i (contains_or.mpr (.inr hi)),
    fun i hi => k₂ i (contains_or.mpr (.inl (List.mem_append_left _ (List.mem_append_left _ hi)))), cov⟩

/-- What a λ learns from what is wanted holds of it. -/
theorem learn_ok (hT : T.Clean) {want : Want} {w : Way} {t R : Term} {σ₁ : Nat → Term} (c₁ : Closed σ₁) (hs : Sat J Θ σ₁ w.asg)
    (ht : J.Eqv Θ (w.term.sub σ₁) t) (hW : Wanted J Θ σ₁ (.pi .plain t R) want) :
    ∃ asg, learn T want w = some { w with asg } ∧ Sat J Θ σ₁ asg := by
  unfold learn
  split
  · next ds =>
    obtain ⟨us, B, hl, hp, d', hd, hB⟩ := hW
    cases us with
    | cons _ _ => cases hl
    | nil =>
    have hd := functions_ok hT c₁ hs hd (J.resp (J.symm hp) hB)
    split
    · next d e =>
      have : d' = d := by rw [e] at hd; simpa using hd
      subst this
      split
      · next k a r he =>
        have hw := J.next (fill_eqv c₁ hs depth d' (J.right (J.terms hB))) (whnf_eqv hT c₁ hs depth (fill w.asg depth d'))
        rw [he] at hw
        have h1 : J.TEq Θ (.pi .plain t R) (.pi k (a.sub σ₁) (r.sub σ₁)) :=
          J.tsymm (J.resp hw (J.tsymm (J.resp (J.symm hp) hB)))
        obtain ⟨asg, e, s⟩ := (unify_ok hT c₁ depth).1 true w.asg w.term a hs (show J.TEq Θ _ _ from J.resp (J.symm ht) (J.tdom h1))
        exact ⟨asg, by rw [e]; rfl, s⟩
      · exact ⟨w.asg, rfl, hs⟩
    · exact ⟨w.asg, rfl, hs⟩
  · exact ⟨w.asg, rfl, hs⟩

theorem finds_lam (hT : T.Clean) (x : Nat) {d b : Reading} (hd : Finds J Θ d) (hb : Finds J Θ b) : Finds J Θ (.lam x d b) := by
  intro exact Γ Δ kp keep n asg path want ws σ t A C h hex hall hσ hs hΓ hk hn hΓk hw₀ hW hc
  have hnd : ∀ i ∈ d.holes, i < n := fun i hi => hn i (List.mem_append_left _ hi)
  have hnb : ∀ i ∈ b.holes, i < n := fun i hi => hn i (List.mem_append_right _ hi)
  cases hc with
  | @lam _ _ _ _ _ t S C u B C₁ h1 h2 h3 hx hty =>
    unfold ways at h
    obtain ⟨ds, hds, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨outs, ho, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w₀, hw, σ₁, c₁, k₁, kb, s₁, a₁, t₁⟩ := domain_ok hT hd hds rfl hall hσ hs hΓ hk hnd hnb hΓk h1 h2
    replace t₁ := t₁ (.inl rfl)
    have hW₁ : Wanted J Θ σ₁ (.pi .plain t (B.close x)) want := by
      cases want with
      | none => trivial
      | some p =>
        obtain ⟨j, es⟩ := p
        obtain ⟨us, B', hl, hp, d, hd, hB⟩ := hW
        refine ⟨us, B', hl, hp, d, hd, ?_⟩
        rw [Term.sub_holes (τ := σ) d [] fun i hi => k₁ i (hw₀ _ es rfl d hd i hi)]; exact hB
    obtain ⟨asg', e', s'⟩ := learn_ok (J := J) hT c₁ s₁ t₁ hW₁
    replace hw := List.mem_filterMap.mpr ⟨w₀, hw, e'⟩
    clear e' s₁
    generalize hv : ({ w₀ with asg := asg' } : Way) = w at hw
    have ew : w.term = w₀.term := by rw [← hv]
    have es : w.sites = w₀.sites := by rw [← hv]
    have s₁ : Sat J Θ σ₁ w.asg := by rw [← hv]; exact s'
    rw [← ew] at t₁
    rw [← es] at a₁
    clear hv ew es s'
    clear w₀
    obtain ⟨vs, hvs, ho⟩ := mapM_some ho w hw
    obtain ⟨us, hus, ho⟩ := Option.bind_eq_some_iff.mp ho
    injection ho with ho; subst ho
    have rd : Ready J Θ σ₁ Γ Δ keep n w ((x, w.term) :: Γ) ((x, t) :: Δ) :=
      ⟨.cons t₁ (h1.closed hσ).1 (hΓ.congr fun i hi => k₁ i (hΓk i hi)),
        fun i hi => (List.mem_append.mp hi).elim (fun h => List.mem_append_left _ (w.term_holes h)) fun h => List.mem_append_right _ h⟩
    obtain ⟨v, hv, σ₂, c₂, k₂, kw, cov⟩ := body_wanted hb rd hus hex hall c₁ s₁ hk hnb hΓk (inner_ok hT c₁ s₁ (h3.closed hσ).2 hx hW₁) (h3.congr fun i hi => kb i hi)
    have hterm : w.term.sub σ₂ = w.term.sub σ₁ := Term.sub_holes _ [] fun i hi => kw i (w.term_holes hi)
    suffices ∃ w' ∈ outs.flatten, ∃ σ', Closed σ' ∧ (∀ i, keep i = true → σ' i = σ i) ∧
        Covers J Θ σ' exact w' (.lamOf x t u) (.pi .plain t (B.close x)) (C ++ C₁) by
      obtain ⟨w', m', σ', c', k', cov'⟩ := this
      obtain ⟨w₂, m₂, σ₂, c₂, k₂, cov₂⟩ := prune_ok (keep := kp) (K := fun i => keep i = true) c' hex hall m' cov'
      have := cap_some h; subst this
      exact ⟨w₂, m₂, σ₂, c₂, fun j hj => (k₂ j hj).trans (k' j hj), cov₂⟩
    have hmem := fun y (hy : y ∈ us.map _) => List.mem_flatten.mpr ⟨_, hvs, hy⟩
    refine ⟨_, hmem _ (List.mem_map.mpr ⟨v, hv, rfl⟩), ?_⟩
    by_cases hr : ((fill v.asg depth v.type).holes []).isEmpty = true
    · refine ⟨σ₂, c₂, fun i hi => (k₂ i hi).trans (k₁ i hi), cov.sat, ?_, Among.append a₁ cov.among, fun ht => ?_⟩
      · dsimp only
        rw [ite_eq_left hr]
        have still : (fill v.asg depth v.type).sub σ₂ = fill v.asg depth v.type := by
          have := Term.sub_holes (σ := σ₂) (τ := .hole) (fill v.asg depth v.type) [] fun i hi => by
            rw [List.isEmpty_iff.mp hr] at hi; cases hi
          rw [this, Term.sub_hole]
        show J.Eqv Θ (.pi .plain (w.term.sub σ₂) (((fill v.asg depth v.type).close x).sub σ₂)) _
        rw [close_still x _ 0 still, hterm]
        refine J.symm (J.pic (J.symm t₁) (J.symm ?_) hty)
        have := J.trans (J.symm (fill_eqv c₂ cov.sat depth v.type (J.left cov.type))) cov.type
        rwa [still] at this
      · obtain ⟨_, p2⟩ := under_terms a₁ cov.among ht
        exact J.symm (J.lamOf (J.symm (by show J.Eqv Θ (w.term.sub σ₂) t; rw [hterm]; exact t₁)) (J.symm (cov.term p2)) (J.tyl hty))
    · let N := above (above n w.asg (w.holes ++ (inner T want w).holes)) v.asg v.holes
      have hAc : (Term.pi .plain t (B.close x)).closed = true := (Completes.closed hσ (.lam h1 h2 h3 hx hty)).2
      have hb' := extend_below σ₂ N fun _ => .pi .plain t (B.close x)
      have hnN : n ≤ N := Nat.le_trans (le_above ..) (le_above ..)
      refine ⟨extend σ₂ N fun _ => .pi .plain t (B.close x), extend_closed c₂ N fun _ => hAc, fun i hi => ?_, cov.sat.below hb' (bound_above ..), ?_,
        Among.append a₁ cov.among, fun ht => ?_⟩
      · have := hk i hi
        rw [hb' i (by omega), k₂ i hi, k₁ i hi]
      · dsimp only
        rw [ite_eq_right hr]
        show J.Eqv Θ (extend σ₂ N _ N) _
        rw [show extend σ₂ N (fun _ => Term.pi .plain t (B.close x)) N = _ from extend_new σ₂ N _ 0]; exact J.tyr hty
      · obtain ⟨_, p2⟩ := under_terms a₁ cov.among ht
        refine J.symm (J.lamOf (J.symm ?_) (J.symm ?_) (J.tyl hty))
        · show J.Eqv Θ (w.term.sub _) t
          rw [hb'.sub fun i hi => Nat.lt_of_lt_of_le (mem_above (List.mem_append_left _ (w.term_holes hi))) (le_above ..), hterm]; exact t₁
        · show J.Eqv Θ (v.term.sub _) u
          rw [hb'.sub fun i hi => mem_above (v.term_holes hi)]; exact cov.term p2

theorem finds_pi (hT : T.Clean) (k : Kind) (x : Nat) {d b : Reading} (hd : Finds J Θ d) (hb : Finds J Θ b) : Finds J Θ (.pi k x d b) := by
  intro exact Γ Δ kp keep n asg path want ws σ t A C h hex hall hσ hs hΓ hk hn hΓk _ _ hc
  have hnd : ∀ i ∈ d.holes, i < n := fun i hi => hn i (List.mem_append_left _ hi)
  have hnb : ∀ i ∈ b.holes, i < n := fun i hi => hn i (List.mem_append_right _ hi)
  cases hc with
  | @pi _ _ _ _ _ _ t S C u B C₁ l h1 h2 h3 h4 hx hl hty =>
    unfold ways at h
    obtain ⟨ds, hds, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨outs, ho, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w, hw, σ₁, c₁, k₁, kb, s₁, a₁, t₁⟩ := domain_ok hT hd hds rfl hall hσ hs hΓ hk hnd hnb hΓk h1 h2
    have t₁ := t₁ (.inl rfl)
    obtain ⟨vs, hvs, ho⟩ := mapM_some ho w hw
    obtain ⟨us, hus, ho⟩ := Option.bind_eq_some_iff.mp ho
    injection ho with ho; subst ho
    have rd : Ready J Θ σ₁ Γ Δ keep n w ((x, w.term) :: Γ) ((x, t) :: Δ) :=
      ⟨.cons t₁ (h1.closed hσ).1 (hΓ.congr fun i hi => k₁ i (hΓk i hi)),
        fun i hi => (List.mem_append.mp hi).elim (fun h => List.mem_append_left _ (w.term_holes h)) fun h => List.mem_append_right _ h⟩
    obtain ⟨v, hv, σ₂, c₂, k₂, kw, cov⟩ := body_ok hb rd hus hex hall c₁ s₁ hk hnb hΓk (h3.congr fun i hi => kb i hi)
    have hterm : w.term.sub σ₂ = w.term.sub σ₁ := Term.sub_holes _ [] fun i hi => kw i (w.term_holes hi)
    obtain ⟨l', hl'⟩ := h4
    have srt := sorted_ok hT c₂ cov.sat (J.resp (J.symm cov.type) hl')
    -- the level of the function type fills the new hole
    let N := above (above n w.asg w.holes) v.asg v.holes
    have hb' := extend_below σ₂ N fun _ => l
    have hnN : n ≤ N := Nat.le_trans (le_above ..) (le_above ..)
    have cov' : Covers J Θ (extend σ₂ N fun _ => l) exact
        { type := Table.over N, term := .piOf k x w.term v.term, asg := v.asg, sites := w.sites ++ v.sites } (.piOf k x t u) (.app .sort l) (C ++ C₁) := by
      refine ⟨cov.sat.below hb' (bound_above ..), ?_, Among.append a₁ cov.among, fun ht => ?_⟩
      · show J.Eqv Θ (.app .sort (extend σ₂ N _ N)) _
        rw [show extend σ₂ N (fun _ => l) N = _ from extend_new σ₂ N _ 0]; exact J.tyr hty
      · refine J.symm (J.piOf (J.symm ?_) (J.symm ?_) (J.tyl hty))
        · show J.Eqv Θ (w.term.sub _) t
          rw [hb'.sub fun i hi => Nat.lt_of_lt_of_le (mem_above (w.term_holes hi)) (le_above ..), hterm]; exact t₁
        · show J.Eqv Θ (v.term.sub _) u
          rw [hb'.sub fun i hi => mem_above (v.term_holes hi)]; exact cov.term (under_terms a₁ cov.among ht).2
    obtain ⟨w₂, m₂, σ', c', k', cov₂⟩ := prune_ok (keep := kp) (K := fun i => keep i = true) (ws := outs.flatten) (extend_closed c₂ N fun _ => hl) hex hall
      (List.mem_flatten.mpr ⟨_, hvs, List.mem_filterMap.mpr ⟨v, hv, by rw [ite_eq_left srt]⟩⟩) cov'
    have := cap_some h; subst this
    exact ⟨w₂, m₂, σ', c', fun j hj => by rw [k' j hj, hb' j (by have := hk j hj; omega), k₂ j hj, k₁ j hj], cov₂⟩

theorem finds_imp (hT : T.Clean) (k : Kind) {d b : Reading} (hd : Finds J Θ d) (hb : Finds J Θ b) : Finds J Θ (.imp k d b) := by
  intro exact Γ Δ kp keep n asg path want ws σ t A C h hex hall hσ hs hΓ hk hn hΓk _ _ hc
  have hnd : ∀ i ∈ d.holes, i < n := fun i hi => hn i (List.mem_append_left _ hi)
  have hnb : ∀ i ∈ b.holes, i < n := fun i hi => hn i (List.mem_append_right _ hi)
  cases hc with
  | @imp _ _ _ _ _ t S C u B C₁ l h1 h2 h3 h4 hl hty =>
    unfold ways at h
    obtain ⟨ds, hds, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨outs, ho, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w, hw, σ₁, c₁, k₁, kb, s₁, a₁, t₁⟩ := domain_ok hT hd hds hex hall hσ hs hΓ hk hnd hnb hΓk h1 h2
    obtain ⟨vs, hvs, ho⟩ := mapM_some ho w hw
    obtain ⟨us, hus, ho⟩ := Option.bind_eq_some_iff.mp ho
    injection ho with ho; subst ho
    have rd : Ready J Θ σ₁ Γ Δ keep n w Γ Δ := ⟨hΓ.congr fun i hi => k₁ i (hΓk i hi), fun i hi => List.mem_append_right _ hi⟩
    obtain ⟨v, hv, σ₂, c₂, k₂, kw, cov⟩ := body_ok hb rd hus hex hall c₁ s₁ hk hnb hΓk (h3.congr fun i hi => kb i hi)
    have hterm : w.term.sub σ₂ = w.term.sub σ₁ := Term.sub_holes _ [] fun i hi => kw i (w.term_holes hi)
    obtain ⟨l', hl'⟩ := h4
    have srt := sorted_ok hT c₂ cov.sat (J.resp (J.symm cov.type) hl')
    let N := above (above n w.asg w.holes) v.asg v.holes
    have hb' := extend_below σ₂ N fun _ => l
    have hnN : n ≤ N := Nat.le_trans (le_above ..) (le_above ..)
    have cov' : Covers J Θ (extend σ₂ N fun _ => l) exact
        { type := Table.over N, term := .pi k w.term v.term, asg := v.asg, sites := w.sites ++ v.sites } (.pi k t u) (.app .sort l) (C ++ C₁) := by
      refine ⟨cov.sat.below hb' (bound_above ..), ?_, Among.append a₁ cov.among, fun ht => ?_⟩
      · show J.Eqv Θ (.app .sort (extend σ₂ N _ N)) _
        rw [show extend σ₂ N (fun _ => l) N = _ from extend_new σ₂ N _ 0]; exact J.tyr hty
      · obtain ⟨p1, p2⟩ := under_terms a₁ cov.among ht
        refine J.symm (J.arrow (J.symm ?_) (J.symm ?_) (J.tyl hty))
        · show J.Eqv Θ (w.term.sub _) t
          rw [hb'.sub fun i hi => Nat.lt_of_lt_of_le (mem_above (w.term_holes hi)) (le_above ..), hterm]; exact t₁ p1
        · show J.Eqv Θ (v.term.sub _) u
          rw [hb'.sub fun i hi => mem_above (v.term_holes hi)]; exact cov.term p2
    obtain ⟨w₂, m₂, σ', c', k', cov₂⟩ := prune_ok (keep := kp) (K := fun i => keep i = true) (ws := outs.flatten) (extend_closed c₂ N fun _ => hl) hex hall
      (List.mem_flatten.mpr ⟨_, hvs, List.mem_filterMap.mpr ⟨v, hv, by rw [ite_eq_left srt]⟩⟩) cov'
    have := cap_some h; subst this
    exact ⟨w₂, m₂, σ', c', fun j hj => by rw [k' j hj, hb' j (by have := hk j hj; omega), k₂ j hj, k₁ j hj], cov₂⟩

theorem finds_asc (hT : T.Clean) {d b : Reading} (hd : Finds J Θ d) (hb : Finds J Θ b) : Finds J Θ (.asc d b) := by
  intro exact Γ Δ kp keep n asg path want ws σ t A C h hex hall hσ hs hΓ hk hn hΓk _ _ hc
  have hnd : ∀ i ∈ d.holes, i < n := fun i hi => hn i (List.mem_append_left _ hi)
  have hnb : ∀ i ∈ b.holes, i < n := fun i hi => hn i (List.mem_append_right _ hi)
  cases hc with
  | @asc _ _ _ _ t' S C s B C₁ u C₂ h1 h2 h3 h4 hty =>
    unfold ways at h
    obtain ⟨ds, hds, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨outs, ho, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w, hw, σ₁, c₁, k₁, kb, s₁, a₁, t₁⟩ := domain_ok hT hd hds rfl hall hσ hs hΓ hk hnd hnb hΓk h1 h2
    have t₁ := t₁ (.inl rfl)
    obtain ⟨vs, hvs, ho⟩ := mapM_some ho w hw
    obtain ⟨us, hus, ho⟩ := Option.bind_eq_some_iff.mp ho
    injection ho with ho; subst ho
    have rd : Ready J Θ σ₁ Γ Δ keep n w Γ Δ := ⟨hΓ.congr fun i hi => k₁ i (hΓk i hi), fun i hi => List.mem_append_right _ hi⟩
    obtain ⟨v, hv, σ₂, c₂, k₂, kw, cov⟩ := body_ok hb rd hus hex hall c₁ s₁ hk hnb hΓk (h3.congr fun i hi => kb i hi)
    have hterm : w.term.sub σ₂ = w.term.sub σ₁ := Term.sub_holes _ [] fun i hi => kw i (w.term_holes hi)
    have hwt : ∀ i ∈ w.term.holes [], i < above n w.asg w.holes := fun i hi => mem_above (w.term_holes hi)
    obtain ⟨v', mv, σ₃, c₃, b₃, s₃, a₃, t₃, _⟩ := fit_ok (J := J) (Δ := Δ) hT (Γ := Γ) (n := above n w.asg w.holes)
      (fun i hi => Nat.lt_of_lt_of_le (hk i (hΓk i hi)) (le_above ..)) hwt
      (h4.target (J.symm (show J.Eqv Θ (w.term.sub σ₂) A by rw [hterm]; exact t₁))) (exact = true) c₂
      (hΓ.congr fun i hi => by rw [k₂ i (hΓk i hi), k₁ i (hΓk i hi)]) rfl cov.sat cov.type cov.among cov.term
    have cov' : Covers J Θ σ₃ exact { v' with type := w.term, sites := w.sites ++ v'.sites } t A (C ++ C₂) :=
      ⟨s₃, by show J.Eqv Θ (w.term.sub σ₃) A; rw [b₃.sub hwt, hterm]; exact t₁, Among.append a₁ a₃,
        fun ht => t₃ (under_terms a₁ a₃ ht).2⟩
    obtain ⟨w₂, m₂, σ', c', k', cov₂⟩ := prune_ok (keep := kp) (K := fun i => keep i = true) (ws := outs.flatten) c₃ hex hall
      (List.mem_flatten.mpr ⟨_, hvs, List.mem_map.mpr ⟨v', List.mem_flatMap.mpr ⟨v, hv, mv⟩, rfl⟩⟩) cov'
    have := cap_some h; subst this
    exact ⟨w₂, m₂, σ', c', fun j hj => by
      rw [k' j hj, b₃ j (Nat.lt_of_lt_of_le (hk j hj) (le_above ..)), k₂ j hj, k₁ j hj], cov₂⟩

/-- **The search misses nothing.** -/
theorem finds (hT : T.Clean) (e : Reading) : Finds J Θ e := by
  induction e with
  | free x => exact finds_free x
  | const c => exact finds_const hT c
  | sort =>
    intro exact Γ Δ kp keep n asg path want ws σ t A C h hex hall hσ hs _ _ _ _ _ _ hc
    cases hc with
    | sort ty =>
      unfold ways at h; cases h
      exact ⟨_, List.mem_singleton.mpr rfl, σ, hσ, fun _ _ => rfl, hs, by
        show J.Eqv Θ (T.sortType.sub σ) _
        rw [show T.sortType.sub σ = T.sortType from rfl]; exact J.tyr ty, .refl _, fun _ => J.tyl ty⟩
  | num k =>
    intro exact Γ Δ kp keep n asg path want ws σ t A C h hex hall hσ hs _ _ _ _ _ _ hc
    cases hc with
    | num ty =>
      unfold ways at h; cases h
      exact ⟨_, List.mem_singleton.mpr rfl, σ, hσ, fun _ _ => rfl, hs, J.tyr ty, .refl _, fun _ => J.tyl ty⟩
  | str k =>
    intro exact Γ Δ kp keep n asg path want ws σ t A C h hex hall hσ hs _ _ _ _ _ _ hc
    cases hc with
    | str ty =>
      unfold ways at h; cases h
      exact ⟨_, List.mem_singleton.mpr rfl, σ, hσ, fun _ _ => rfl, hs, J.tyr ty, .refl _, fun _ => J.tyl ty⟩
  | gap i => exact finds_gap i
  | hid f i hf => exact finds_hid hT hf i
  | app f a hf ha => exact finds_app hT hf ha
  | lam x d b hd hb => exact finds_lam hT x hd hb
  | pi k x d b hd hb => exact finds_pi hT k x hd hb
  | imp k d b hd hb => exact finds_imp hT k hd hb
  | asc d b hd hb => exact finds_asc hT hd hb

end Completion
