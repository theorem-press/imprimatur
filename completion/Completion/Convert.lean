/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Completion.Fresh

/-!
# Conversions, and what they say of the types to expect
-/

namespace Completion

open Std (HashMap)

variable {T : Table} {J : Equality T} {σ : Nat → Term} {Θ : Scope}

/-! ## A function's type, opened -/

theorem Term.arity_inst (m : Nat) (b : Term) : ∀ k, (b.inst (.hole m) k).arity = b.arity := by
  induction b with
  | var i => intro k; simp only [Term.inst]; split <;> (try split) <;> rfl
  | pi c d b _ hb => intro k; simp only [Term.inst, Term.arity, hb]
  | _ => intro k; rfl

theorem tele_some : ∀ k m (t : Term), k ≤ t.arity → ∃ p, Term.tele k m t = some p
  | 0, m, t, _ => ⟨([], t), rfl⟩
  | k + 1, m, .pi c d b, h => by
    obtain ⟨p, hp⟩ := tele_some k (m + 1) (b.inst (.hole m)) (by rw [Term.arity_inst]; simp only [Term.arity] at h; omega)
    exact ⟨_, by unfold Term.tele; rw [hp]; rfl⟩
  | k + 1, _, .hole _, h | k + 1, _, .var _, h | k + 1, _, .free _, h | k + 1, _, .sort, h | k + 1, _, .const _, h
  | k + 1, _, .app _ _, h | k + 1, _, .lam _ _, h | k + 1, _, .num _, h | k + 1, _, .str _, h | k + 1, _, .proj _ _ _, h
  | k + 1, _, .asc _ _, h => by simp [Term.arity] at h

theorem Term.top_inst (t v : Term) : ∀ k, (t.inst v k).top ≤ max t.top v.top := by
  induction t with
  | var i => intro k; simp only [Term.inst]; split <;> (try split) <;> simp only [Term.top] <;> omega
  | app f a hf ha => intro k; have := hf k; have := ha k; simp only [Term.inst, Term.top]; omega
  | lam d b hf ha => intro k; have := hf k; have := ha (k + 1); simp only [Term.inst, Term.top]; omega
  | pi c d b hf ha => intro k; have := hf k; have := ha (k + 1); simp only [Term.inst, Term.top]; omega
  | proj s i e he => intro k; have := he k; simp only [Term.inst, Term.top]; omega
  | asc t e hf ha => intro k; have := hf k; have := ha k; simp only [Term.inst, Term.top]; omega
  | _ => intro k; simp only [Term.inst]; omega

theorem tele_top : ∀ k m (t : Term) ds r, Term.tele k m t = some (ds, r) → t.top ≤ m → ds.length = k ∧ (∀ p ∈ ds, p.2.top ≤ m + k) ∧ r.top ≤ m + k
  | 0, m, t, ds, r, h, ht => by cases h; exact ⟨rfl, fun _ h => absurd h List.not_mem_nil, by omega⟩
  | k + 1, m, .pi c d b, ds, r, h, ht => by
    unfold Term.tele at h
    simp only [Term.top] at ht
    cases hh : Term.tele k (m + 1) (b.inst (.hole m)) with
    | none => rw [hh] at h; cases h
    | some p =>
      rw [hh] at h; cases h
      have := Term.top_inst b (.hole m) 0
      have ih := tele_top k (m + 1) _ p.1 p.2 hh (by simp only [Term.top] at this ⊢; omega)
      refine ⟨by simp [ih.1], fun q hq => ?_, by omega⟩
      cases hq with
      | head => show d.top ≤ _; omega
      | tail _ hq => have := ih.2.1 q hq; omega
  | k + 1, _, .hole _, _, _, h, _ | k + 1, _, .var _, _, _, h, _ | k + 1, _, .free _, _, _, h, _ | k + 1, _, .sort, _, _, h, _
  | k + 1, _, .const _, _, _, h, _ | k + 1, _, .app _ _, _, _, h, _ | k + 1, _, .lam _ _, _, _, h, _ | k + 1, _, .num _, _, _, h, _
  | k + 1, _, .str _, _, _, h, _ | k + 1, _, .proj _ _ _, _, _, h, _ | k + 1, _, .asc _ _, _, _, h, _ => by simp [Term.tele] at h

theorem tele_given (hσ : Closed σ) : ∀ (us : List Term) m (t : Term) ds r, Term.tele us.length m t = some (ds, r) →
    (∀ (j : Nat) u, us[j]? = some u → σ (m + j) = u) →
    Term.given us (t.sub σ) = some (ds.map fun p => (p.1, p.2.sub σ), r.sub σ)
  | [], m, t, ds, r, h, _ => by cases h; rfl
  | u :: us, m, .pi c d b, ds, r, h, hu => by
    unfold Term.tele at h
    simp only [List.length_cons] at h
    cases hh : Term.tele us.length (m + 1) (b.inst (.hole m)) with
    | none => rw [hh] at h; cases h
    | some p =>
      rw [hh] at h; cases h
      have ih := tele_given hσ us (m + 1) _ p.1 p.2 hh fun j u hj => by
        have := hu (j + 1) u hj
        rw [← this]; congr 1; omega
      show (Term.given us ((b.sub σ).inst u)).map _ = _
      have e : (b.sub σ).inst u = (b.inst (.hole m)).sub σ := by
        rw [Term.sub_inst hσ]; congr 1; exact (hu 0 u rfl).symm
      rw [e, ih]; rfl
  | u :: us, _, .hole _, _, _, h, _ | u :: us, _, .var _, _, _, h, _ | u :: us, _, .free _, _, _, h, _ | u :: us, _, .sort, _, _, h, _
  | u :: us, _, .const _, _, _, h, _ | u :: us, _, .app _ _, _, _, h, _ | u :: us, _, .lam _ _, _, _, h, _ | u :: us, _, .num _, _, _, h, _
  | u :: us, _, .str _, _, _, h, _ | u :: us, _, .proj _ _ _, _, _, h, _ | u :: us, _, .asc _ _, _, _, h, _ => by simp [Term.tele] at h

/-- One conversion, as the rules have it. -/
structure Step (J : Equality T) (Θ Δ : Scope) (c : Conv) (t A : Term) (us : List Term) (R : Term) : Prop where
  /-- the conversion is the table's -/
  mem : c ∈ T.convs
  /-- its arguments fit its type, the instances among them found -/
  data : ∃ K ds q S, T.const c.fn = some K ∧ us.length = c.args ∧ (∀ u ∈ us, u.closed = true) ∧
    Term.given us K.type = some (ds, R) ∧ us[c.at_]? = some t ∧ ds[c.at_]? = some (q, S) ∧
    J.TEq Θ A S ∧ ∀ (j : Nat) g u, ds[j]? = some (Kind.inst, g) → us[j]? = some u → Inst J Θ Δ g u
  /-- what it gives has its type -/
  typed : J.Ty Θ ((Term.const c.fn).apps us) R

/-- The holes of a conversion, filled as the rules fill them. -/
theorem Step.open (hT : T.Clean) (hσ : Closed σ) {Δ : Scope} {c : Conv} {t A : Term} {us : List Term} {R : Term}
    (h : Step J Θ Δ c t A us R) (m : Nat) :
    ∃ K ds r q S σ', T.const c.fn = some K ∧ Term.tele c.args m K.type = some (ds, r) ∧ ds[c.at_]? = some (q, S) ∧
      ds.length = c.args ∧ us.length = c.args ∧ us[c.at_]? = some t ∧
      Closed σ' ∧ Below m σ σ' ∧ (∀ (j : Nat) u, us[j]? = some u → σ' (m + j) = u) ∧
      r.sub σ' = R ∧ J.TEq Θ A (S.sub σ') ∧ (∀ p ∈ ds, p.2.top ≤ m + c.args) ∧ r.top ≤ m + c.args ∧
      ∀ (j : Nat) g, ds[j]? = some (Kind.inst, g) → Inst J Θ Δ (g.sub σ') (σ' (m + j)) := by
  obtain ⟨K, ds', q, S', hK, hl, hc, hg, ht, hS, hA, hi⟩ := h.data
  obtain ⟨⟨ds, r⟩, hd⟩ := tele_some c.args m K.type (hT.convs c K h.mem hK)
  have top := tele_top c.args m K.type ds r hd (by have := (hT.type _ _ hK).1; omega)
  let ρ : Nat → Term := fun j => (us[j]?).getD .sort
  have hρ : Closed ρ := by
    intro j; show ((us[j]?).getD .sort).closed = true
    cases hj : us[j]? with
    | none => rfl
    | some u => exact hc u (List.mem_of_getElem? hj)
  have new : ∀ (j : Nat) u, us[j]? = some u → extend σ m ρ (m + j) = u := by
    intro j u hj; rw [extend_new]; show (us[j]?).getD .sort = u; rw [hj]; rfl
  have hcl := extend_closed hσ m hρ
  have hgv := tele_given hcl us m K.type ds r (by rw [hl]; exact hd) new
  rw [Term.sub_none (hT.type _ _ hK).1, hg] at hgv
  injection hgv with hgv
  injection hgv with e1 e2
  subst e1
  rw [List.getElem?_map] at hS
  cases hds : ds[c.at_]? with
  | none => rw [hds] at hS; cases hS
  | some p =>
    rw [hds] at hS
    injection hS with hS; injection hS with e3 e4
    refine ⟨K, ds, r, p.1, p.2, _, hK, hd, hds, top.1, hl, ht, hcl, extend_below σ m ρ, new, e2.symm, by rw [e4]; exact hA, top.2.1, top.2.2, ?_⟩
    intro j g hj
    have hlt : j < us.length := by rw [hl, ← top.1]; exact (List.getElem?_eq_some_iff.mp hj).1
    have hu : us[j]? = some us[j] := List.getElem?_eq_getElem hlt
    rw [new j _ hu]
    exact hi j _ _ (by rw [List.getElem?_map, hj]; rfl) hu

/-! ## Converting -/

/-- `C`'s conversions are among `D`'s. -/
def Among (C D : List Site) : Prop := ∀ s, C.count s ≤ D.count s

theorem Among.refl (C : List Site) : Among C C := fun _ => Nat.le_refl _

theorem Among.cons {C D : List Site} (s : Site) : Among C D ↔ Among (s :: C) (s :: D) := by
  constructor <;> intro h x <;> have := h x <;> simp only [List.count_cons] at * <;> omega

theorem Among.append {C D C' D' : List Site} (h : Among C D) (h' : Among C' D') : Among (C ++ C') (D ++ D') := by
  intro s; have := h s; have := h' s; simp only [List.count_append]; omega

/-- Where the wholes agree, and the parts are among one another, the parts agree. -/
theorem Among.parts {C D C' D' : List Site} (h : Among C D) (h' : Among C' D') (e : Among (D ++ D') (C ++ C')) : Among D C ∧ Among D' C' := by
  constructor <;> intro s <;> have := h s <;> have := h' s <;> have := e s <;> simp only [List.count_append] at this <;> omega

theorem Equality.apps_all (J : Equality T) {Θ : Scope} : ∀ (as bs : List Term) {f f' : Term}, J.Eqv Θ f f' → as.length = bs.length →
    (∀ (i : Nat) (a b : Term), as[i]? = some a → bs[i]? = some b → J.Eqv Θ a b) → J.Eqv Θ (f.apps as) (f.apps as) → J.Eqv Θ (f.apps as) (f'.apps bs)
  | [], [], _, _, h, _, _, _ => h
  | a :: as, b :: bs, _, _, h, hl, hs, w =>
    J.apps_all as bs (J.app h (hs 0 a b rfl rfl) (J.head as w)) (by simpa using hl) (fun i x y hx hy => hs (i + 1) x y hx hy) w

/-- The arguments of a typed application are typed. -/
theorem Equality.arg_of (J : Equality T) {Θ : Scope} : ∀ (as : List Term) {f : Term}, J.Eqv Θ (f.apps as) (f.apps as) →
    ∀ (i : Nat) (a : Term), as[i]? = some a → J.Eqv Θ a a
  | a :: as, f, w, 0, _, h => by cases h; exact J.arg (J.head as (f := .app f a) w)
  | _ :: as, _, w, i + 1, b, h => Equality.arg_of J as w i b h

theorem convert_ok (hT : T.Clean) (hσ : Closed σ) {Γ Δ : Scope} (hΓ : Scoped J σ Θ Γ Δ) {path : List Nat} {m : Nat} {w : Way}
    (hm : w.asg.bound ≤ m) (hw' : ∀ i ∈ w.holes, i < m) (hΓ' : ∀ i ∈ Γ.holes, i < m)
    (hw : Sat J Θ σ w.asg) {A : Term} (hA : J.Eqv Θ (w.type.sub σ) A) {c : Conv} {t : Term} {us : List Term} {R : Term} (h : Step J Θ Δ c t A us R) :
    ∃ ws w' σ', convert T Γ path m w c = some ws ∧ w' ∈ ws ∧ Closed σ' ∧ Below m σ σ' ∧ Sat J Θ σ' w'.asg ∧
      J.Eqv Θ (w'.type.sub σ') R ∧ w'.sites = ⟨path, c.fn⟩ :: w.sites ∧
      (J.Eqv Θ (w.term.sub σ) t → J.Eqv Θ (w'.term.sub σ') ((Term.const c.fn).apps us)) := by
  obtain ⟨K, ds, r, q, S, σ₁, hK, hd, hS, hl, hl', hat, hc, hb, new, hR, hAS, htop, hrtop, hi⟩ := h.open (J := J) hT hσ m
  have wt : w.type.sub σ₁ = w.type.sub σ := hb.sub fun i hi => hw' i (List.mem_append_left _ hi)
  obtain ⟨asg₁, e₁, s₁⟩ := (unify_ok hT hc depth).1 true w.asg w.type S (hw.below hb hm)
    (show J.TEq Θ _ _ by rw [wt]; exact J.resp (J.symm hA) hAS)
  let args := (List.range c.args).map fun j => if j = c.at_ then w.term else Term.hole (m + j)
  let goals := ds.zipIdx.filterMap fun ((k, d), j) => if k = Kind.inst then some (m + j, d) else none
  let v : Way := { asg := asg₁, type := r, term := (Term.const c.fn).apps args, sites := ⟨path, c.fn⟩ :: w.sites }
  have hgoals : ∀ g ∈ goals, ∃ j, g.1 = m + j ∧ ds[j]? = some (Kind.inst, g.2) := by
    intro g hg
    obtain ⟨⟨⟨k, d⟩, j⟩, hmem, hf⟩ := List.mem_filterMap.mp hg
    dsimp only at hf
    split at hf
    · next hk =>
      subst hk; cases hf
      have := List.mem_zipIdx_iff_getElem?.mp hmem
      exact ⟨j, rfl, this⟩
    · cases hf
  obtain ⟨asg₂, σ₂, m₂, c₂, b₂, k₂, s₂⟩ := settle_ok (J := J) hT (Γ := Γ) (Θ := Θ) (Δ := Δ) (n := m + c.args)
    (fun i hi => by have := hΓ' i hi; omega) goals (σ := σ₁) (w := v) hc
    (hΓ.congr fun i hi => hb i (hΓ' i hi)) s₁
    (fun g hg => by
      obtain ⟨j, e, hj⟩ := hgoals g hg
      have hlt : j < ds.length := (List.getElem?_eq_some_iff.mp hj).1
      refine ⟨by omega, fun i hi => ?_⟩
      have := htop _ (List.mem_of_getElem? hj)
      rcases g.2.holes_top [] i hi with h | h
      · cases h
      · have : g.2.top ≤ m + c.args := this
        omega)
    (fun g hg => by
      obtain ⟨j, e, hj⟩ := hgoals g hg
      rw [e]; exact hi j _ hj)
  refine ⟨settle T Γ (m + c.args) goals v, { v with asg := asg₂ }, σ₂, ?_, m₂, c₂, hb.trans b₂ (by omega), s₂, ?_, rfl, fun ht => ?_⟩
  · unfold convert
    simp only [hK, hd, hS, e₁, bind, Option.bind, pure, v, args, goals]
  · show J.Eqv Θ (r.sub σ₂) R
    rw [← hR]
    rw [b₂.sub fun i hi => (r.holes_top [] i hi).elim (fun h => by cases h) fun h => by omega]
    rw [hR]; exact J.tyr h.typed
  · show J.Eqv Θ (((Term.const c.fn).apps args).sub σ₂) _
    rw [Term.sub_apps]
    have W := J.tyl h.typed
    refine J.symm (J.apps_all _ _ (J.head _ W) (by simp [args, hl']) (fun i b a hb' ha => J.symm ?_) W)
    rw [List.getElem?_map, List.getElem?_map] at ha
    cases hr : (List.range c.args)[i]? with
    | none => rw [hr] at ha; cases ha
    | some j =>
      rw [hr] at ha
      obtain ⟨hlt, hj⟩ := List.getElem?_eq_some_iff.mp hr
      rw [List.getElem_range] at hj; subst hj
      have hlt : i < c.args := by simpa using hlt
      cases ha
      show J.Eqv Θ ((if i = c.at_ then w.term else Term.hole (m + i)).sub σ₂) b
      split
      · next h =>
        subst h
        rw [hat] at hb'; cases hb'
        have : w.term.sub σ₂ = w.term.sub σ := (hb.trans b₂ (by omega)).sub fun i hi => hw' i (List.mem_append_right _ hi)
        rw [this]; exact ht
      · have : σ₂ (m + i) = b := by rw [b₂ _ (by omega)]; exact new i b hb'
        show J.Eqv Θ (σ₂ (m + i)) b
        rw [this]; exact J.arg_of _ (J.tyl h.typed) i b hb'

theorem fit_ok (hT : T.Clean) {Γ Δ : Scope} {path : List Nat} {d d' : Term} {n : Nat} (hΓ' : ∀ i ∈ Γ.holes, i < n) (hd : ∀ i ∈ d.holes [], i < n)
    {k : Nat} {t A : Term} {C : List Site} {u : Term} {D : List Site} (h : Converted J Θ Δ path d' k t A C u D) (exact : Prop) :
    ∀ {σ : Nat → Term} {w : Way}, Closed σ → Scoped J σ Θ Γ Δ → d.sub σ = d' → Sat J Θ σ w.asg → J.Eqv Θ (w.type.sub σ) A → Among w.sites C →
    (exact ∨ Among C w.sites → J.Eqv Θ (w.term.sub σ) t) →
    ∃ w' ∈ fit T Γ path d n k w, ∃ σ', Closed σ' ∧ Below n σ σ' ∧ Sat J Θ σ' w'.asg ∧ Among w'.sites D ∧
      (exact ∨ Among D w'.sites → J.Eqv Θ (w'.term.sub σ') u) ∧ J.Eqv Θ (w'.type.sub σ') d' := by
  induction h with
  | @done k t A C hA =>
    intro σ w hσ _ hd' hw hA' hC ht
    obtain ⟨asg, e, s⟩ := (unify_ok hT hσ depth).1 true w.asg w.type d hw (show J.TEq Θ _ _ by rw [hd']; exact J.resp (J.symm hA') hA)
    refine ⟨{ w with asg, type := d }, ?_, σ, hσ, .refl _ _, s, hC, ht, by show J.Eqv Θ (d.sub σ) _; rw [hd']; exact J.right (J.terms hA)⟩
    unfold fit
    cases k <;> simp [e]
  | @step k t A C u D c K us ds R q S hc hK hl hcl hg hty hat hS hA hi _ ih =>
    intro σ w hσ hΓ hd' hw hA' hC ht
    have st : Step J Θ Δ c t A us R := ⟨hc, ⟨K, ds, q, S, hK, hl, hcl, hg, hat, hS, hA, hi⟩, hty⟩
    obtain ⟨ws, w₁, σ₁, e, m₁, c₁, b₁, s₁, r₁, site, t₁⟩ := convert_ok (path := path) hT hσ hΓ (m := above n w.asg w.holes) (bound_above ..)
      (fun i hi => mem_above hi) (fun i hi => Nat.lt_of_lt_of_le (hΓ' i hi) (le_above ..)) hw hA' st
    have bn := b₁.mono (le_above n w.asg w.holes)
    obtain ⟨w₂, m₂, σ₂, c₂, b₂, s₂, a₂, t₂, y₂⟩ := ih c₁ (hΓ.congr fun i hi => bn i (hΓ' i hi)) (by rw [bn.sub hd]; exact hd') s₁ r₁
      (by rw [site]; exact (Among.cons _).mp hC)
      (fun h => t₁ (ht (h.imp id fun h => by rw [site] at h; exact (Among.cons _).mpr h)))
    refine ⟨w₂, ?_, σ₂, c₂, bn.trans b₂ (Nat.le_refl _), s₂, a₂, t₂, y₂⟩
    unfold fit
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨w₁, List.mem_flatten.mpr ⟨ws, List.mem_filterMap.mpr ⟨c, hc, e⟩, m₁⟩, m₂⟩)

theorem Converted.target {Δ : Scope} {path : List Nat} {d d' : Term} (e : J.Eqv Θ d d') {k : Nat} {t A : Term} {C : List Site} {u : Term} {D : List Site}
    (h : Converted J Θ Δ path d k t A C u D) : Converted J Θ Δ path d' k t A C u D := by
  induction h with
  | done h => exact .done (J.tsymm (J.resp e (J.tsymm h)))
  | step c K us ds R q S h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ ih => exact .step c K us ds R q S h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ih

/-! ## What a type must be -/

theorem source_ok (hT : T.Clean) (hσ : Closed σ) {Γ Δ : Scope} (hΓ : Scoped J σ Θ Γ Δ) {m : Nat} (hΓ' : ∀ i ∈ Γ.holes, i < m)
    {asg : Asg} (hm : asg.bound ≤ m) (hs : Sat J Θ σ asg) {d : Term} (hd : ∀ i ∈ d.holes [], i < m)
    {c : Conv} {t A : Term} {us : List Term} {R : Term} (h : Step J Θ Δ c t A us R) (hR : J.TEq Θ R (d.sub σ)) :
    ∃ s σ', source T Γ m asg d c = some s ∧ Closed σ' ∧ Below m σ σ' ∧ J.TEq Θ A (s.sub σ') := by
  obtain ⟨K, ds, r, q, S, σ₁, hK, ht, hS, hl, hl', hat, hc, hb, new, hR', hAS, htop, hrtop, hi⟩ := h.open (J := J) hT hσ m
  obtain ⟨asg₁, e₁, s₁⟩ := (unify_ok hT hc depth).1 true asg r d (hs.below hb hm)
    (show J.TEq Θ _ _ by rw [hR', hb.sub hd]; exact hR)
  refine ⟨fill asg₁ depth S, σ₁, ?_, hc, hb, J.tsymm (J.resp (fill_eqv hc s₁ depth S (J.right (J.terms hAS))) (J.tsymm hAS))⟩
  unfold source
  simp only [hK, ht, hS, e₁, bind, Option.bind]
  rw [ite_eq_left]
  refine List.all_eq_true.mpr fun ⟨⟨k, g⟩, j⟩ hmem => ?_
  dsimp only
  cases k with
  | plain => rfl
  | proof => rfl
  | inst =>
    have hj := List.mem_zipIdx_iff_getElem?.mp hmem
    obtain ⟨a, σ₂, hm₂, _⟩ := solve_ok (J := J) hT hc (hΓ.congr fun i hi => hb i (hΓ' i hi)) (n := m + c.args)
      (w := { type := .sort, term := .sort, asg := asg₁ }) s₁ (hi j g hj)
    simp only [bne_self_eq_false, Bool.false_or, Bool.not_eq_true', List.isEmpty_eq_false_iff]
    exact List.ne_nil_of_mem hm₂

theorem sources_ok (hT : T.Clean) {Γ Δ : Scope} {n : Nat} (hΓ' : ∀ i ∈ Γ.holes, i < n) {asg : Asg} {d d' : Term} {path : List Nat}
    {k : Nat} {t A : Term} {C : List Site} {u : Term} {D : List Site} (h : Converted J Θ Δ path d' k t A C u D) :
    ∀ {σ : Nat → Term}, Closed σ → Scoped J σ Θ Γ Δ → Sat J Θ σ asg → d.sub σ = d' →
    ∃ s ∈ sources T Γ n asg d k, ∃ σ', Closed σ' ∧ Below n σ σ' ∧ Sat J Θ σ' asg ∧ J.TEq Θ A (s.sub σ') := by
  have mono : ∀ k, d ∈ sources T Γ n asg d k := by
    intro k; induction k with
    | zero => exact List.mem_singleton.mpr rfl
    | succ k ih => unfold sources; exact List.mem_append_left _ ih
  induction h with
  | done h => intro σ hσ _ hs hd; exact ⟨d, mono _, σ, hσ, .refl _ _, hs, by rw [hd]; exact h⟩
  | @step k t A C u D c K us ds R q S hc hK hl hcl hg hty hat hS hA hi _ ih =>
    intro σ hσ hΓ hs hd
    obtain ⟨s₁, m₁, σ₁, c₁, b₁, sat₁, t₁⟩ := ih hσ hΓ hs hd
    let m := above n asg ((sources T Γ n asg d k).flatMap (·.holes []))
    obtain ⟨s₂, σ₂, e₂, c₂, b₂, t₂⟩ := source_ok (J := J) hT c₁ (hΓ.congr fun i hi => b₁ i (hΓ' i hi)) (m := m)
      (fun i hi => Nat.lt_of_lt_of_le (hΓ' i hi) (le_above ..)) (bound_above ..) sat₁
      (fun i hi => mem_above (List.mem_flatMap.mpr ⟨s₁, m₁, hi⟩)) ⟨hc, ⟨K, ds, q, S, hK, hl, hcl, hg, hat, hS, hA, hi⟩, hty⟩ t₁
    refine ⟨s₂, ?_, σ₂, c₂, b₁.trans b₂ (le_above ..), sat₁.below b₂ (bound_above ..), t₂⟩
    unfold sources
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨s₁, m₁, List.mem_filterMap.mpr ⟨c, hc, e₂⟩⟩)

/-- A type, given arguments, comes to another. -/
def Peels (J : Equality T) (Θ : Scope) : List Term → Term → Term → Prop
  | [], A, B => J.Eqv Θ A B
  | u :: us, A, B => ∃ k d r, J.TEq Θ A (.pi k d r) ∧ J.Ty Θ u d ∧ u.closed = true ∧ Peels J Θ us (r.inst u) B

/-- What is wanted of a type holds of it. -/
def Wanted (J : Equality T) (Θ : Scope) (σ : Nat → Term) (A : Term) : Want → Prop
  | none => True
  | some (k, ds) => ∃ us B, us.length = k ∧ Peels J Θ us A B ∧ ∃ d ∈ ds, J.TEq Θ B (d.sub σ)

theorem Peels.left {us : List Term} {A A' B : Term} (e : J.Eqv Θ A' A) (h : Peels J Θ us A B) : Peels J Θ us A' B := by
  cases us with
  | nil => exact J.trans e h
  | cons u us => obtain ⟨k, d, r, h1, h2⟩ := h; exact ⟨k, d, r, J.resp (J.symm e) h1, h2⟩

theorem expect_ok (hT : T.Clean) {d : Term} : ∀ (us : List Term) {σ : Nat → Term} {m : Nat} {asg : Asg} {t A B : Term},
    Closed σ → Sat J Θ σ asg → J.Eqv Θ (t.sub σ) A → Peels J Θ us A B → J.TEq Θ B (d.sub σ) → (∀ i ∈ d.holes [], i < m) →
    ∃ asg' σ', expect T d us.length m asg t = some asg' ∧ Closed σ' ∧ Below m σ σ' ∧ Sat J Θ σ' asg'
  | [], σ, m, asg, t, A, B, hσ, hs, ht, hp, hB, _ => by
    obtain ⟨asg', e, s⟩ := (unify_ok hT hσ depth).1 true asg t d hs (show J.TEq Θ _ _ from J.resp (J.symm (J.trans ht hp)) hB)
    exact ⟨asg', σ, e, hσ, .refl _ _, s⟩
  | u :: us, σ, m, asg, t, A, B, hσ, hs, ht, ⟨k, dd, rr, h1, h2, hu, hp⟩, hB, hd => by
    have hw := J.next (fill_eqv hσ hs depth t (J.left ht)) (whnf_eqv hT hσ hs depth (fill asg depth t))
    simp only [List.length_cons]
    unfold expect
    split
    · next q e r hr =>
      dsimp only
      let m' := above m asg (r.holes [])
      let ρ : Nat → Term := fun _ => u
      have hc : Closed (extend σ m' ρ) := extend_closed hσ m' fun _ => hu
      have hb : Below m' σ (extend σ m' ρ) := extend_below σ m' ρ
      rw [hr] at hw
      have hpi : J.TEq Θ (.pi q (e.sub σ) (r.sub σ)) (.pi k dd rr) := J.resp (J.trans (J.symm ht) hw) h1
      have hr' : (r.inst (.hole m')).sub (extend σ m' ρ) = (r.sub σ).inst u := by
        rw [Term.sub_inst hc, hb.sub fun i hi => mem_above hi]
        congr 1
        exact extend_new σ m' ρ 0
      obtain ⟨asg', σ', e', c', b', s'⟩ := expect_ok hT us (m := m' + 1) hc (hs.below hb (bound_above ..))
        (show J.Eqv Θ ((r.inst (.hole m')).sub (extend σ m' ρ)) (rr.inst u) by rw [hr']; exact J.tinst hpi h2) hp
        (by rw [hb.sub fun i hi => Nat.lt_of_lt_of_le (hd i hi) (le_above ..)]; exact hB)
        (fun i hi => Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (hd i hi) (le_above ..)))
      exact ⟨asg', σ', e', c', (hb.mono (le_above ..)).trans b' (Nat.le_succ_of_le (le_above ..)), s'⟩
    · exact ⟨asg, σ, rfl, hσ, .refl _ _, hs⟩

theorem Way.expect_ok (hT : T.Clean) (hσ : Closed σ) {n : Nat} {want : Want} {w : Way} {A : Term} (hs : Sat J Θ σ w.asg)
    (hA : J.Eqv Θ (w.type.sub σ) A) (h : Wanted J Θ σ A want) :
    ∃ asg σ', w.expect T n want = some { w with asg } ∧ Closed σ' ∧ Below n σ σ' ∧ (∀ i ∈ w.holes, σ' i = σ i) ∧ Sat J Θ σ' asg := by
  unfold Way.expect
  cases want with
  | none => exact ⟨w.asg, σ, rfl, hσ, .refl _ _, fun _ _ => rfl, hs⟩
  | some p =>
    obtain ⟨k, ds⟩ := p
    obtain ⟨us, B, hl, hp, d, hd, hB⟩ := h
    subst hl
    have ask : ∀ d ∈ ds, J.TEq Θ B (d.sub σ) → ∃ asg' σ', Completion.expect T d us.length (above n w.asg (d.holes [] ++ w.holes)) w.asg w.type = some asg' ∧
        Closed σ' ∧ Below (above n w.asg (d.holes [] ++ w.holes)) σ σ' ∧ Sat J Θ σ' asg' := fun d _ hB =>
      Completion.expect_ok hT us hσ hs hA hp hB fun i hi => mem_above (List.mem_append_left _ hi)
    cases ds with
    | nil => cases hd
    | cons d₀ ds =>
      dsimp only
      split
      · exact ⟨w.asg, σ, rfl, hσ, .refl _ _, fun _ _ => rfl, hs⟩
      · next hno =>
        have : d = d₀ := by
          cases hd with
          | head => rfl
          | tail _ hd =>
            obtain ⟨a, _, e, _⟩ := ask d (List.mem_cons_of_mem _ hd) hB
            exact absurd (List.any_eq_true.mpr ⟨d, hd, by rw [e]; rfl⟩) hno
        subst this
        obtain ⟨asg', σ', e, c, b, s⟩ := ask d (List.mem_cons_self ..) hB
        rw [e]
        simp only [Option.map_some]
        split
        · exact ⟨w.asg, σ, rfl, hσ, .refl _ _, fun _ _ => rfl, hs⟩
        · exact ⟨asg', σ', rfl, c, b.mono (le_above ..), fun i hi => b i (mem_above (List.mem_append_right _ hi)), s⟩

theorem merge_ok (hT : T.Clean) (hσ : Closed σ) : ∀ (l : List (Nat × Term)) {asg : Asg}, Sat J Θ σ asg →
    (∀ p ∈ l, J.Eqv Θ (σ p.1) (p.2.sub σ)) → ∃ asg', merge T asg l = some asg' ∧ Sat J Θ σ asg'
  | [], asg, hs, _ => ⟨asg, rfl, hs⟩
  | (i, t) :: l, asg, hs, h => by
    unfold merge
    split
    · exact merge_ok hT hσ l hs fun p hp => h p (List.mem_cons_of_mem _ hp)
    · obtain ⟨asg₁, e, s⟩ := (unify_ok hT hσ depth).1 false asg (.hole i) t hs (h _ (List.mem_cons_self ..))
      rw [e]
      exact merge_ok hT hσ l s fun p hp => h p (List.mem_cons_of_mem _ hp)

end Completion
