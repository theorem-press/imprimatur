/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Completion.Model

/-!
# What the page says is a completion

`least` says that no completion of a reading has fewer conversions than the one that
`decode` finds. Here that one is typed, by the rules, with conversion for equality: so
it is a completion itself, and the least.
-/

namespace Completion

variable {T : Table}

/-! ## Deciding conversion -/

/-- Unfold everywhere, until nothing changes or the fuel is out. -/
def unfolded (T : Table) : Nat → Term → Term
  | 0, t => t
  | n + 1, t => let t' := dev T t; if t' = t then t else unfolded T n t'

theorem unfolded_steps (hT : T.Sane) : ∀ n (t : Term), Steps T t (unfolded T n t)
  | 0, _ => .refl
  | n + 1, t => by
    unfold unfolded; dsimp only
    split
    · exact .refl
    · exact .step ((Par.refl t).dev hT) (unfolded_steps hT n _)

/-- Whether nothing in the term unfolds. -/
def still (T : Table) : Term → Bool
  | .const n => ((T.const n).bind (·.value)).isNone
  | .app f a => !(f matches .lam ..) && !(f matches .sort) && still T f && still T a
  | .lam d b | .pi _ d b => still T d && still T b
  | .proj s i e => still T e && (fieldOf T s i e e).isNone
  | .asc t e => still T t && still T e
  | _ => true

theorem still_ok (t : Term) : still T t = true → Still T t := by
  induction t with
  | const n =>
    intro h m hm
    cases hm with
    | const => rfl
    | delta hn hv => simp [still, hn, hv] at h
  | app f a hf ha =>
    intro h m hm
    simp only [still, Bool.and_eq_true] at h
    cases hm with
    | app h1 h2 => rw [hf h.1.2 _ h1, ha h.2 _ h2]
    | beta => simp at h
    | level => simp at h
  | lam d b hd hb =>
    intro h m hm
    simp only [still, Bool.and_eq_true] at h
    cases hm with | lam h1 h2 => rw [hd h.1 _ h1, hb h.2 _ h2]
  | pi c d b hd hb =>
    intro h m hm
    simp only [still, Bool.and_eq_true] at h
    cases hm with | pi h1 h2 => rw [hd h.1 _ h1, hb h.2 _ h2]
  | asc c d hd hb =>
    intro h m hm
    simp only [still, Bool.and_eq_true] at h
    cases hm with | asc h1 h2 => rw [hd h.1 _ h1, hb h.2 _ h2]
  | proj s i e he =>
    intro h m hm
    simp only [still, Bool.and_eq_true] at h
    cases hm with
    | proj h1 => rw [he h.1 _ h1]
    | field h1 hc hn hv =>
      exfalso
      have := he h.1 _ h1; subst this
      unfold fieldOf at h
      rw [hc] at h
      simp [hn, hv] at h
  | _ => intro _ m hm; cases hm; rfl

/-- How deep the validator computes. -/
def deep : Nat := 60

/-- Whether two terms are found to be convertible. -/
def conv (T : Table) (a b : Term) : Bool := a == b || unfolded T deep a == unfolded T deep b

theorem conv_ok (hT : T.Sane) {a b : Term} (h : conv T a b = true) : Conv' T a b := by
  unfold conv at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · subst h; exact ⟨a, .refl, .refl⟩
  · exact ⟨_, unfolded_steps hT deep a, by rw [h]; exact unfolded_steps hT deep b⟩

/-- The same for types, which must unfold to an end. -/
def convType (T : Table) (a b : Term) : Bool :=
  let n := unfolded T deep a
  n == unfolded T deep b && still T n

theorem convType_ok (hT : T.Sane) {a b : Term} (h : convType T a b = true) : (conversion hT).TEq [] a b := by
  unfold convType at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨⟨_, unfolded_steps hT deep a, by rw [h.1]; exact unfolded_steps hT deep b⟩, _, unfolded_steps hT deep a, still_ok _ h.2⟩

/-- What is found to be a sort is one, at some level: conversion does not tell the levels
apart. -/
theorem sorted_conv (hT : T.Sane) {a : Term} (h : convType T a .sort = true) : (conversion hT).Sorted [] a := by
  have h := convType_ok hT h
  exact ⟨.const T.lzero, h.1.trans hT ⟨.sort, .refl, .one .level⟩, h.2⟩

/-! ## Typing a completion -/

/-- Whether `u` is an instance of `d` that the document gives. -/
def given (T : Table) (Γ : Scope) (d u : Term) : Bool :=
  (Γ.any fun (x, t) => decide (x < quiet) && convType T t d && conv T (.free x) u) ||
  T.insts.any fun (g, t) =>
    let m := d.top
    match unify T depth true {} d (g.mapHoles fun j => .hole (m + j)) with
    | none => false
    | some asg =>
      let ρ := fun j => let v := fill asg depth (.hole (m + j)); if v.closed then v else .sort
      convType T d (g.sub ρ) && conv T u (t.sub ρ)

theorem given_ok (hT : T.Sane) {Γ : Scope} {d u : Term} (h : given T Γ d u = true) : Inst (conversion hT) [] Γ d u := by
  unfold given at h
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Prod.exists] at h
  rcases h with ⟨x, t, hx, ⟨hq, h1⟩, h2⟩ | ⟨g, t, hg, h⟩
  · exact .scope x t hx (of_decide_eq_true hq) (convType_ok hT h1) (conv_ok hT h2)
  · split at h
    · cases h
    · simp only [Bool.and_eq_true] at h
      refine .table g t _ hg (fun i => ?_) (convType_ok hT h.1) (conv_ok hT h.2)
      split
      · next h => exact h
      · rfl

/-- What typing a part gives: its type, and its conversions. -/
abbrev Typed := Option (Term × List Site)

/-- A function's type, unfolded until it is seen. -/
def asPi (T : Table) (F : Term) : Option (Kind × Term × Term) :=
  match unfolded T deep F with
  | .pi k d r => if still T (.pi k d r) then some (k, d, r) else none
  | _ => none

/-- Type a term that may be converted, at most `k` times: `self` types it as it is. -/
def through (T : Table) (Γ : Scope) (path : List Nat) (self : Term → Typed) : Nat → Term → Typed
  | 0, u => self u
  | k + 1, u => match self u with
    | some r => some r
    | none => T.convs.findSome? fun c =>
      if u.head = .const c.fn && u.args.length = c.args && (u.args.all fun v => v.closed) then do
        let K ← T.const c.fn
        let (ds, R) ← Term.given u.args K.type
        let t ← u.args[c.at_]?
        let (_, S) ← ds[c.at_]?
        let (A, C) ← through T Γ path self k t
        if convType T A S && (ds.zip u.args).all fun ((q, g), v) => q != .inst || given T Γ g v
          then some (R, ⟨path, c.fn⟩ :: C) else none
      else none

/-- What a reading denotes with no conversion. -/
def Reading.told (σ : Nat → Term) : Reading → Term
  | .free x => .free x
  | .const c => .const c
  | .sort => .sort
  | .num n => .num n
  | .str s => .str s
  | .gap i => σ i
  | .hid f i => .app (f.told σ) (σ i)
  | .app f a => .app (f.told σ) (a.told σ)
  | .lam x d b => .lamOf x (d.told σ) (b.told σ)
  | .pi k x d b => .piOf k x (d.told σ) (b.told σ)
  | .imp k d b => .pi k (d.told σ) (b.told σ)
  | .asc _ e => e.told σ

/-- Type the term `t` as a completion of the reading, by the rules. `σ` fills the holes. -/
def typed (T : Table) (σ : Nat → Term) : Reading → Scope → List Nat → Term → Typed
  | .free x, Γ, _, t => if t = .free x then (Γ.find x).bind fun A => if A.closed then some (A, []) else none else none
  | .const c, _, _, t => if t = .const c then (T.const c).bind fun k => if k.type.closed then some (k.type, []) else none else none
  | .sort, _, _, t => if t = .sort then some (T.sortType, []) else none
  | .num n, _, _, t => if t = .num n then some (.const T.nat, []) else none
  | .str s, _, _, t => if t = .str s then some (.const T.string, []) else none
  | .gap i, _, _, t => if t = σ i then some (T.prop, []) else none
  | .hid f i, Γ, path, .app g u => do
    if u = σ i then
      let (F, C) ← typed T σ f Γ (2 :: path) g
      let (k, d, r) ← asPi T F
      let A := r.inst u
      if A.closed && (k != .inst || given T Γ d u) then some (A, C) else none
    else none
  | .app f a, Γ, path, .app g u => do
    let (F, C) ← typed T σ f Γ (2 :: path) g
    let (_, d, r) ← asPi T F
    let (S, D) ← through T Γ (3 :: path) (typed T σ a Γ (3 :: path)) (allow T f) u
    let A := r.inst u
    if convType T S d && u.closed && d.closed && A.closed then some (A, C ++ D) else none
  | .lam x d b, Γ, path, .lam (.asc (.free y) e) u => do
    let (S, C) ← typed T σ d Γ (0 :: path) e
    let (B, D) ← typed T σ b ((x, e) :: Γ) (1 :: path) u
    if y = x && convType T S .sort then some (.pi .plain e (B.close x), C ++ D) else none
  | .pi k x d b, Γ, path, .pi q (.asc (.free y) e) u => do
    let (S, C) ← typed T σ d Γ (0 :: path) e
    let (B, D) ← typed T σ b ((x, e) :: Γ) (1 :: path) u
    if y = x && q = k && convType T S .sort && convType T B .sort then some (T.prop, C ++ D) else none
  | .imp k d b, Γ, path, .pi q e u => do
    let (S, C) ← typed T σ d Γ (0 :: path) e
    let (B, D) ← typed T σ b Γ (1 :: path) u
    if q = k && convType T S .sort && convType T B .sort then some (T.prop, C ++ D) else none
  | .asc d e, Γ, path, u => do
    let t := d.told σ
    let (S, C) ← typed T σ d Γ (0 :: path) t
    let (A, D) ← through T Γ (1 :: path) (typed T σ e Γ (1 :: path)) convs u
    if convType T S .sort && convType T A t then some (t, C ++ D) else none
  | _, _, _, _ => none

/-- Whether what `decode` finds is a completion, by the rules. -/
def Way.valid (T : Table) (Γ : Scope) (e : Reading) (τ : Option Term) (w : Way) : Bool :=
  let σ := fun i => fill w.asg depth (.hole i)
  let t := fill w.asg depth w.term
  match τ with
  | some τ => match through T Γ [] (typed T σ e Γ []) hidden t with
    | some (A, C) => within C w.sites && within w.sites C && convType T A τ
    | none => false
  | none => match typed T σ e Γ [] t with
    | some (_, C) => within C w.sites && within w.sites C
    | none => false

/-! ## It is right -/

theorem Conv'.kinds {k k' : Kind} {d d' r r' : Term} (h : Conv' T (.pi k d r) (.pi k' d' r')) : k = k' := by
  obtain ⟨c, h1, h2⟩ := h
  obtain ⟨e, s, e1, _, _⟩ := h1.pi
  obtain ⟨e', s', e2, _, _⟩ := h2.pi
  rw [e1] at e2; cases e2; rfl

theorem asPi_ok (hT : T.Sane) {F : Term} {k : Kind} {d r : Term} (h : asPi T F = some (k, d, r)) :
    (conversion hT).TEq [] F (.pi k d r) ∧ Conv' T F (.pi k d r) := by
  unfold asPi at h
  split at h
  · next k' d' r' he =>
    split at h
    · next hs =>
      cases h
      have st := unfolded_steps hT deep F
      rw [he] at st
      exact ⟨⟨⟨_, st, .refl⟩, _, st, still_ok _ hs⟩, ⟨_, st, .refl⟩⟩
    · cases h
  · cases h

theorem Inst.conv {J : Equality T} {Θ Γ : Scope} {d d' u : Term} (e : J.Eqv Θ d d') (h : Inst J Θ Γ d u) : Inst J Θ Γ d' u := by
  cases h with
  | scope x t hx hq h1 h2 => exact .scope x t hx hq (J.tsymm (J.resp e (J.tsymm h1))) h2
  | table g t ρ hg hρ h1 h2 => exact .table g t ρ hg hρ (J.resp e h1) h2

/-- What `through` finds: a completion, and the conversions that lead from it. -/
theorem through_ok (hT : T.Sane) {Γ : Scope} {path : List Nat} {self : Term → Typed} {P : Term → Term → List Site → Prop}
    (hs : ∀ u A C, self u = some (A, C) → P u A C) : ∀ (k : Nat) (u R : Term) (D : List Site), through T Γ path self k u = some (R, D) →
    ∃ s S C, P s S C ∧ ∀ d, (conversion hT).TEq [] R d → Converted (conversion hT) [] Γ path d k s S C u D := by
  -- with the conversions that are still to come, so that one more may be put at the end
  suffices ∀ (k : Nat) (u R : Term) (D : List Site), through T Γ path self k u = some (R, D) →
      ∃ s S C j, P s S C ∧ j ≤ k ∧ ∀ d m u' D', Converted (conversion hT) [] Γ path d m u R D u' D' → Converted (conversion hT) [] Γ path d (m + j) s S C u' D' by
    intro k u R D h
    obtain ⟨s, S, C, j, hp, hj, hc⟩ := this k u R D h
    refine ⟨s, S, C, hp, fun d hd => ?_⟩
    have := hc d (k - j) u D (.done hd)
    rwa [show k - j + j = k by omega] at this
  intro k
  induction k with
  | zero => intro u R D h; exact ⟨u, R, D, 0, hs _ _ _ h, Nat.le_refl _, fun d m u' D' h => h⟩
  | succ k ih =>
    intro u R D h
    unfold through at h
    split at h
    · next r hr => cases h; exact ⟨u, R, D, 0, hs _ _ _ hr, Nat.zero_le _, fun d m u' D' h => h⟩
    · obtain ⟨c, hc, h⟩ := List.exists_of_findSome?_eq_some h
      split at h
      · next hg =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
        obtain ⟨K, hK, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨ds, R'⟩, hds, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨q, S'⟩, hS, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨A, C⟩, hA, h⟩ := Option.bind_eq_some_iff.mp h
        dsimp only at h
        split at h
        · next hv =>
          cases h
          simp only [Bool.and_eq_true] at hv
          obtain ⟨s, S, C₀, j, hp, hj, hcont⟩ := ih t A C hA
          refine ⟨s, S, C₀, j + 1, hp, by omega, fun d m u' D' hcv => ?_⟩
          have hu : (Term.const c.fn).apps u.args = u := by
            conv => rhs; rw [← Term.head_apps u]
            rw [hg.1.1]
          have := hcont d (m + 1) u' D' (.step c K u.args ds R q S' hc hK hg.1.2 (fun v hv => List.all_eq_true.mp hg.2 v hv) hds (apps_closed u.args _ rfl fun v hv => List.all_eq_true.mp hg.2 v hv) ht hS (convType_ok hT hv.1)
            (fun i g v hg' hv' => by
              have hz : (ds.zip u.args)[i]? = some ((Kind.inst, g), v) := by rw [List.getElem?_zip_eq_some]; exact ⟨hg', hv'⟩
              have := List.all_eq_true.mp hv.2 _ (List.mem_of_getElem? hz)
              exact given_ok hT (by simpa using this)) (by rw [hu]; exact hcv))
          rwa [show m + (j + 1) = m + 1 + j by omega]
        · cases h
      · cases h

theorem typed_ok (hT : T.Sane) {σ : Nat → Term} (hσ : Closed σ) (e : Reading) : ∀ (Γ : Scope) (path : List Nat) (t A : Term) (C : List Site),
    typed T σ e Γ path t = some (A, C) → Completes (conversion hT) [] σ Γ e path t A C := by
  induction e with
  | free x =>
    intro Γ path t A C h
    unfold typed at h
    split at h
    · next ht =>
      subst ht
      obtain ⟨B, hB, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · next hc => cases h; exact .free hc (fun B' h' => by rw [hB] at h'; cases h'; rfl) rfl
      · cases h
    · cases h
  | const c =>
    intro Γ path t A C h
    unfold typed at h
    split at h
    · next ht =>
      subst ht
      obtain ⟨B, hB, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · next hc => cases h; exact .const hc (fun B' h' => by rw [hB] at h'; cases h'; rfl) rfl
      · cases h
    · cases h
  | sort => intro Γ path t A C h; unfold typed at h; split at h; · next ht => subst ht; cases h; exact .sort rfl
            cases h
  | num n => intro Γ path t A C h; unfold typed at h; split at h; · next ht => subst ht; cases h; exact .num rfl
             cases h
  | str n => intro Γ path t A C h; unfold typed at h; split at h; · next ht => subst ht; cases h; exact .str rfl
             cases h
  | gap i => intro Γ path t A C h; unfold typed at h; split at h; · next ht => subst ht; cases h; exact .gap rfl (hσ i)
             cases h
  | hid f i hf =>
    intro Γ path t A C h
    cases t with
    | app g u =>
      unfold typed at h
      split at h
      · next hu =>
        subst hu
        obtain ⟨⟨F, C'⟩, hF, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨k, d, r⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
        dsimp only at h
        split at h
        · next hc =>
          cases h
          simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hc
          obtain ⟨h1, h2⟩ := asPi_ok hT hp
          refine .hid k d r (hf _ _ _ _ _ hF) h1 (hσ i) hc.1 (fun d' r' h' => ?_)
            (show (Term.app _ _).closed = true by simp only [Term.closed, Bool.and_eq_true]; exact ⟨(Completes.closed hσ (hf _ _ _ _ _ hF)).1, hσ i⟩)
          have h3 : Conv' T (.pi k d r) (.pi .inst d' r') := h2.symm.trans hT h'.1
          have hk := h3.kinds
          rcases hc.2 with h4 | h4
          · exact absurd hk h4
          · exact (given_ok hT h4).conv h3.pi.1
        · cases h
      · cases h
    | _ => cases h
  | app f a hf ha =>
    intro Γ path t A C h
    cases t with
    | app g u =>
      unfold typed at h
      obtain ⟨⟨F, C'⟩, hF, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨k, d, r⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨S, D⟩, hS, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true] at hc
        obtain ⟨s, S', C₁, h1, h2⟩ := through_ok hT (P := fun u A C => Completes (conversion hT) [] σ Γ a (3 :: path) u A C) (ha Γ (3 :: path)) _ _ _ _ hS
        exact .app k d r (hf _ _ _ _ _ hF) (asPi_ok hT hp).1 h1 (h2 d (convType_ok hT hc.1.1.1)) hc.1.1.2 hc.1.2 hc.2
          (show (Term.app _ _).closed = true by simp only [Term.closed, Bool.and_eq_true]; exact ⟨(Completes.closed hσ (hf _ _ _ _ _ hF)).1, hc.1.1.2⟩)
      · cases h
    | _ => cases h
  | lam x d b hd hb =>
    intro Γ path t A C h
    match t, h with
    | .lam (.asc (.free y) e) u, h =>
      unfold typed at h
      obtain ⟨⟨S, C'⟩, hS, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨B, D⟩, hB, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨rfl, hc⟩ := hc
        exact .lam (hd _ _ _ _ _ hS) (sorted_conv hT hc) (hb _ _ _ _ _ hB) rfl
          (show (Term.lamOf _ _ _).closed = true by have a := (Completes.closed hσ (hd _ _ _ _ _ hS)).1; have b := Term.closed_mono (Completes.closed hσ (hb _ _ _ _ _ hB)).1 (Nat.zero_le 1); simp [Term.lamOf, Term.closed, a, b])
      · cases h
  | pi k x d b hd hb =>
    intro Γ path t A C h
    match t, h with
    | .pi q (.asc (.free y) e) u, h =>
      unfold typed at h
      obtain ⟨⟨S, C'⟩, hS, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨B, D⟩, hB, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨rfl, rfl⟩, hc⟩, hc'⟩ := hc
        exact .pi (.const T.lzero) (hd _ _ _ _ _ hS) (sorted_conv hT hc) (hb _ _ _ _ _ hB) (sorted_conv hT hc') rfl rfl
          (show (Term.piOf _ _ _ _).closed = true by have a := (Completes.closed hσ (hd _ _ _ _ _ hS)).1; have b := Term.closed_mono (Completes.closed hσ (hb _ _ _ _ _ hB)).1 (Nat.zero_le 1); simp [Term.piOf, Term.closed, a, b])
      · cases h
  | imp k d b hd hb =>
    intro Γ path t A C h
    match t, h with
    | .pi q e u, h =>
      unfold typed at h
      obtain ⟨⟨S, C'⟩, hS, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨B, D⟩, hB, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨rfl, hc⟩, hc'⟩ := hc
        exact .imp (.const T.lzero) (hd _ _ _ _ _ hS) (sorted_conv hT hc) (hb _ _ _ _ _ hB) (sorted_conv hT hc') rfl
          (show (Term.pi _ _ _).closed = true by have a := (Completes.closed hσ (hd _ _ _ _ _ hS)).1; have b := Term.closed_mono (Completes.closed hσ (hb _ _ _ _ _ hB)).1 (Nat.zero_le 1); simp [Term.closed, Term.closed, a, b])
      · cases h
  | asc d e hd he =>
    intro Γ path t A C h
    unfold typed at h
    obtain ⟨⟨S, C'⟩, hS, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨B, D⟩, hB, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · next hc =>
      cases h
      simp only [Bool.and_eq_true] at hc
      obtain ⟨s, S', C₁, h1, h2⟩ := through_ok hT (P := fun u A C => Completes (conversion hT) [] σ Γ e (1 :: path) u A C) (he Γ (1 :: path)) _ _ _ _ hB
      exact .asc (hd _ _ _ _ _ hS) (sorted_conv hT hc.1) h1 (h2 _ (convType_ok hT hc.2))
        (Converted.closed (h2 _ (convType_ok hT hc.2)) (Completes.closed hσ h1).1)
    · cases h

theorem Way.valid_ok (hT : T.Sane) {Γ : Scope} {e : Reading} {τ : Option Term} {w : Way} (h : w.valid T Γ e τ = true) :
    ∃ σ C, Closed σ ∧ Reads (conversion hT) [] σ Γ e τ (fill w.asg depth w.term) C ∧ Among C w.sites ∧ Among w.sites C := by
  unfold Way.valid at h
  dsimp only at h
  have hσ : Closed fun i => fill w.asg depth (.hole i) := fun i => fill_closed depth _ rfl
  split at h
  · next τ =>
    split at h
    · next A C hA =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨s, S, C₁, h1, h2⟩ := through_ok hT (P := fun u A C => Completes (conversion hT) [] _ Γ e [] u A C) (typed_ok hT hσ e Γ []) _ _ _ _ hA
      exact ⟨_, C, hσ, ⟨s, S, C₁, h1, h2 τ (convType_ok hT h.2)⟩, within_iff.mp h.1.1, within_iff.mp h.1.2⟩
    · cases h
  · split at h
    · next A C hA =>
      simp only [Bool.and_eq_true] at h
      exact ⟨_, C, hσ, ⟨_, A, C, typed_ok hT hσ e Γ [] _ _ _ hA, rfl, rfl⟩, within_iff.mp h.1, within_iff.mp h.2⟩
    · cases h

/-- What the check asks in full: the statement is what the page says, and that follows
the rules. -/
def passes (T : Table) (Γ : Scope) (e : Reading) (s : Term) (τ : Option Term) : Bool :=
  match decode T Γ e τ with
  | .ok w => same T w.asg 10000 false w.term s && w.valid T Γ e τ
  | .error _ => false

/-- **The page determines the statement.** Nothing is assumed of Lean. Where `passes`
holds, there is a term `t` that is the statement; it completes the formula's reading, by
the rules, with conversion for equality; and it is the only one that does, but for proofs:
any other is `t`, and has its conversions. -/
theorem page_determines (hS : T.Sane) (hT : T.Clean) {Γ : Scope} {e : Reading} {s : Term} {τ : Option Term} (hp : Plain Γ τ)
    (h : passes T Γ e s τ = true) :
    ∃ w, decode T Γ e τ = .ok w ∧ same T w.asg 10000 false w.term s = true ∧
      (∃ σ C, Closed σ ∧ Reads (conversion hS) [] σ Γ e τ (fill w.asg depth w.term) C ∧ Among C w.sites ∧ Among w.sites C) ∧
      (fill w.asg depth w.term).open_ T = [] ∧
      ∀ σ t C, Closed σ → Reads (conversion hS) [] σ Γ e τ t C →
        Among w.sites C ∧ ∃ σ', Closed σ' ∧ Conv' T t ((fill w.asg depth w.term).sub σ') := by
  unfold passes at h
  split at h
  · next w hw =>
    simp only [Bool.and_eq_true] at h
    exact ⟨w, hw, h.1, Way.valid_ok hS h.2, least (J := conversion hS) (Θ := []) hT hp (fun _ _ _ => .refl _) hw⟩
  · cases h

end Completion
