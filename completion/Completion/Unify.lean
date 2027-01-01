/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Completion.Rules

/-!
# Unification refuses nothing that is equal
-/

namespace Completion

open Std (HashMap)

/-! ## Substitution -/

theorem Term.closed_mono {t : Term} : ∀ {k j}, t.closed k = true → k ≤ j → t.closed j = true := by
  induction t with
  | var i => intro k j h hj; simp only [Term.closed, decide_eq_true_eq] at *; omega
  | app f a hf ha => intro k j h hj; simp only [Term.closed, Bool.and_eq_true] at *; exact ⟨hf h.1 hj, ha h.2 hj⟩
  | lam d b hd hb => intro k j h hj; simp only [Term.closed, Bool.and_eq_true] at *; exact ⟨hd h.1 hj, hb h.2 (by omega)⟩
  | pi c d b hd hb => intro k j h hj; simp only [Term.closed, Bool.and_eq_true] at *; exact ⟨hd h.1 hj, hb h.2 (by omega)⟩
  | proj s i e he => intro k j h hj; simp only [Term.closed] at *; exact he h hj
  | asc t e ht he => intro k j h hj; simp only [Term.closed, Bool.and_eq_true] at *; exact ⟨ht h.1 hj, he h.2 hj⟩
  | _ => intros; rfl

theorem Term.inst_closed {t v : Term} : ∀ {k}, t.closed k = true → t.inst v k = t := by
  induction t with
  | var i =>
    intro k h; simp only [Term.closed, decide_eq_true_eq] at h
    simp only [Term.inst]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  | app f a hf ha => intro k h; simp only [Term.closed, Bool.and_eq_true] at h; simp only [Term.inst, hf h.1, ha h.2]
  | lam d b hd hb => intro k h; simp only [Term.closed, Bool.and_eq_true] at h; simp only [Term.inst, hd h.1, hb h.2]
  | pi c d b hd hb => intro k h; simp only [Term.closed, Bool.and_eq_true] at h; simp only [Term.inst, hd h.1, hb h.2]
  | proj s i e he => intro k h; simp only [Term.closed] at h; simp only [Term.inst, he h]
  | asc t e ht he => intro k h; simp only [Term.closed, Bool.and_eq_true] at h; simp only [Term.inst, ht h.1, he h.2]
  | _ => intros; rfl

/-- What a filling must be: each hole's term has no loose variable. -/
def Closed (σ : Nat → Term) : Prop := ∀ i, (σ i).closed = true

theorem Term.sub_inst {σ : Nat → Term} (hσ : Closed σ) (t v : Term) : ∀ k, (t.inst v k).sub σ = (t.sub σ).inst (v.sub σ) k := by
  induction t with
  | var i =>
    intro k; simp only [Term.sub, Term.inst, Term.mapHoles]
    split
    · rfl
    · split <;> rfl
  | hole i => intro k; exact (Term.inst_closed (Term.closed_mono (hσ i) (by omega))).symm
  | app f a hf ha => intro k; simp only [Term.sub, Term.inst, Term.mapHoles] at *; rw [hf, ha]
  | lam d b hd hb => intro k; simp only [Term.sub, Term.inst, Term.mapHoles] at *; rw [hd, hb]
  | pi c d b hd hb => intro k; simp only [Term.sub, Term.inst, Term.mapHoles] at *; rw [hd, hb]
  | proj s i e he => intro k; simp only [Term.sub, Term.inst, Term.mapHoles] at *; rw [he]
  | asc t e ht he => intro k; simp only [Term.sub, Term.inst, Term.mapHoles] at *; rw [ht, he]
  | _ => intros; rfl

theorem Term.sub_congr {σ τ : Nat → Term} (t : Term) : (∀ i, i < t.top → σ i = τ i) → t.sub σ = t.sub τ := by
  induction t with
  | hole i => intro h; exact h i (by simp [Term.top])
  | app f a hf ha =>
    intro h; simp only [Term.sub, Term.mapHoles, Term.top] at *
    rw [hf fun i hi => h i (by omega), ha fun i hi => h i (by omega)]
  | lam d b hd hb =>
    intro h; simp only [Term.sub, Term.mapHoles, Term.top] at *
    rw [hd fun i hi => h i (by omega), hb fun i hi => h i (by omega)]
  | pi c d b hd hb =>
    intro h; simp only [Term.sub, Term.mapHoles, Term.top] at *
    rw [hd fun i hi => h i (by omega), hb fun i hi => h i (by omega)]
  | proj s i e he => intro h; simp only [Term.sub, Term.mapHoles, Term.top] at *; rw [he h]
  | asc t e ht he =>
    intro h; simp only [Term.sub, Term.mapHoles, Term.top] at *
    rw [ht fun i hi => h i (by omega), he fun i hi => h i (by omega)]
  | _ => intros; rfl

theorem Term.sub_hole (t : Term) : t.sub .hole = t := by
  induction t <;> simp_all [Term.sub, Term.mapHoles]

theorem Term.sub_none {σ : Nat → Term} {t : Term} (h : t.top = 0) : t.sub σ = t := by
  rw [Term.sub_congr (τ := .hole) t fun i hi => by omega, Term.sub_hole]

theorem Term.sub_sub (σ : Nat → Term) (f : Nat → Term) (t : Term) : (t.mapHoles f).sub σ = t.sub fun i => (f i).sub σ := by
  induction t <;> simp_all [Term.sub, Term.mapHoles]

theorem Term.sub_apps (σ : Nat → Term) (as : List Term) : ∀ f : Term, (f.apps as).sub σ = (f.sub σ).apps (as.map (Term.sub σ)) := by
  induction as with
  | nil => intro f; rfl
  | cons a as ih => intro f; exact ih (.app f a)

theorem Term.args_go (t : Term) : ∀ acc, Term.args.go t acc = t.args ++ acc := by
  induction t with
  | app f a hf ha =>
    intro acc
    show Term.args.go f (a :: acc) = Term.args.go f [a] ++ acc
    rw [hf, hf [a]]; simp
  | _ => intro acc; rfl

theorem Term.args_app (f a : Term) : (Term.app f a).args = f.args ++ [a] := by
  show Term.args.go f [a] = _
  rw [Term.args_go]

theorem Term.head_apps (t : Term) : t.head.apps t.args = t := by
  induction t with
  | app f a hf ha =>
    rw [Term.args_app]
    show Term.apps f.head (f.args ++ [a]) = _
    simp only [Term.apps, List.foldl_append] at *
    rw [hf]; rfl
  | _ => rfl

/-! ## Assignments -/

variable {T : Table} {J : Equality T} {σ : Nat → Term} {Γ : Scope}

/-- What is equal to something is typed. -/
theorem Equality.left (J : Equality T) {a b : Term} (h : J.Eqv Γ a b) : J.Eqv Γ a a := J.trans h (J.symm h)

/-- What something is equal to is typed. -/
theorem Equality.right (J : Equality T) {a b : Term} (h : J.Eqv Γ a b) : J.Eqv Γ b b := J.trans (J.symm h) h

/-- Equal if either is typed. This relates every term to itself, typed or not. -/
def Equality.Weak (J : Equality T) (Γ : Scope) (a b : Term) : Prop := J.Eqv Γ a a ∨ J.Eqv Γ b b → J.Eqv Γ a b

theorem Equality.Weak.refl (J : Equality T) (a : Term) : J.Weak Γ a a := fun h => h.elim id id

theorem Equality.Weak.of {a b : Term} (h : J.Eqv Γ a b) : J.Weak Γ a b := fun _ => h

theorem Equality.Weak.symm {a b : Term} (h : J.Weak Γ a b) : J.Weak Γ b a := fun w => J.symm (h w.symm)

theorem Equality.Weak.trans {a b c : Term} (h : J.Weak Γ a b) (h' : J.Weak Γ b c) : J.Weak Γ a c := fun w =>
  w.elim (fun w => have e := h (.inl w); J.trans e (h' (.inl (J.right e))))
    fun w => have e := h' (.inr w); J.trans (h (.inr (J.left e))) e

/-- One step, and then the rest, of what the step gave. -/
theorem Equality.next (J : Equality T) {a b c : Term} (s : J.Eqv Γ a b) (k : J.Eqv Γ b b → J.Eqv Γ b c) : J.Eqv Γ a c :=
  J.trans s (k (J.right s))

/-- What an assignment says holds of `σ`. -/
def Sat (J : Equality T) (Γ : Scope) (σ : Nat → Term) (asg : Asg) : Prop :=
  ∀ i v, asg.map[i]? = some v → J.Weak Γ (σ i) (v.sub σ)

theorem Sat.set {asg : Asg} (h : Sat J Γ σ asg) {i : Nat} {v : Term} (hv : J.Weak Γ (σ i) (v.sub σ)) : Sat J Γ σ (asg.set i v) := by
  unfold Asg.set
  split
  · intro j w hw
    simp only [HashMap.getElem?_insert] at hw
    split at hw
    · next e => cases hw; rw [← eq_of_beq e]; exact hv
    · exact h j w hw
  · exact h

/-- The head of a typed application is typed. -/
theorem Equality.head (J : Equality T) : ∀ (as : List Term) {f : Term}, J.Eqv Γ (f.apps as) (f.apps as) → J.Eqv Γ f f
  | [], _, h => h
  | a :: as, f, h => J.fn (Equality.head J as (f := .app f a) h)

theorem Equality.apps (J : Equality T) (as : List Term) : ∀ {f f' : Term}, J.Eqv Γ f f' → J.Eqv Γ (f.apps as) (f.apps as) → J.Eqv Γ (f.apps as) (f'.apps as) := by
  induction as with
  | nil => intro f f' h _; exact h
  | cons a as ih =>
    intro f f' h w
    have hfa : J.Eqv Γ (.app f a) (.app f a) := J.head as w
    exact ih (J.app h (J.arg hfa) hfa) w

theorem fill_eqv {asg : Asg} (h : Sat J Γ σ asg) : ∀ n (t : Term), J.Eqv Γ (t.sub σ) (t.sub σ) → J.Eqv Γ (t.sub σ) ((fill asg n t).sub σ)
  | 0, _, w => w
  | n + 1, t, w => by
    unfold fill
    rw [Term.sub_sub]
    refine J.fills t (fun i hi => ?_) w
    have wi := J.filler t w i hi
    split
    · next v hv => have e := h i v hv (.inl wi); exact J.trans e (fill_eqv h n v (J.right e))
    · exact wi

/-- The same from the other side: if the term filled is typed, the term is. -/
theorem fill_back {asg : Asg} (h : Sat J Γ σ asg) : ∀ n (t : Term), J.Eqv Γ ((fill asg n t).sub σ) ((fill asg n t).sub σ) → J.Eqv Γ (t.sub σ) ((fill asg n t).sub σ)
  | 0, _, w => w
  | n + 1, t, w => by
    unfold fill at w ⊢
    rw [Term.sub_sub] at w ⊢
    refine J.symm (J.fills t (fun i hi => ?_) w)
    have wi := J.filler t w i hi
    cases hv : asg.map[i]? with
    | some v =>
      rw [hv] at wi
      have e := fill_back h n v wi
      exact J.symm (J.trans (h i v hv (.inr (J.left e))) e)
    | none => rw [hv] at wi; exact wi

theorem Term.head_sub {t : Term} (h : ∀ i, t.head ≠ .hole i) (σ : Nat → Term) :
    (t.sub σ).head = t.head.sub σ ∧ (t.sub σ).args = t.args.map (Term.sub σ) := by
  induction t with
  | hole i => exact absurd rfl (h i)
  | app f a hf ha =>
    have := hf h
    refine ⟨this.1, ?_⟩
    show (Term.app (f.sub σ) (a.sub σ)).args = _
    rw [Term.args_app, Term.args_app, this.2]; simp
  | _ => exact ⟨rfl, rfl⟩

theorem sub_closed (hσ : Closed σ) (t : Term) : ∀ k, t.closed k = true → (t.sub σ).closed k = true := by
  induction t with
  | hole i => intro k _; exact Term.closed_mono (hσ i) (Nat.zero_le _)
  | app g a hg ha => intro k h; simp only [Term.sub, Term.closed, Term.mapHoles, Bool.and_eq_true] at *; exact ⟨hg k h.1, ha k h.2⟩
  | lam d b hg ha => intro k h; simp only [Term.sub, Term.closed, Term.mapHoles, Bool.and_eq_true] at *; exact ⟨hg k h.1, ha _ h.2⟩
  | pi c d b hg ha => intro k h; simp only [Term.sub, Term.closed, Term.mapHoles, Bool.and_eq_true] at *; exact ⟨hg k h.1, ha _ h.2⟩
  | proj s i e he => intro k h; simp only [Term.sub, Term.closed, Term.mapHoles] at *; exact he k h
  | asc t e hg ha => intro k h; simp only [Term.sub, Term.closed, Term.mapHoles, Bool.and_eq_true] at *; exact ⟨hg k h.1, ha k h.2⟩
  | _ => intro k h; exact h

theorem Term.unused_closed (t : Term) : ∀ k j, t.closed k = true → k ≤ j → t.uses j = false := by
  induction t with
  | var i => intro k j h hj; simp only [Term.closed, decide_eq_true_eq] at h; simp only [Term.uses, decide_eq_false_iff_not]; omega
  | app f a hf ha => intro k j h hj; simp only [Term.closed, Bool.and_eq_true] at h; simp only [Term.uses, Bool.or_eq_false_iff]; exact ⟨hf k j h.1 hj, ha k j h.2 hj⟩
  | lam d b hf ha => intro k j h hj; simp only [Term.closed, Bool.and_eq_true] at h; simp only [Term.uses, Bool.or_eq_false_iff]; exact ⟨hf k j h.1 hj, ha _ _ h.2 (by omega)⟩
  | pi c d b hf ha => intro k j h hj; simp only [Term.closed, Bool.and_eq_true] at h; simp only [Term.uses, Bool.or_eq_false_iff]; exact ⟨hf k j h.1 hj, ha _ _ h.2 (by omega)⟩
  | proj s i e he => intro k j h hj; exact he k j h hj
  | asc t e hf ha => intro k j h hj; simp only [Term.closed, Bool.and_eq_true] at h; simp only [Term.uses, Bool.or_eq_false_iff]; exact ⟨hf k j h.1 hj, ha k j h.2 hj⟩
  | _ => intros; rfl

theorem Term.unused_sub (hσ : Closed σ) (t : Term) : ∀ k, t.uses k = false → (t.sub σ).uses k = false := by
  induction t with
  | hole i => intro k _; exact Term.unused_closed _ 0 k (hσ i) (Nat.zero_le _)
  | app f a hf ha => intro k h; simp only [Term.uses, Term.sub, Term.mapHoles, Bool.or_eq_false_iff] at *; exact ⟨hf k h.1, ha k h.2⟩
  | lam d b hf ha => intro k h; simp only [Term.uses, Term.sub, Term.mapHoles, Bool.or_eq_false_iff] at *; exact ⟨hf k h.1, ha _ h.2⟩
  | pi c d b hf ha => intro k h; simp only [Term.uses, Term.sub, Term.mapHoles, Bool.or_eq_false_iff] at *; exact ⟨hf k h.1, ha _ h.2⟩
  | proj s i e he => intro k h; exact he k h
  | asc t e hf ha => intro k h; simp only [Term.uses, Term.sub, Term.mapHoles, Bool.or_eq_false_iff] at *; exact ⟨hf k h.1, ha k h.2⟩
  | _ => intro k h; exact h

theorem whnf_eqv (hT : T.Clean) (hσ : Closed σ) {asg : Asg} (h : Sat J Γ σ asg) :
    ∀ n (t : Term), J.Eqv Γ (t.sub σ) (t.sub σ) → J.Eqv Γ (t.sub σ) ((whnf T asg n t).sub σ)
  | 0, _, w => w
  | n + 1, t, w => by
    have split_t : ∀ f : Term, t.head = f → t.sub σ = (f.sub σ).apps (t.args.map (Term.sub σ)) := by
      intro f hf
      conv => lhs; rw [← Term.head_apps t, hf]
      exact Term.sub_apps σ t.args f
    unfold whnf
    split
    · next i hi =>
      split
      · next v hv =>
        refine J.next ?_ (whnf_eqv hT hσ h n _)
        rw [split_t _ hi] at w ⊢
        rw [Term.sub_apps]
        exact J.apps _ (h i v hv (.inl (J.head _ w))) w
      · exact w
    · next d b hb =>
      split
      · next a as ha =>
        split
        · next hca =>
          refine J.next ?_ (whnf_eqv hT hσ h n _)
          rw [split_t _ hb] at w ⊢
          rw [Term.sub_apps, Term.sub_inst hσ]
          rw [ha] at w ⊢
          exact J.apps _ (J.beta _ _ _ (sub_closed hσ a 0 hca) (J.head _ w)) w
        · exact w
      · exact w
    · next c hc =>
      split
      · next v hv =>
        refine J.next ?_ (whnf_eqv hT hσ h n _)
        rw [split_t _ hc] at w ⊢
        rw [Term.sub_apps]
        cases hk : T.const c with
        | none => rw [hk] at hv; cases hv
        | some k =>
          rw [hk] at hv
          have hv : k.value = some v := hv
          rw [Term.sub_none (hT.value c k v hk hv).1]
          exact J.apps _ (J.delta hk hv (J.head _ w)) w
      · exact w
    · next s i e he =>
      rw [split_t _ he] at w
      have wp : J.Eqv Γ (.proj s i (e.sub σ)) (.proj s i (e.sub σ)) := J.head _ w
      have key : J.Eqv Γ (t.sub σ) (((Term.proj s i (whnf T asg n e)).sub σ).apps (t.args.map (Term.sub σ))) := by
        rw [split_t _ he]
        exact J.apps _ (J.proj (whnf_eqv hT hσ h n e (J.whole wp)) wp) w
      dsimp only
      split
      · next v hv =>
        refine J.trans key (J.next ?_ (whnf_eqv hT hσ h n _))
        rw [Term.sub_apps]
        refine J.apps _ ?_ (J.right key)
        split at hv
        · next c hc =>
          cases hk : T.ctor c with
          | none => rw [hk] at hv; cases hv
          | some m =>
            rw [hk] at hv
            have hv : (whnf T asg n e).args[m + i]? = some v := hv
            have hh := Term.head_sub (t := whnf T asg n e) (by intro j; rw [hc]; intro hj; cases hj) σ
            refine J.field (c := c) (n := m) (e := (whnf T asg n e).sub σ) (by rw [hh.1, hc]; rfl) hk ?_ (J.head _ (J.right key))
            rw [hh.2, List.getElem?_map, hv]; rfl
        · cases hv
      · rw [Term.sub_apps]; exact key
    · exact w

/-! ## Unification -/

theorem headOf_sub {t : Term} {h : Head} (ht : headOf T t = some h) (σ : Nat → Term) : headOf T (t.sub σ) = some h := by
  have hole : ∀ i, t.head ≠ .hole i := by
    intro i hi; unfold headOf at ht; rw [hi] at ht; cases ht
  unfold headOf at *
  rw [(Term.head_sub hole σ).1]
  split at ht
  · next e => rw [e]; exact ht
  · next e => rw [e]; exact ht
  · next e => rw [e]; exact ht
  · next e => rw [e]; exact ht
  · next s i e he =>
    rw [he]
    split at ht
    · next x hx =>
      have : (e.sub σ).head = .free x := by
        rw [(Term.head_sub (t := e) (by intro j; rw [hx]; intro c; cases c) σ).1, hx]; rfl
      show (match (e.sub σ).head with | .free x => some (Head.field s i x) | _ => none) = _
      rw [this]; exact ht
    · cases ht
  · cases ht

theorem args_sub {t : Term} {h : Head} (ht : headOf T t = some h) (σ : Nat → Term) : (t.sub σ).args = t.args.map (Term.sub σ) :=
  (Term.head_sub (by intro i hi; unfold headOf at ht; rw [hi] at ht; cases ht) σ).2

/-- Equality of types, or of terms. -/
def Rel (J : Equality T) (Γ : Scope) (type : Bool) (a b : Term) : Prop := if type then J.TEq Γ a b else J.Eqv Γ a b

theorem Rel.symm {type : Bool} {a b : Term} (h : Rel J Γ type a b) : Rel J Γ type b a := by
  cases type
  · exact J.symm h
  · exact J.tsymm h

theorem Rel.left {type : Bool} {a a' b : Term} (e : J.Eqv Γ a a') (h : Rel J Γ type a b) : Rel J Γ type a' b := by
  cases type
  · exact J.trans (J.symm e) h
  · exact J.resp e h

theorem Rel.both {type : Bool} {a a' b b' : Term} (e : J.Eqv Γ a a') (e' : J.Eqv Γ b b') (h : Rel J Γ type a b) : Rel J Γ type a' b' :=
  (((h.left e).symm).left e').symm

theorem Rel.eqv {type : Bool} {a b : Term} (h : Rel J Γ type a b) : J.Eqv Γ a b := by
  cases type
  · exact h
  · exact J.terms h

theorem unify_ok (hT : T.Clean) (hσ : Closed σ) : ∀ fuel,
    (∀ type asg a b, Sat J Γ σ asg → Rel J Γ type (a.sub σ) (b.sub σ) → ∃ asg', unify T fuel type asg a b = some asg' ∧ Sat J Γ σ asg') ∧
    (∀ ks asg xs ys, Sat J Γ σ asg →
      (∀ (i : Nat) (x y : Term), xs[i]? = some x → ys[i]? = some y → Rel J Γ (ks.getD i false) (x.sub σ) (y.sub σ)) →
      ∃ asg', unifyAll T fuel ks asg xs ys = some asg' ∧ Sat J Γ σ asg') := by
  intro fuel
  induction fuel with
  | zero => exact ⟨fun _ asg _ _ h _ => ⟨asg, by unfold unify; rfl, h⟩, fun _ asg _ _ h _ => ⟨asg, by unfold unifyAll; rfl, h⟩⟩
  | succ fuel ih =>
    obtain ⟨ih, ihs⟩ := ih
    constructor
    · intro type asg a b h hab
      have hab : Rel J Γ type ((whnf T asg depth (fill asg depth a)).sub σ) ((whnf T asg depth (fill asg depth b)).sub σ) :=
        hab.both (J.next (fill_eqv h depth a (J.left hab.eqv)) (whnf_eqv hT hσ h depth _)) (J.next (fill_eqv h depth b (J.right hab.eqv)) (whnf_eqv hT hσ h depth _))
      unfold unify
      dsimp only
      generalize whnf T asg depth (fill asg depth a) = a at hab ⊢
      generalize whnf T asg depth (fill asg depth b) = b at hab ⊢
      split
      · exact ⟨asg, rfl, h⟩
      · next hne =>
        split
        · next i b _ => exact ⟨_, rfl, h.set (.of hab.eqv)⟩
        · next i _ => exact ⟨_, rfl, h.set (.of (J.symm hab.eqv))⟩
        · next n m => exact absurd (by rw [J.num hab.eqv]) hne
        · next s t => exact absurd (by rw [J.str hab.eqv]) hne
        · split
          · next hh hh' ha hb =>
            have ha' := headOf_sub ha σ
            have hb' := headOf_sub hb σ
            split
            · next hty =>
              have heq : hh = hh' := by
                cases type with
                | true => exact J.clash hab ha' hb'
                | false => exact J.former hab.eqv ha' hb' (by simpa using hty)
              subst heq
              rw [ite_eq_left rfl]
              split
              · next =>
                rename_i k d r k' d' r' _ _ _ _
                have h1 : Rel J Γ type (d.sub σ) (d'.sub σ) := by
                  cases type with
                  | true => exact J.tdom hab
                  | false => exact J.dom hab
                obtain ⟨asg₁, e₁, s₁⟩ := ih type asg d d' h h1
                rw [e₁]
                dsimp only
                by_cases hu : (r.uses 0 || r'.uses 0) = true
                · rw [ite_eq_left hu]; exact ⟨asg₁, rfl, s₁⟩
                · rw [ite_eq_right hu]
                  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hu
                  have h2 : Rel J Γ type ((r.inst (.free (probe fuel))).sub σ) ((r'.inst (.free (probe fuel))).sub σ) := by
                    rw [Term.sub_inst hσ, Term.sub_inst hσ]
                    cases type with
                    | true => exact J.tcod hab (Term.unused_sub hσ r 0 hu.1) (Term.unused_sub hσ r' 0 hu.2) _
                    | false => exact J.cod hab (Term.unused_sub hσ r 0 hu.1) (Term.unused_sub hσ r' 0 hu.2) _
                  exact ih type asg₁ _ _ s₁ h2
              · split
                · exact ⟨asg, rfl, h⟩
                · next hpi =>
                  refine ihs _ asg _ _ h fun i x y hx hy => ?_
                  have hx' : (a.sub σ).args[i]? = some (x.sub σ) := by rw [args_sub ha σ, List.getElem?_map, hx]; rfl
                  have hy' : (b.sub σ).args[i]? = some (y.sub σ) := by rw [args_sub hb σ, List.getElem?_map, hy]; rfl
                  cases type with
                  | true =>
                    have := J.targs hab ha' hb' hpi i _ _ hx' hy'
                    simp only [ite_true]
                    cases hk : (kindsOf T _).getD i false with
                    | true => rw [hk] at this; exact this
                    | false => rw [hk] at this; exact this
                  | false => exact J.args hab ha' hb' (by simpa using hty) hpi i _ _ hx' hy'
            · exact ⟨asg, rfl, h⟩
          · exact ⟨asg, rfl, h⟩
    · intro ks asg xs ys h hall
      cases xs with
      | nil => exact ⟨asg, by unfold unifyAll; rfl, h⟩
      | cons x xs =>
        cases ys with
        | nil => exact ⟨asg, by unfold unifyAll; rfl, h⟩
        | cons y ys =>
          unfold unifyAll
          have h0 := hall 0 x y rfl rfl
          obtain ⟨asg₁, e₁, s₁⟩ := ih (ks.headD false) asg x y h (by cases ks <;> exact h0)
          rw [e₁]
          refine ihs ks.tail asg₁ xs ys s₁ fun i x' y' hx hy => ?_
          have := hall (i + 1) x' y' hx hy
          cases ks <;> simpa using this

end Completion
