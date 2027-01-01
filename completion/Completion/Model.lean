/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Completion.Reduce
import Completion.Determined

/-!
# The laws of equality hold together

`Equality` states what is assumed of Lean's equality. Here conversion is shown to have
all of it, so the assumptions do not contradict one another; and for conversion, the
theorems of `Determined.lean` hold with nothing assumed.
-/

namespace Completion

variable {T : Table}

/-! ## Convertible terms -/

/-- Two terms unfold to a common one. -/
def Conv' (T : Table) (a b : Term) : Prop := ∃ c, Steps T a c ∧ Steps T b c

theorem Conv'.symm {a b : Term} : Conv' T a b → Conv' T b a := fun ⟨c, h, h'⟩ => ⟨c, h', h⟩

theorem Conv'.trans (hT : T.Sane) {a b c : Term} : Conv' T a b → Conv' T b c → Conv' T a c := fun ⟨d, h1, h2⟩ ⟨e, h3, h4⟩ => by
  obtain ⟨f, h5, h6⟩ := confluent hT h2 h3
  exact ⟨f, h1.trans h5, h4.trans h6⟩

theorem Conv'.par {a b : Term} (h : Par T a b) : Conv' T a b := ⟨b, .one h, .refl⟩

/-- What one unfolding does to a part, any number do. -/
theorem Steps.map {g : Term → Term} (hg : ∀ {a b}, Par T a b → Par T (g a) (g b)) {a b : Term} (h : Steps T a b) : Steps T (g a) (g b) := by
  induction h with
  | refl => exact .refl
  | step h _ ih => exact .step (hg h) ih

theorem Steps.map₂ {g : Term → Term → Term} (hg : ∀ {a b c d}, Par T a b → Par T c d → Par T (g a c) (g b d)) {a b c d : Term}
    (h : Steps T a b) (h' : Steps T c d) : Steps T (g a c) (g b d) :=
  (Steps.map (g := fun x => g x c) (fun h => hg h (.refl c)) h).trans (Steps.map (g := g b) (fun h => hg (.refl b) h) h')

theorem Conv'.map {g : Term → Term} (hg : ∀ {a b}, Par T a b → Par T (g a) (g b)) {a b : Term} : Conv' T a b → Conv' T (g a) (g b) :=
  fun ⟨c, h, h'⟩ => ⟨g c, h.map hg, h'.map hg⟩

theorem Conv'.map₂ {g : Term → Term → Term} (hg : ∀ {a b c d}, Par T a b → Par T c d → Par T (g a c) (g b d)) {a b c d : Term} :
    Conv' T a b → Conv' T c d → Conv' T (g a c) (g b d) :=
  fun ⟨e, h, h'⟩ ⟨f, k, k'⟩ => ⟨g e f, .map₂ hg h k, .map₂ hg h' k'⟩

/-! ## Heads -/

/-- A head that nothing unfolds stays, and so does each argument, unfolded; but a sort
loses its level. -/
theorem Par.headOf (hT : T.Sane) {a a' : Term} (h : Par T a a') : ∀ {k}, headOf T a = some k →
    headOf T a' = some k ∧ (k ≠ .sort → All₂ (Par T) a.args a'.args) := by
  induction h with
  | free i => intro k hk; exact ⟨hk, fun _ => .nil⟩
  | sort => intro k hk; exact ⟨hk, fun _ => .nil⟩
  | const n => intro k hk; exact ⟨hk, fun _ => .nil⟩
  | app _ ha ih _ => intro k hk; rw [Term.args_app, Term.args_app]; exact ⟨(ih hk).1, fun hne => ((ih hk).2 hne).snoc ha⟩
  | pi _ _ => intro k hk; exact ⟨hk, fun _ => .nil⟩
  | level => intro k hk; cases hk; exact ⟨rfl, fun h => absurd rfl h⟩
  | @proj s i e e' he _ =>
    intro k hk
    unfold Completion.headOf at *
    simp only [Term.head] at *
    split at hk
    · next x hx => rw [he.headFree hx]; exact ⟨hk, fun _ => .nil⟩
    · cases hk
  | beta => intro k hk; cases hk
  | @delta n c v hn hv =>
    intro k hk
    exfalso
    unfold Completion.headOf at hk
    simp only [Term.head, hn, Option.map_some, Option.getD_some] at hk
    split at hk
    · next hr => rw [hT.rigid n c hn hr] at hv; cases hv
    · cases hk
  | @field s i e e' c n v _ hc =>
    intro k hk
    unfold Completion.headOf at hk
    simp only [Term.head, hc] at hk
    cases hk
  | _ => intro k hk; cases hk

theorem All₂.refl {α : Type} {R : α → α → Prop} (h : ∀ a, R a a) : ∀ as, All₂ R as as
  | [] => .nil
  | a :: as => .cons (h a) (.refl h as)

theorem All₂.comp {α : Type} {R S Q : α → α → Prop} (h : ∀ {a b c}, R a b → S b c → Q a c) {as bs : List α} (h1 : All₂ R as bs) :
    ∀ {cs}, All₂ S bs cs → All₂ Q as cs := by
  induction h1 with
  | nil => intro cs h2; cases h2; exact .nil
  | cons r _ ih => intro cs h2; cases h2 with | cons s h2 => exact .cons (h r s) (ih h2)

theorem Steps.headOf (hT : T.Sane) {a a' : Term} (h : Steps T a a') : ∀ {k}, headOf T a = some k →
    headOf T a' = some k ∧ (k ≠ .sort → All₂ (Steps T) a.args a'.args) := by
  induction h with
  | refl => intro k hk; exact ⟨hk, fun _ => .refl (fun _ => .refl) _⟩
  | step h _ ih =>
    intro k hk
    obtain ⟨h1, h2⟩ := h.headOf hT hk
    obtain ⟨h3, h4⟩ := ih h1
    exact ⟨h3, fun hne => (h2 hne).comp (fun r s => .step r s) (h4 hne)⟩

theorem Conv'.clash (hT : T.Sane) {a b : Term} {h h' : Head} (hab : Conv' T a b) (ha : Completion.headOf T a = some h) (hb : Completion.headOf T b = some h') : h = h' := by
  obtain ⟨c, h1, h2⟩ := hab
  have := (h1.headOf hT ha).1
  rw [(h2.headOf hT hb).1] at this
  exact (Option.some.inj this).symm

theorem Conv'.args (hT : T.Sane) {a b : Term} {h h' : Head} (hab : Conv' T a b) (ha : Completion.headOf T a = some h) (hb : Completion.headOf T b = some h')
    (hs : h ≠ .sort) (hs' : h' ≠ .sort) {i : Nat} {x y : Term} (hx : a.args[i]? = some x) (hy : b.args[i]? = some y) : Conv' T x y := by
  obtain ⟨c, h1, h2⟩ := hab
  obtain ⟨z, hz, r⟩ := ((h1.headOf hT ha).2 hs).get' hx
  obtain ⟨z', hz', r'⟩ := ((h2.headOf hT hb).2 hs').get' hy
  rw [hz] at hz'; cases hz'
  exact ⟨z, r, r'⟩

theorem Steps.pi {k : Kind} {d r c : Term} (h : Steps T (.pi k d r) c) : ∃ d' r', c = .pi k d' r' ∧ Steps T d d' ∧ Steps T r r' := by
  generalize e : Term.pi k d r = a at h
  induction h generalizing d r with
  | refl => exact ⟨d, r, e.symm, .refl, .refl⟩
  | step h _ ih =>
    subst e
    cases h with
    | pi hd hr => obtain ⟨d', r', e, h1, h2⟩ := ih rfl; exact ⟨d', r', e, .step hd h1, .step hr h2⟩

theorem Conv'.pi {k k' : Kind} {d d' r r' : Term} (h : Conv' T (.pi k d r) (.pi k' d' r')) : Conv' T d d' ∧ Conv' T r r' := by
  obtain ⟨c, h1, h2⟩ := h
  obtain ⟨e, s, e1, h3, h4⟩ := h1.pi
  obtain ⟨e', s', e2, h5, h6⟩ := h2.pi
  rw [e1] at e2; cases e2
  exact ⟨⟨e, h3, h5⟩, ⟨s, h4, h6⟩⟩

theorem Conv'.inst (hT : T.Sane) {r r' u : Term} (hu : u.closed = true) (h : Conv' T r r') : Conv' T (r.inst u) (r'.inst u) := by
  rw [← put_eq_inst hu r 0, ← put_eq_inst hu r' 0]
  exact h.map (g := fun t => t.put u 0) fun h => h.put hT 0 (.refl u)

theorem Steps.num {n : Nat} {c : Term} (h : Steps T (.num n) c) : c = .num n := by
  suffices ∀ a, Steps T a c → a = .num n → c = .num n from this _ h rfl
  clear h; intro a h
  induction h with
  | refl => exact id
  | step h _ ih => intro e; subst e; cases h; exact ih rfl

theorem Steps.str {n : String} {c : Term} (h : Steps T (.str n) c) : c = .str n := by
  suffices ∀ a, Steps T a c → a = .str n → c = .str n from this _ h rfl
  clear h; intro a h
  induction h with
  | refl => exact id
  | step h _ ih => intro e; subst e; cases h; exact ih rfl

/-! ## Types: what unfolds to something that unfolds no more -/

/-- Nothing in the term unfolds. -/
def Still (T : Table) (n : Term) : Prop := ∀ m, Par T n m → m = n

/-- The term can be unfolded to the end. -/
def Ends (T : Table) (a : Term) : Prop := ∃ n, Steps T a n ∧ Still T n

theorem Still.steps {n m : Term} (h : Still T n) (s : Steps T n m) : m = n := by
  induction s with
  | refl => rfl
  | step p _ ih => have := h _ p; subst this; exact ih h

theorem Ends.conv (hT : T.Sane) {a b : Term} (h : Conv' T a b) : Ends T a → ∃ n, Steps T a n ∧ Steps T b n ∧ Still T n := by
  rintro ⟨n, h1, h2⟩
  obtain ⟨c, h3, h4⟩ := h
  obtain ⟨d, h5, h6⟩ := confluent hT h1 h3
  have := h2.steps h5; subst this
  exact ⟨d, h1, h4.trans h6, h2⟩

theorem Still.app {f a : Term} (h : Still T (.app f a)) : Still T f ∧ Still T a :=
  ⟨fun m hm => by have := h _ (.app hm (.refl a)); injection this, fun m hm => by have := h _ (.app (.refl f) hm); injection this⟩

theorem Steps.app (hT : T.Sane) {f a c : Term} {k : Head} (hf : Completion.headOf T f = some k) (hs : k ≠ .sort) (h : Steps T (.app f a) c) :
    ∃ f' a', c = .app f' a' ∧ Steps T f f' ∧ Steps T a a' := by
  generalize e : Term.app f a = b at h
  induction h generalizing f a with
  | refl => exact ⟨f, a, e.symm, .refl, .refl⟩
  | step h _ ih =>
    subst e
    cases h with
    | app h1 h2 =>
      obtain ⟨f', a', e, h3, h4⟩ := ih (h1.headOf hT hf).1 rfl
      exact ⟨f', a', e, .step h1 h3, .step h2 h4⟩
    | beta => cases hf
    | level => cases hf; exact absurd rfl hs

theorem Ends.app (hT : T.Sane) {f a : Term} {k : Head} (hf : Completion.headOf T f = some k) (hs : k ≠ .sort) : Ends T (.app f a) → Ends T f ∧ Ends T a := by
  rintro ⟨n, h, hn⟩
  obtain ⟨f', a', rfl, h1, h2⟩ := h.app hT hf hs
  exact ⟨⟨f', h1, hn.app.1⟩, ⟨a', h2, hn.app.2⟩⟩

theorem Ends.args (hT : T.Sane) {a : Term} : ∀ {k}, Completion.headOf T a = some k → k ≠ .sort → Ends T a → ∀ {i : Nat} {x : Term}, a.args[i]? = some x → Ends T x := by
  induction a with
  | app f a hf _ =>
    intro k hk hs h i x hx
    have hk : Completion.headOf T f = some k := hk
    obtain ⟨h1, h2⟩ := h.app hT hk hs
    rw [Term.args_app] at hx
    by_cases hi : i < f.args.length
    · rw [List.getElem?_append_left hi] at hx; exact hf hk hs h1 hx
    · rw [List.getElem?_append_right (by omega)] at hx
      cases hj : i - f.args.length with
      | zero => rw [hj] at hx; cases hx; exact h2
      | succ j => rw [hj] at hx; simp at hx
  | _ => intro k _ _ _ i x hx; simp [Term.args, Term.args.go] at hx

theorem put_free_app {t f a : Term} {x k : Nat} (h : t.put (.free x) k = .app f a) : ∃ f₀ a₀, t = .app f₀ a₀ ∧ f = f₀.put (.free x) k ∧ a = a₀.put (.free x) k := by
  cases t with
  | app f₀ a₀ => cases h; exact ⟨f₀, a₀, rfl, rfl, rfl⟩
  | var i => simp only [Term.put] at h; split at h; · cases h
             split at h <;> cases h
  | _ => cases h

theorem put_free_lam {t d b : Term} {x k : Nat} (h : t.put (.free x) k = .lam d b) :
    ∃ d₀ b₀, t = .lam d₀ b₀ ∧ d = d₀.put (.free x) k ∧ b = b₀.put (.free x) (k + 1) := by
  cases t with
  | lam d₀ b₀ => cases h; exact ⟨d₀, b₀, rfl, rfl, rfl⟩
  | var i => simp only [Term.put] at h; split at h; · cases h
             split at h <;> cases h
  | _ => cases h

theorem put_free_const {t : Term} {x k c : Nat} (h : (t.put (.free x) k).head = .const c) : t.head = .const c := by
  induction t with
  | app f a hf _ => exact hf h
  | var i => simp only [Term.put] at h; split at h; · cases h
             split at h <;> cases h
  | const n => exact h
  | _ => cases h

/-- What a term opened with a variable unfolds to is what the term does, opened. -/
theorem Par.unput (hT : T.Sane) {x : Nat} {s m : Term} (h : Par T s m) : ∀ {t : Term} {k : Nat}, s = t.put (.free x) k →
    ∃ t', Par T t t' ∧ m = t'.put (.free x) k := by
  induction h with
  | app h1 h2 ih1 ih2 =>
    intro t k e
    obtain ⟨f₀, a₀, rfl, rfl, rfl⟩ := put_free_app e.symm
    obtain ⟨f', hf, rfl⟩ := ih1 rfl
    obtain ⟨a', ha, rfl⟩ := ih2 rfl
    exact ⟨.app f' a', .app hf ha, rfl⟩
  | beta h1 h2 ih1 ih2 =>
    intro t k e
    obtain ⟨f₀, a₀, rfl, e1, rfl⟩ := put_free_app e.symm
    obtain ⟨d₀, b₀, rfl, rfl, rfl⟩ := put_free_lam e1.symm
    obtain ⟨b', hb, rfl⟩ := ih1 rfl
    obtain ⟨a', ha, rfl⟩ := ih2 rfl
    exact ⟨b'.put a' 0, .beta hb ha, (put_put b' a' (.free x) 0 k (Nat.zero_le _)).symm⟩
  | lam h1 h2 ih1 ih2 =>
    intro t k e
    obtain ⟨d₀, b₀, rfl, rfl, rfl⟩ := put_free_lam e.symm
    obtain ⟨d', hd, rfl⟩ := ih1 rfl
    obtain ⟨b', hb, rfl⟩ := ih2 rfl
    exact ⟨.lam d' b', .lam hd hb, rfl⟩
  | pi h1 h2 ih1 ih2 =>
    intro t k e
    cases t with
    | pi c d₀ b₀ =>
      cases e
      obtain ⟨d', hd, rfl⟩ := ih1 rfl
      obtain ⟨b', hb, rfl⟩ := ih2 (t := b₀) (k := k + 1) rfl
      exact ⟨.pi _ d' b', .pi hd hb, rfl⟩
    | var i => simp only [Term.put] at e; split at e; · cases e
               split at e <;> cases e
    | _ => cases e
  | asc h1 h2 ih1 ih2 =>
    intro t k e
    cases t with
    | asc d₀ b₀ =>
      cases e
      obtain ⟨d', hd, rfl⟩ := ih1 rfl
      obtain ⟨b', hb, rfl⟩ := ih2 rfl
      exact ⟨.asc d' b', .asc hd hb, rfl⟩
    | var i => simp only [Term.put] at e; split at e; · cases e
               split at e <;> cases e
    | _ => cases e
  | proj h1 ih1 =>
    intro t k e
    cases t with
    | proj s i e₀ =>
      cases e
      obtain ⟨d', hd, rfl⟩ := ih1 rfl
      exact ⟨.proj _ _ d', .proj hd, rfl⟩
    | var i => simp only [Term.put] at e; split at e; · cases e
               split at e <;> cases e
    | _ => cases e
  | @field s i e e' c n v h1 hc hn hv ih1 =>
    intro t k e
    cases t with
    | proj s i e₀ =>
      cases e
      obtain ⟨d', hd, rfl⟩ := ih1 rfl
      have hc := put_free_const hc
      have h2 := (hd.headConst hc fun x hx => hT.ctor c _ x hn hx).1
      have h3 := spine_map (g := fun t => Term.put t (.free x) k) (fun _ _ => rfl) (fun _ => rfl) h2
      rw [h3.2, List.getElem?_map] at hv
      cases hw : d'.args[n + i]? with
      | none => rw [hw] at hv; cases hv
      | some w => rw [hw] at hv; cases hv; exact ⟨w, .field hd hc hn hw, rfl⟩
    | var i => simp only [Term.put] at e; split at e; · cases e
               split at e <;> cases e
    | _ => cases e
  | @delta n c v hn hv =>
    intro t k e
    cases t with
    | const n' => cases e; exact ⟨v, .delta hn hv, (put_closed (hT.value _ _ _ hn hv).1 _ _).symm⟩
    | var i => simp only [Term.put] at e; split at e; · cases e
               split at e <;> cases e
    | _ => cases e
  | level =>
    intro t k e
    obtain ⟨f₀, a₀, rfl, e1, rfl⟩ := put_free_app e.symm
    cases f₀ with
    | sort => exact ⟨.sort, .level, rfl⟩
    | var i => simp only [Term.put] at e1; split at e1; · cases e1
               split at e1 <;> cases e1
    | _ => cases e1
  | _ => intro t k e; exact ⟨t, .refl t, e⟩

theorem Ends.open (hT : T.Sane) {r : Term} (x : Nat) : Ends T r → Ends T (r.inst (.free x)) := by
  rintro ⟨n, h, hn⟩
  rw [← put_eq_inst (v := .free x) rfl r 0]
  refine ⟨n.put (.free x) 0, h.map (g := fun t => t.put (.free x) 0) fun h => h.put hT 0 (.refl _), fun m hm => ?_⟩
  obtain ⟨t', h1, rfl⟩ := hm.unput hT rfl
  rw [hn t' h1]

theorem Ends.pi {k : Kind} {d r : Term} : Ends T (.pi k d r) → Ends T d ∧ Ends T r := by
  rintro ⟨n, h, hn⟩
  obtain ⟨d', r', rfl, h1, h2⟩ := h.pi
  exact ⟨⟨d', h1, fun m hm => by have := hn _ (.pi hm (.refl r')); injection this⟩,
    ⟨r', h2, fun m hm => by have := hn _ (.pi (.refl d') hm); injection this⟩⟩

/-! ## The model -/

theorem Conv'.refl (a : Term) : Conv' T a a := ⟨a, .refl, .refl⟩

/-- Conversion is kept where convertible terms fill the holes of one term. -/
theorem Conv'.fills {σ τ : Nat → Term} (t : Term) : ∀ acc, (∀ i ∈ t.holes acc, Conv' T (σ i) (τ i)) → Conv' T (t.sub σ) (t.sub τ) := by
  induction t with
  | hole j =>
    intro acc h
    refine h j ?_
    simp only [Term.holes]; split
    · next c => exact List.contains_iff_mem.mp c
    · simp
  | app f a hf ha => intro acc h; exact .map₂ .app (hf acc fun i hi => h i (a.holes_acc _ i hi)) (ha _ h)
  | lam d b hd hb => intro acc h; exact .map₂ .lam (hd acc fun i hi => h i (b.holes_acc _ i hi)) (hb _ h)
  | pi c d b hd hb => intro acc h; exact .map₂ .pi (hd acc fun i hi => h i (b.holes_acc _ i hi)) (hb _ h)
  | proj s j e he => intro acc h; exact .map .proj (he _ h)
  | asc t e ht he => intro acc h; exact .map₂ .asc (ht acc fun i hi => h i (e.holes_acc _ i hi)) (he _ h)
  | _ => intros; exact .refl _

/-- Conversion is kept where convertible terms are put for a bound variable. -/
theorem Conv'.put_arg {u u' : Term} (h : Conv' T u u') (r : Term) : ∀ k, Conv' T (r.inst u k) (r.inst u' k) := by
  induction r with
  | var i => intro k; simp only [Term.inst]; split
             · exact h
             · split <;> exact .refl _
  | app f a hf ha => intro k; exact .map₂ .app (hf k) (ha k)
  | lam d b hd hb => intro k; exact .map₂ .lam (hd k) (hb _)
  | pi c d b hd hb => intro k; exact .map₂ .pi (hd k) (hb _)
  | proj s i e he => intro k; exact .map .proj (he k)
  | asc t e ht he => intro k; exact .map₂ .asc (ht k) (he k)
  | _ => intro k; exact .refl _

/-- **Conversion is an equality that meets the laws.** It relates all terms, typed or not,
in any scope: so each law that asks for a typed term holds of all. -/
def conversion (hT : T.Sane) : Equality T where
  Eqv _ := Conv' T
  TEq _ a b := Conv' T a b ∧ Ends T a
  Ty _ u _ := u.closed = true
  symm := .symm
  trans := .trans hT
  fn _ := .refl _
  arg _ := .refl _
  whole _ := .refl _
  app h h' _ := .map₂ .app h h'
  proj h _ := h.map .proj
  filler _ _ _ _ _ := .refl _
  fills t h _ := Conv'.fills t [] h
  inst r h _ := h.put_arg r 0
  lamOf hd hb _ := .map₂ .lam (.map₂ .asc (.refl _) hd) hb
  piOf hd hb _ := .map₂ .pi (.map₂ .asc (.refl _) hd) hb
  pic {_ _ x _ _ _ _ _} hd hb _ := .map₂ .pi hd (hb.map (g := fun t => t.close x 0) fun h => h.close hT x 0)
  arrow hd hb _ := .map₂ .pi hd hb
  delta hn hv _ := .par (.delta hn hv)
  beta d b a ha _ := by rw [← put_eq_inst ha b 0]; exact .par (.beta (.refl b) (.refl a))
  field hc hn hv _ := .par (.field (.refl _) hc hn hv)
  former h ha hb _ := h.clash hT ha hb
  args h ha hb _ _ hs i x y hx hy := h.args hT ha hb hs hs hx hy
  dom h := h.pi.1
  cod {_ _ _ _ _ r r'} h h1 h2 u := by
    rw [Term.inst_unused r u .sort 0 h1, Term.inst_unused r' u .sort 0 h2]; exact h.pi.2.inst hT rfl
  num := fun ⟨c, h, h'⟩ => by have := h.num; rw [h'.num] at this; injection this with this; exact this.symm
  str := fun ⟨c, h, h'⟩ => by have := h.str; rw [h'.str] at this; injection this with this; exact this.symm
  tsymm := fun ⟨h, e⟩ => by obtain ⟨n, _, h2, h3⟩ := e.conv hT h; exact ⟨h.symm, n, h2, h3⟩
  terms h := h.1
  resp := fun h ⟨h', e⟩ => by obtain ⟨n, _, h2, h3⟩ := e.conv hT h; exact ⟨h.symm.trans hT h', n, h2, h3⟩
  clash h ha hb := by cases h.1.clash hT ha hb; exact Head.apart_self _
  targs h ha hb _ hs i x y hx hy := by
    have := h.1.args hT ha hb hs hs hx hy
    split
    · exact ⟨this, h.2.args hT ha hs hx⟩
    · exact this
  tdom h := ⟨h.1.pi.1, h.2.pi.1⟩
  tcod {_ _ _ _ _ r r'} h h1 h2 u := by
    rw [Term.inst_unused r u (.free 0) 0 h1, Term.inst_unused r' u (.free 0) 0 h2]
    exact ⟨h.1.pi.2.inst hT rfl, h.2.pi.2.open hT _⟩
  tyl _ := .refl _
  tyr _ := .refl _
  tyc h _ := h
  ttinst h _ := ⟨h.1.pi.2.inst hT rfl, h.2.pi.2.open hT _⟩
  tinst h hu := h.1.pi.2.inst hT hu

/-- **The page determines the statement**, with nothing assumed: where types are compared
by conversion, what passes is the one completion of the formula's reading. -/
theorem determined_by_conversion (hS : T.Sane) (hT : T.Clean) {Γ : Scope} {e : Reading} {s : Term} {τ : Option Term} (hp : Plain Γ τ)
    (h : (check T Γ e s τ).isOne = true) :
    ∃ w, decode T Γ e τ = .ok w ∧ same T w.asg 10000 false w.term s = true ∧
    ∀ σ t C, Closed σ → Reads (conversion hS) [] σ Γ e τ t C →
      Among w.sites C ∧ ∃ σ', Closed σ' ∧ Conv' T t ((fill w.asg depth w.term).sub σ') :=
  determined (J := conversion hS) (Θ := []) hT hp (fun _ _ _ => .refl _) h

end Completion
