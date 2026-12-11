/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Model.Frame

/-!
# A print with no problem is a decision that found none

The extractor's verdict on a view is the problems it logs; the model's is
`decide` on each formula read back (`Model.Verdict`). This module joins
them: when a part's printing under validation leaves no problem logged, and
its text has tokens, `decide` on what was read found no problem and
answered `done` (`decided_of_clean`), so the record's validator accepts the
text as the part (`accepts_of_clean`).

`Marks x` says `x` leaves a problem logged whenever it answers; `Passes x P`
says that when `x` ends with no problem logged, none was logged before it
and `P` holds of its answer. What keeps the problems passes with nothing
said; what marks passes with anything said (it never ends clean); a bind
passes with what its second part says, given what its first part said. The
report passes with "the decision found no problem, and the verdict is the
decision's" (`passes_report`): it marks when the decision names a problem
(`report_grows`), and says nothing otherwise. The rendering of the formula
and the reading back are framed (`Host.framed`), so they keep the problems
by definition; `validate`, `checked`, `renderTop`, `withPart` and
`printRead` carry the property up.
-/

namespace Imprimatur.Model

open Lean Render Views Replay

/-! ## Emptiness along a prefix -/

/-- A prefix of nothing is nothing. -/
theorem Problems.le.empty {s s' : State} (h : Problems.le s s') (he : s'.logs.problems.isEmpty = true) :
    s.logs.problems.isEmpty = true := by
  rw [Array.isEmpty_iff_size_eq_zero] at he ⊢
  have := h.length_le
  simp only [Array.length_toList] at this
  omega

/-- What has a nonempty prefix is nonempty. -/
theorem Problems.le.marked {s s' : State} (h : Problems.le s s') (hn : s.logs.problems.isEmpty = false) :
    s'.logs.problems.isEmpty = false := by
  cases hs : s'.logs.problems.isEmpty with
  | false => rfl
  | true => rw [h.empty hs] at hn; cases hn

/-! ## The frame -/

/-- A framed computation keeps the problems, by definition. -/
theorem keeps_framed {α : Type} (env : Env) (x : ReplayM α) : Keeps env (Replay.framed x) := by
  intro s r s' h
  rw [run_framed] at h
  cases h
  show s.logs.problems.toList <+: (s.logs.problems ++ _).toList
  rw [Array.toList_append]
  exact List.prefix_append _ _

/-! ## Marking -/

/-- `x` marks: whenever it answers, from any state, it leaves a problem logged. -/
def Marks {α : Type} (env : Env) (x : ReplayM α) : Prop :=
  ∀ s b s', Replay.run env s x = (.ok b, s') → s'.logs.problems.isEmpty = false

theorem marks_of_grows {α : Type} {env : Env} {x : ReplayM α} (hx : Grows env x) : Marks env x := by
  intro s b s' h
  have := hx s b s' h
  rw [Array.isEmpty_eq_false_iff]
  intro he
  rw [he] at this
  simp at this

theorem marks_bind_left {α β : Type} (env : Env) {x : ReplayM α} {k : α → ReplayM β} (hx : Marks env x)
    (hk : ∀ a, Keeps env (k a)) : Marks env (x >>= k) := by
  intro s b s' h
  rw [run_bind] at h
  rcases hr : Replay.run env s x with ⟨r₁, s₁⟩
  rw [hr] at h
  cases r₁ with
  | ok a => exact ((hk a) s₁ _ s' h).marked (hx s a s₁ hr)
  | error e => cases h

theorem marks_bind_right {α β : Type} (env : Env) {x : ReplayM α} {k : α → ReplayM β}
    (hk : ∀ a, Marks env (k a)) : Marks env (x >>= k) := by
  intro s b s' h
  rw [run_bind] at h
  rcases hr : Replay.run env s x with ⟨r₁, s₁⟩
  rw [hr] at h
  cases r₁ with
  | ok a => exact hk a s₁ b s' h
  | error e => cases h

/-! ## Passing -/

/-- `x` passes with `P`: from any state, when `x` ends with no problem
logged, none was logged before it, and `P` holds of its answer, when it
answers. -/
def Passes {α : Type} (env : Env) (x : ReplayM α) (P : α → Prop) : Prop :=
  ∀ s r s', Replay.run env s x = (r, s') → s'.logs.problems.isEmpty = true →
    s.logs.problems.isEmpty = true ∧ ∀ b, r = .ok b → P b

/-- What keeps the problems passes, with nothing said. -/
theorem passes_of_keeps {α : Type} {env : Env} {x : ReplayM α} (hx : Keeps env x) :
    Passes env x fun _ => True :=
  fun s r s' h he => ⟨(hx s r s' h).empty he, fun _ _ => trivial⟩

/-- What marks passes with anything said: it never ends clean. -/
theorem passes_of_marks {α : Type} {env : Env} {x : ReplayM α} {P : α → Prop} (hm : Marks env x)
    (hx : Keeps env x) : Passes env x P := by
  intro s r s' h he
  refine ⟨(hx s r s' h).empty he, fun b hb => ?_⟩
  subst hb
  rw [hm s b s' h] at he
  cases he

/-- What satisfies `P` and keeps the problems passes with `P`. -/
theorem passes_of_satisfies {α : Type} {env : Env} {x : ReplayM α} {P : α → Prop} (hs : Satisfies env x P)
    (hx : Keeps env x) : Passes env x P :=
  fun s r s' h he => ⟨(hx s r s' h).empty he, fun b hb => hs s b s' (hb ▸ h)⟩

theorem passes_pure {α : Type} (env : Env) {a : α} {P : α → Prop} (h : P a) : Passes env (pure a) P := by
  intro s r s' hr he
  rw [run_pure] at hr
  cases hr
  exact ⟨he, fun b hb => by cases hb; exact h⟩

theorem passes_throw {α : Type} (env : Env) (e : String) (P : α → Prop) : Passes env (throw e) P := by
  intro s r s' hr he
  cases hr
  exact ⟨he, fun b hb => by cases hb⟩

theorem Passes.mono {α : Type} {env : Env} {x : ReplayM α} {P Q : α → Prop} (hx : Passes env x P)
    (h : ∀ a, P a → Q a) : Passes env x Q :=
  fun s r s' hr he => ⟨(hx s r s' hr he).1, fun b hb => h b ((hx s r s' hr he).2 b hb)⟩

/-- A bind passes with what its second part says, given what its first said. -/
theorem passes_bind {α β : Type} (env : Env) {x : ReplayM α} {k : α → ReplayM β} {P : α → Prop} {Q : β → Prop}
    (hx : Passes env x P) (hk : ∀ a, Passes env (k a) fun b => P a → Q b) : Passes env (x >>= k) Q := by
  intro s r s' h he
  rw [run_bind] at h
  rcases hr : Replay.run env s x with ⟨r₁, s₁⟩
  rw [hr] at h
  cases r₁ with
  | ok a =>
    obtain ⟨h1, hq⟩ := hk a s₁ r s' h he
    obtain ⟨h0, hp⟩ := hx s _ s₁ hr h1
    exact ⟨h0, fun b hb => hq b hb (hp a rfl)⟩
  | error e =>
    cases h
    exact ⟨(hx s _ s' hr he).1, fun b hb => by cases hb⟩

/-- A bind whose first part keeps the problems passes with what its second says. -/
theorem passes_bind_keeps {α β : Type} (env : Env) {x : ReplayM α} {k : α → ReplayM β} {Q : β → Prop}
    (hx : Keeps env x) (hk : ∀ a, Passes env (k a) Q) : Passes env (x >>= k) Q :=
  passes_bind env (passes_of_keeps hx) fun a => (hk a).mono fun _ hq _ => hq

theorem passes_map {α β : Type} (env : Env) {x : ReplayM α} {P : α → Prop} {Q : β → Prop} (f : α → β)
    (hx : Passes env x P) (hf : ∀ a, P a → Q (f a)) : Passes env (f <$> x) Q := by
  intro s r s' h he
  rw [run_map] at h
  rcases hr : Replay.run env s x with ⟨r₁, s₁⟩
  rw [hr] at h
  cases r₁ with
  | ok a =>
    cases h
    exact ⟨(hx s _ _ hr he).1, fun b hb => by cases hb; exact hf a ((hx s _ _ hr he).2 a rfl)⟩
  | error e =>
    cases h
    exact ⟨(hx s _ _ hr he).1, fun b hb => by cases hb⟩

theorem passes_ite {α : Type} (env : Env) (p : Prop) {_ : Decidable p} {x y : ReplayM α} {P : α → Prop}
    (hx : p → Passes env x P) (hy : ¬ p → Passes env y P) : Passes env (if p then x else y) P := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

theorem passes_run_ite {α : Type} (env : Env) (c : Ctx ReplayM) (p : Prop) {_ : Decidable p}
    {x y : RenderIn ReplayM α} {P : α → Prop} (hx : p → Passes env (x.run c) P) (hy : ¬ p → Passes env (y.run c) P) :
    Passes env ((if p then x else y).run c) P := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

theorem passes_tryCatch {α : Type} (env : Env) {x : ReplayM α} {h : String → ReplayM α} {P : α → Prop}
    (hx : Passes env x P) (hh : ∀ e, Passes env (h e) P) : Passes env (tryCatch x h) P := by
  intro s r s' hr he
  rw [run_tryCatch] at hr
  rcases hx' : Replay.run env s x with ⟨r₁, s₁⟩
  rw [hx'] at hr
  cases r₁ with
  | ok a =>
    cases hr
    exact hx s _ _ hx' he
  | error e =>
    obtain ⟨h1, hp⟩ := hh e s₁ r s' hr he
    exact ⟨(hx s _ s₁ hx' h1).1, hp⟩

/-- An isolated computation passes as it does from the record's own world:
it ends clean exactly when nothing was logged before and it logged nothing. -/
theorem passes_isolated {α : Type} (env : Env) {x : ReplayM α} {P : α → Prop} (hx : Passes env x P) :
    Passes env (Replay.isolated x) P := by
  intro s r s' h he
  rw [run_isolated] at h
  rcases hr : Replay.run env (initial env) x with ⟨r₁, s₁⟩
  rw [hr] at h
  cases h
  simp only [Logs.append] at he
  rw [Array.isEmpty_iff_size_eq_zero, Array.size_append] at he
  refine ⟨by rw [Array.isEmpty_iff_size_eq_zero]; omega, fun b hb => ?_⟩
  exact (hx (initial env) r₁ s₁ hr (by rw [Array.isEmpty_iff_size_eq_zero]; omega)).2 b hb

/-- A framed computation passes as the computation does. -/
theorem passes_framed {α : Type} (env : Env) {x : ReplayM α} {P : α → Prop} (hx : Passes env x P) :
    Passes env (Replay.framed x) P := by
  intro s r s' h he
  rw [run_framed] at h
  rcases hr : Replay.run env s x with ⟨r₁, s₁⟩
  rw [hr] at h
  cases h
  simp only at he
  rw [Array.isEmpty_iff_size_eq_zero, Array.size_append, Array.size_extract] at he
  have hs : s.logs.problems.size = 0 := by omega
  refine ⟨by rw [Array.isEmpty_iff_size_eq_zero]; exact hs, fun b hb => ?_⟩
  exact (hx s r₁ s₁ hr (by rw [Array.isEmpty_iff_size_eq_zero]; omega)).2 b hb

/-- Opening a local passes as the continuation does. -/
theorem passes_withLocal {α : Type} (env : Env) (n : Name) (bi : BinderInfo) (t : Expr)
    {k : Expr → ReplayM α} {P : α → Prop} (hk : ∀ x, Passes env (k x) P) :
    Passes env (Replay.withLocal n bi t k) P := by
  unfold Replay.withLocal
  refine passes_bind_keeps env ?_ fun f => ?_
  · unfold freshName
    exact keeps_bind env (keeps_get env) fun _ => keeps_bind env (keeps_modify env _ fun _ => rfl) fun _ =>
      keeps_pure env _
  refine passes_bind_keeps env (keeps_get env) fun saved => ?_
  refine passes_bind_keeps env (keeps_modify env _ fun _ => rfl) fun _ => ?_
  refine passes_bind env (P := fun r : Except String α => ∀ a, r = .ok a → P a)
    (passes_tryCatch env (passes_map env _ (hk _) fun a ha b hb => by cases hb; exact ha)
      fun e => passes_pure env fun a h => by cases h) fun r => ?_
  refine passes_bind_keeps env (keeps_modify env _ fun _ => rfl) fun _ => ?_
  cases r with
  | ok a => exact passes_pure env fun hr => hr a rfl
  | error e => exact passes_throw env e _

theorem passes_withBinder {α : Type} (env : Env) (c : Ctx ReplayM) (n : Name) (bi : BinderInfo) (t : Expr)
    {k : Expr → RenderIn ReplayM α} {P : α → Prop} (hk : ∀ x c', Passes env ((k x).run c') P) :
    Passes env ((withBinder n bi t k).run c) P := by
  show Passes env (Replay.withLocal n bi t fun x => (k x).run { c with scope := c.scope.push (x.fvarId!, n, t) }) P
  exact passes_withLocal env n bi t fun x => hk x _

theorem passes_withPart_go {α : Type} (env : Env) (p : Part) {k : Expr → RenderIn ReplayM α} {P : α → Prop}
    (hk : ∀ x c', Passes env ((k x).run c') P) :
    ∀ (n : Nat) (i : Nat) (xs : Array Expr) (c : Ctx ReplayM), p.scope.size - i ≤ n →
      Passes env ((withPart.go p k i xs).run c) P := by
  intro n
  induction n with
  | zero =>
    intro i xs c hn
    rw [withPart.go]
    have : ¬ i < p.scope.size := by omega
    simp only [this, ↓reduceDIte, run_withReader]
    exact hk _ _
  | succ n ih =>
    intro i xs c hn
    rw [withPart.go]
    split
    · exact passes_withBinder env c _ _ _ fun x c' => ih (i + 1) (xs.push x) c' (by omega)
    · simp only [run_withReader]
      exact hk _ _

theorem passes_withPart {α : Type} (env : Env) (c : Ctx ReplayM) (p : Part) {k : Expr → RenderIn ReplayM α}
    {P : α → Prop} (hk : ∀ x c', Passes env ((k x).run c') P) : Passes env ((withPart p k).run c) P :=
  passes_withPart_go env p hk _ 0 #[] c (Nat.le_refl _)

/-! ## The decision, by its verdict -/

/-- A decision that is not `done` names no problem, and its read has no two
variables printing alike. -/
theorem decide_not_done (r : Read) (hv : (Render.decide r).verdict ≠ .done) :
    (Render.decide r).problem = none ∧ r.alike = false := by
  obtain ⟨dec, hdec⟩ : ∃ dec, Render.decide r = dec := ⟨_, rfl⟩
  rw [hdec] at hv ⊢
  unfold Render.decide at hdec
  repeat' split at hdec
  all_goals (subst hdec; first | exact absurd rfl hv | exact ⟨rfl, by simp_all⟩)

/-- Without `retry`, every decision is `done`. -/
theorem decide_done_of_not_retry (r : Read) (hr : r.retry = false) : (Render.decide r).verdict = .done := by
  obtain ⟨dec, hdec⟩ : ∃ dec, Render.decide r = dec := ⟨_, rfl⟩
  rw [hdec]
  unfold Render.decide at hdec
  repeat' split at hdec
  all_goals (subst hdec; first | rfl | simp_all)

theorem Verdict.eq_done_of_beq {v : Render.Verdict} (h : (v == .done) = true) : v = .done := by
  cases v <;> first | rfl | cases h

theorem Verdict.beq_done_eq_false {v : Render.Verdict} (h : v ≠ .done) : (v == .done) = false := by
  cases v <;> first | exact absurd rfl h | rfl

/-! ## The report -/

/-- The decision's problem, pushed, keeps the problems. -/
theorem keeps_pushDecision (env : Env) (c : Ctx ReplayM) (e : Expr) (rd : Read) (f : Found) (dec : Decision) :
    Keeps env ((pushDecision e problemsCell rd f dec).run c) := by
  unfold pushDecision
  keeps

set_option maxHeartbeats 1000000 in
/-- The report keeps the problems. -/
theorem keeps_report (env : Env) (c : Ctx ReplayM) (e : Expr) (renderMs : Nat) (rd : Read) (f : Found) :
    Keeps env ((report e problemsCell renderMs rd f).run c) := by
  unfold report logFormula
  simp_run
  repeat' first
    | with_reducible exact keeps_reportRest _ _ _ _ _ _ _
    | with_reducible exact keeps_reportDebug _ _ _ _ _ _
    | with_reducible exact keeps_pushDecision _ _ _ _ _ _
    | keeps_step

set_option maxHeartbeats 1000000 in
/-- **The report, clean, is a decision that found no problem.** For a text
with tokens, when the report leaves no problem logged, `decide` found none
with what was read, and the verdict answered is the decision's. -/
theorem passes_report (env : Env) (c : Ctx ReplayM) (e : Expr) (renderMs : Nat) (rd : Read) (f : Found)
    (hts : (Validate.tokenize rd.tex).isEmpty = false) :
    Passes env ((report e problemsCell renderMs rd f).run c) fun v =>
      (Render.decide rd).problem = none ∧ v = (Render.decide rd).verdict := by
  unfold report
  simp_run
  simp only [pure_bind, hts, Bool.false_eq_true, ↓reduceIte]
  refine passes_bind_keeps env ?_ fun _ => ?_
  · keeps
  refine passes_bind_keeps env ?_ fun _ => ?_
  · keeps
  refine passes_bind_keeps env ?_ fun _ => ?_
  · keeps
  refine passes_bind_keeps env ?_ fun _ => ?_
  · keeps
  refine passes_ite env _ (fun _ => ?_) fun _ => ?_
  · refine passes_of_marks (marks_bind_left env (marks_of_grows (grows_problemsPush _ _)) fun _ => ?_) ?_
    · unfold logFormula
      keeps
    · unfold logFormula
      keeps
  · by_cases hv : (Render.decide rd).verdict = .done
    · simp only [hv, Verdict.beq_done]
      refine passes_bind_keeps env (keeps_reportDebug env c e rd f _) fun _ => ?_
      cases hp : (Render.decide rd).problem with
      | some p =>
        refine passes_of_marks (marks_bind_left env (marks_of_grows (grows_pushDecision env c e rd f _ hp)) fun _ => ?_) ?_
        · exact keeps_bind env (keeps_reportRest env c e rd f _ _) fun _ => keeps_pure env _
        · exact keeps_bind env (keeps_pushDecision env c e rd f _) fun _ =>
            keeps_bind env (keeps_reportRest env c e rd f _ _) fun _ => keeps_pure env _
      | none =>
        refine passes_bind_keeps env (keeps_pushDecision env c e rd f _) fun _ => ?_
        refine passes_bind_keeps env (keeps_reportRest env c e rd f _ _) fun _ => ?_
        exact passes_pure env ⟨rfl, rfl⟩
    · simp only [Verdict.beq_done_eq_false hv, Bool.false_eq_true, ↓reduceIte]
      refine passes_bind_keeps env (keeps_reportDebug env c e rd f _) fun _ => ?_
      exact passes_pure env ⟨(decide_not_done rd hv).1, rfl⟩

/-! ## From the reading back to the print -/

/-- A read is clear: when its text has tokens, the decision on it found no
problem and is `done`. -/
def Clear (r : Read) : Prop :=
  (Validate.tokenize r.tex).isEmpty = false →
    (Render.decide r).problem = none ∧ (Render.decide r).verdict = .done

/-- A verdict answered on a read, clean: when the text has tokens, the
decision found no problem and the verdict is the decision's. -/
def Answered (v : Render.Verdict) (r : Read) : Prop :=
  (Validate.tokenize r.tex).isEmpty = false →
    (Render.decide r).problem = none ∧ v = (Render.decide r).verdict

/-- What `readFormula` reads has the `retry` it was asked with. -/
theorem readFormula_retry (env : Env) (c : Ctx ReplayM) (e : Expr) (d : Layout.Doc) (atoms : Array Atom)
    (retry : Bool) : Satisfies env ((readFormula e d atoms retry).run c) fun p => p.1.retry = retry := by
  unfold readFormula
  simp only [ReaderT.run_bind, run_read, pure_bind]
  refine satisfies_bind env (satisfies_true env _) fun t0 _ => ?_
  refine satisfies_bind env (satisfies_true env _) fun h₀ _ => ?_
  refine satisfies_bind env (satisfies_true env _) fun sort _ => ?_
  rcases hs : Validate.readBackSteps _ (Validate.tokenize (d.render 100000)) sort with ⟨rs, flags, steps⟩
  refine satisfies_bind env (satisfies_true env _) fun tParsed _ => ?_
  refine satisfies_run_ite env _ _ (satisfies_pure env rfl) ?_
  refine satisfies_bind env (satisfies_true env _) fun res _ => ?_
  cases res with
  | error msg =>
    refine satisfies_run_ite env _ _ ?_ (satisfies_pure env rfl)
    simp only [ReaderT.run_bind]
    exact satisfies_bind env (satisfies_true env _) fun _ _ => satisfies_pure env rfl
  | ok et =>
    rcases et with ⟨e', typed⟩
    refine satisfies_bind env (satisfies_true env _) fun free _ => ?_
    exact satisfies_bind env (satisfies_true env _) fun judged _ => satisfies_pure env rfl

/-- `validate`, clean, answers the decision on a read with the `retry` asked. -/
theorem passes_validate (env : Env) (c : Ctx ReplayM) (e : Expr) (d : Layout.Doc) (atoms : Array Atom)
    (renderMs : Nat) (retry : Bool) :
    Passes env ((validate e d atoms problemsCell renderMs retry).run c) fun p =>
      p.2.retry = retry ∧ Answered p.1 p.2 := by
  unfold validate
  simp only [ReaderT.run_bind, run_renderIn_framed]
  refine passes_bind env (P := fun p : Read × Found => p.1.retry = retry)
    (passes_of_satisfies (satisfies_framed env (readFormula_retry env c e d atoms retry)) (keeps_framed env _))
    fun ⟨rd, f⟩ => ?_
  by_cases hts : (Validate.tokenize rd.tex).isEmpty = false
  · refine passes_bind env (passes_report env c e renderMs rd f hts) fun v => ?_
    exact passes_pure env fun hv hr => ⟨hr, fun _ => hv⟩
  · refine passes_bind_keeps env (keeps_report env c e renderMs rd f) fun v => ?_
    exact passes_pure env fun hr => ⟨hr, fun h => absurd h hts⟩

/-- The levels of explicitness, clean, end on a clear read, given the
verdict they start from is the decision's. -/
theorem passes_levels (env : Env) (c : Ctx ReplayM) (e : Expr)
    (renderAt : Nat → RenderIn ReplayM (Layout.Doc × Array Atom)) (first : Layout.Doc × Array Atom × Nat) :
    ∀ (left level : Nat) (d : Layout.Doc) (atoms : Array Atom) (renderMs : Nat) (v : Render.Verdict)
      (r : Read) (best : Option (Layout.Doc × Array Atom × Nat)),
      Passes env ((checked.levels e problemsCell renderAt first left level d atoms renderMs v r best).run c)
        fun p => Answered v r → Clear p.2
  | 0, level, d, atoms, renderMs, v, r, best => by
    unfold checked.levels
    refine passes_run_ite env c _ (fun hv => ?_) fun hv => ?_
    · have hv := Verdict.eq_done_of_beq hv
      exact passes_pure env fun ha hts => ⟨(ha hts).1, (ha hts).2.symm.trans hv⟩
    · rcases hb : (if v == .open && best.isNone then some (d, atoms, renderMs) else best).getD first with ⟨db, ab, mb⟩
      simp only [hb, ReaderT.run_bind]
      refine passes_bind env (passes_validate env c e db ab mb false) fun ⟨v', r'⟩ => ?_
      exact passes_pure env fun ⟨hr, ha'⟩ _ hts => ⟨(ha' hts).1, decide_done_of_not_retry r' hr⟩
  | left + 1, level, d, atoms, renderMs, v, r, best => by
    unfold checked.levels
    refine passes_run_ite env c _ (fun hv => ?_) fun hv => ?_
    · have hv := Verdict.eq_done_of_beq hv
      exact passes_pure env fun ha hts => ⟨(ha hts).1, (ha hts).2.symm.trans hv⟩
    · simp only [ReaderT.run_bind, run_renderIn_framed, run_now]
      refine passes_bind_keeps env (keeps_now env) fun t1 => ?_
      refine passes_bind_keeps env (keeps_framed env _) fun ⟨d', atoms'⟩ => ?_
      refine passes_bind_keeps env (keeps_now env) fun now => ?_
      refine passes_run_ite env c _ (fun _ => passes_levels env c e renderAt first left _ d atoms renderMs v r _)
        fun _ => ?_
      simp only [ReaderT.run_bind, run_withReader]
      refine passes_bind env (passes_validate env _ e d' atoms' _ true) fun ⟨v', r'⟩ => ?_
      exact (passes_levels env c e renderAt first left _ d' atoms' _ v' r' _).mono fun p hp ⟨_, ha'⟩ _ => hp ha'

/-- `checked`, clean, ends on a clear read. -/
theorem passes_checked (env : Env) (c : Ctx ReplayM) (e : Expr)
    (renderAt : Nat → RenderIn ReplayM (Layout.Doc × Array Atom)) :
    Passes env ((checked e problemsCell renderAt).run c) fun p => Clear p.2 := by
  unfold checked
  simp only [ReaderT.run_bind, run_read, pure_bind, run_renderIn_framed, run_now]
  refine passes_bind_keeps env (keeps_now env) fun t0 => ?_
  refine passes_bind_keeps env (keeps_framed env _) fun ⟨d₀, atoms₀⟩ => ?_
  refine passes_bind_keeps env (keeps_now env) fun now => ?_
  refine passes_bind env (passes_validate env c e d₀ atoms₀ _ _) fun ⟨v, r⟩ => ?_
  exact (passes_levels env c e renderAt _ _ _ d₀ atoms₀ _ v r none).mono fun p hp h => hp h.2

/-- `renderTop`, under the host's problems cell with no atoms yet, clean,
ends on a clear read. -/
theorem passes_renderTop (env : Env) (c : Ctx ReplayM) (e : Expr) (hp : c.problems = some problemsCell)
    (ha : c.atoms = none) :
    Passes env ((renderTop e).run c) fun p => ∀ r, p.2 = some r → Clear r := by
  unfold renderTop
  simp only [ReaderT.run_bind, run_read, pure_bind, hp, ha]
  refine passes_bind env (passes_checked env c e _) fun ⟨d, r⟩ => ?_
  exact passes_pure env fun hr r' h => by cases h; exact hr

/-- Opening a binder changes the scope alone. -/
theorem passes_withBinder' {α : Type} (env : Env) (c₀ c : Ctx ReplayM) (hp : c.problems = c₀.problems)
    (ha : c.atoms = c₀.atoms) (n : Name) (bi : BinderInfo) (t : Expr) {k : Expr → RenderIn ReplayM α} {P : α → Prop}
    (hk : ∀ x c', c'.problems = c₀.problems → c'.atoms = c₀.atoms → Passes env ((k x).run c') P) :
    Passes env ((withBinder n bi t k).run c) P := by
  show Passes env (Replay.withLocal n bi t fun x => (k x).run { c with scope := c.scope.push (x.fvarId!, n, t) }) P
  exact passes_withLocal env n bi t fun x => hk x _ hp ha

theorem passes_withPart_go' {α : Type} (env : Env) (c₀ : Ctx ReplayM) (p : Part) {k : Expr → RenderIn ReplayM α}
    {P : α → Prop} (hk : ∀ x c', c'.problems = c₀.problems → c'.atoms = c₀.atoms → Passes env ((k x).run c') P) :
    ∀ (n : Nat) (i : Nat) (xs : Array Expr) (c : Ctx ReplayM), c.problems = c₀.problems → c.atoms = c₀.atoms →
      p.scope.size - i ≤ n → Passes env ((withPart.go p k i xs).run c) P := by
  intro n
  induction n with
  | zero =>
    intro i xs c hp ha hn
    rw [withPart.go]
    have : ¬ i < p.scope.size := by omega
    simp only [this, ↓reduceDIte, run_withReader]
    exact hk _ _ hp ha
  | succ n ih =>
    intro i xs c hp ha hn
    rw [withPart.go]
    split
    · exact passes_withBinder' env c₀ c hp ha _ _ _ fun x c' hp' ha' => ih (i + 1) (xs.push x) c' hp' ha' (by omega)
    · simp only [run_withReader]
      exact hk _ _ hp ha

/-- Opening a part's scope changes neither the problems cell nor the atoms. -/
theorem passes_withPart' {α : Type} (env : Env) (c : Ctx ReplayM) (p : Part) {k : Expr → RenderIn ReplayM α}
    {P : α → Prop} (hk : ∀ x c', c'.problems = c.problems → c'.atoms = c.atoms → Passes env ((k x).run c') P) :
    Passes env ((withPart p k).run c) P :=
  passes_withPart_go' env c p hk _ 0 #[] c rfl rfl (Nat.le_refl _)

/-- A part printed, under the host's problems cell with no atoms yet, clean,
comes with a clear read. -/
theorem passes_printRead (env : Env) (c : Ctx ReplayM) (q : Part) (hp : c.problems = some problemsCell)
    (ha : c.atoms = none) : Passes env ((printRead q).run c) fun p => ∀ r, p.2 = some r → Clear r := by
  unfold printRead
  rw [run_renderIn_isolated]
  exact passes_isolated env (passes_withPart' env c q fun x c' hp' ha' =>
    passes_renderTop env c' x (hp'.trans hp) (ha'.trans ha))

/-! ## The part -/

/-- **A part printed with no problem is a decision that found none.** When a
part's printing under validation (the context's problems cell the host's,
no atoms yet) answers a text with what was read, and logs no problem, then
for a text with tokens the decision on what was read found no problem and
is `done`. -/
theorem decided_of_clean (R : Record) (q : Part) (hp : R.ctx.problems = some problemsCell) (ha : R.ctx.atoms = none)
    {d : Layout.Doc} {r : Read} (h : eval R (printRead q) = .ok (d, some r))
    (hc : (logs R (printRead q)).problems.isEmpty = true) (hts : (Validate.tokenize r.tex).isEmpty = false) :
    (Render.decide r).problem = none ∧ (Render.decide r).verdict = .done := by
  unfold eval at h
  unfold logs at hc
  rcases hr : Replay.run R.env (initial R.env) ((printRead q).run R.ctx) with ⟨res, s'⟩
  rw [hr] at h hc
  simp only at h hc
  subst h
  exact ((passes_printRead R.env R.ctx q hp ha) _ _ _ hr hc).2 _ rfl r rfl hts

/-- **A part printed with no problem, the record's validator accepts.** When
a part's printing under validation answers a text with what was read and
logs no problem, the text has tokens, and no two of its free variables
print alike, the validator the record gives accepts the text printed as
the part. -/
theorem accepts_of_clean (R : Record) (q : Part) (hp : R.ctx.problems = some problemsCell) (ha : R.ctx.atoms = none)
    {d : Layout.Doc} {r : Read} (h : eval R (printRead q) = .ok (d, some r))
    (hc : (logs R (printRead q)).problems.isEmpty = true) (hts : (Validate.tokenize r.tex).isEmpty = false)
    (hal : r.alike = false) :
    (Validator.ofRecord R).Accepts ((Notation.ofRecord R (Validator.ofRecord R)).text q) q :=
  let ⟨hn, hd⟩ := decided_of_clean R q hp ha h hc hts
  accepts_of_decide R q h hd hn hal

end Imprimatur.Model
