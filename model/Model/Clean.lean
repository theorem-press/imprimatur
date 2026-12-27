/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Model.Frame

/-!
# A clean print is a decision that found no problem, over programs

Over the views' computations as syntax (docs/verified-extraction.md,
phase H). The predicates are lifted to
programs (`PPasses p` is `Passes (Prog.run p)`, `PMarks` likewise), and
every program keeps the problems (`keeps_run`), so a bind passes with what
its second part says whatever its first does (`ppasses_bind_keeps`), and
the proofs are short. The laws over the pure host
are in `Model.Host`.
-/

namespace Imprimatur.Model

open Lean Render Views Replay Prog

/-! ## The predicates, of programs -/

/-- A program passes with `P`: its run does. -/
def PPasses {α : Type} (env : Env) (p : Prog α) (P : α → Prop) : Prop := Passes env (Prog.run p) P

/-- A program marks the problems: its run does. -/
def PMarks {α : Type} (env : Env) (p : Prog α) : Prop := Marks env (Prog.run p)

section
variable (env : Env)

theorem ppasses_pure {α : Type} {a : α} {P : α → Prop} (h : P a) : PPasses env (pure a : Prog α) P := passes_pure env h
theorem ppasses_bind {α β : Type} {x : Prog α} {k : α → Prog β} {P : α → Prop} {Q : β → Prop}
    (hx : PPasses env x P) (hk : ∀ a, PPasses env (k a) fun b => P a → Q b) : PPasses env (x >>= k) Q := by
  unfold PPasses; rw [Prog.run_bind]; exact passes_bind env hx hk
theorem ppasses_bind_keeps {α β : Type} {x : Prog α} {k : α → Prog β} {Q : β → Prop}
    (hk : ∀ a, PPasses env (k a) Q) : PPasses env (x >>= k) Q := by
  unfold PPasses; rw [Prog.run_bind]; exact passes_bind_keeps env (keeps_run env x) hk
theorem ppasses_ite {α : Type} (p : Prop) {_ : Decidable p} {x y : Prog α} {P : α → Prop}
    (hx : p → PPasses env x P) (hy : ¬ p → PPasses env y P) : PPasses env (if p then x else y) P := by
  split
  · exact hx ‹_›
  · exact hy ‹_›
theorem ppasses_of_satisfies {α : Type} {x : Prog α} {P : α → Prop} (hs : Satisfies env (Prog.run x) P) :
    PPasses env x P := passes_of_satisfies hs (keeps_run env x)
theorem ppasses_of_pmarks {α : Type} {x : Prog α} {P : α → Prop} (hm : PMarks env x) : PPasses env x P :=
  passes_of_marks hm (keeps_run env x)
theorem pmarks_of_pgrows {α : Type} {x : Prog α} (hx : PGrows env x) : PMarks env x := marks_of_grows hx
theorem pmarks_bind_left {α β : Type} {x : Prog α} {k : α → Prog β} (hx : PMarks env x) : PMarks env (x >>= k) := by
  unfold PMarks; rw [Prog.run_bind]; exact marks_bind_left env hx fun a => keeps_run env (k a)
theorem ppasses_isolated {α : Type} {x : Prog α} {P : α → Prop} (hx : PPasses env x P) :
    PPasses env (Host.isolated x : Prog α) P := by
  unfold PPasses; rw [Prog.run_isolated]; exact passes_isolated env hx
theorem ppasses_withLocal {α : Type} (n : Name) (bi : BinderInfo) (t : Expr) {k : Expr → Prog α} {P : α → Prop}
    (hk : ∀ x, PPasses env (k x) P) : PPasses env (Host.withLocal n bi t k : Prog α) P := by
  unfold PPasses; rw [Prog.run_withLocal]; exact passes_withLocal env n bi t hk

end

/-! ## The report -/

/-- The decision's problem, pushed, keeps the problems: as every program does. -/
theorem keeps_pushDecision (env : Env) (c : Ctx Prog) (e : Expr) (rd : Read) (f : Found) (dec : Decision) :
    PKeeps env ((pushDecision e Prog.problemsCell rd f dec).run c) := pkeeps_all env _

/-- The report keeps the problems: as every program does. -/
theorem keeps_report (env : Env) (c : Ctx Prog) (e : Expr) (rd : Read) (f : Found) (timing : Bool := true) :
    PKeeps env ((report e Prog.problemsCell rd f timing).run c) := pkeeps_all env _

/-- **The report, clean, is a decision that found no problem.** When the
report leaves no problem logged, `decide` found none with what was read,
and the verdict answered is the decision's. -/
theorem passes_report (env : Env) (c : Ctx Prog) (e : Expr) (rd : Read) (f : Found) (timing : Bool := true) :
    PPasses env ((report e Prog.problemsCell rd f timing).run c) fun v =>
      (Render.decide rd).problem = none ∧ v = (Render.decide rd).verdict := by
  unfold report
  psimp_run
  refine ppasses_bind_keeps env fun _ => ?_
  refine ppasses_bind_keeps env fun _ => ?_
  refine ppasses_ite env _ (fun _ => ?_) fun _ => ?_
  · exact ppasses_of_pmarks env (pmarks_bind_left env (pmarks_of_pgrows env (pgrows_problemsPush env _)))
  · by_cases hv : (Render.decide rd).verdict = .done
    · simp only [hv, Verdict.beq_done]
      refine ppasses_bind_keeps env fun _ => ?_
      cases hp : (Render.decide rd).problem with
      | some p => exact ppasses_of_pmarks env (pmarks_bind_left env (pmarks_of_pgrows env (grows_pushDecision env c e rd f _ hp)))
      | none =>
        refine ppasses_bind_keeps env fun _ => ?_
        refine ppasses_bind_keeps env fun _ => ?_
        exact ppasses_pure env ⟨rfl, rfl⟩
    · simp only [Verdict.beq_done_eq_false hv, Bool.false_eq_true, ↓reduceIte]
      refine ppasses_bind_keeps env fun _ => ?_
      exact ppasses_pure env ⟨decide_not_done rd hv, rfl⟩

/-! ## From the reading back to the print -/

/-- What `readFormula` reads has the `retry` it was asked with. -/
theorem readFormula_retry (env : Env) (c : Ctx Prog) (e : Expr) (d : Layout.Doc) (atoms : Array Atom)
    (retry : Bool) : Satisfies env (Prog.run ((readFormula e d atoms retry).run c)) fun p => p.1.retry = retry := by
  unfold readFormula
  simp only [ReaderT.run_bind, Prog.run_bind, run_read, pure_bind]
  refine satisfies_bind env (satisfies_true env _) fun t0 _ => ?_
  refine satisfies_bind env (satisfies_true env _) fun h₀ _ => ?_
  refine satisfies_bind env (satisfies_true env _) fun sort _ => ?_
  rcases hs : Validate.readBackSteps _ (Validate.tokenize (d.render 100000)) sort with ⟨rs, flags, steps⟩
  refine satisfies_bind env (satisfies_true env _) fun tParsed _ => ?_
  refine satisfies_run_ite env _ _ (satisfies_pure env rfl) ?_
  refine satisfies_bind env (satisfies_true env _) fun debug _ => ?_
  simp only [Prog.andThen_done_left, Prog.readerT_bind_apply, Prog.run_bind]
  refine satisfies_bind env (satisfies_true env _) fun res _ => ?_
  cases res with
  | error msg =>
    refine satisfies_run_ite env _ _ ?_ (satisfies_pure env rfl)
    simp only [ReaderT.run_bind, Prog.run_bind]
    exact satisfies_bind env (satisfies_true env _) fun _ _ => satisfies_pure env rfl
  | ok et =>
    rcases et with ⟨e', typed⟩
    simp only [Prog.readerT_bind_apply, Prog.run_bind]
    refine satisfies_bind env (satisfies_true env _) fun free _ => ?_
    exact satisfies_bind env (satisfies_true env _) fun judged _ => satisfies_pure env rfl

/-- `validateWith`, clean, answers the decision on a read with the `retry` asked. -/
theorem passes_validateWith (env : Env) (c : Ctx Prog) (e : Expr) (d : Layout.Doc) (atoms : Array Atom)
    (retry : Bool) :
    PPasses env ((validateWith e d atoms Prog.problemsCell retry).run c) fun p =>
      p.2.1.retry = retry ∧ Answered p.1 p.2.1 := by
  unfold validateWith
  simp only [ReaderT.run_bind]
  refine ppasses_bind env (P := fun p : Read × Found => p.1.retry = retry) (ppasses_of_satisfies env ?_)
    fun ⟨rd, f⟩ => ?_
  · show Satisfies env (Prog.run ((Host.framed (readFormula e d atoms retry)).run c)) _
    rw [run_renderIn_framed]
    exact satisfies_framed env (readFormula_retry env c e d atoms retry)
  refine ppasses_bind env (passes_report env c e rd f) fun v => ?_
  exact ppasses_pure env fun hv hr => ⟨hr, hv⟩

/-- `validate`, clean, answers the decision on a read with the `retry` asked. -/
theorem passes_validate (env : Env) (c : Ctx Prog) (e : Expr) (d : Layout.Doc) (atoms : Array Atom)
    (retry : Bool) :
    PPasses env ((validate e d atoms Prog.problemsCell retry).run c) fun p =>
      p.2.retry = retry ∧ Answered p.1 p.2 := by
  unfold validate
  simp only [ReaderT.run_bind]
  refine ppasses_bind env (passes_validateWith env c e d atoms retry) fun ⟨v, rd, f⟩ => ?_
  exact ppasses_pure env fun h => h

/-- The levels of explicitness, clean, end on a clear read, given the
verdict they start from is the decision's. -/
theorem passes_levels (env : Env) (c : Ctx Prog) (e : Expr)
    (renderAt : Nat → RenderIn Prog (Layout.Doc × Array Atom)) (first : Layout.Doc × Read × Found) :
    ∀ (left level : Nat) (d : Layout.Doc) (atoms : Array Atom) (v : Render.Verdict)
      (r : Read) (f : Found) (best : Option (Layout.Doc × Read × Found)),
      PPasses env ((checked.levels e Prog.problemsCell renderAt first left level d atoms v r f best).run c)
        fun p => Answered v r → Clear p.2
  | 0, level, d, atoms, v, r, f, best => by
    unfold checked.levels
    rw [run_ite]
    refine ppasses_ite env _ (fun hv => ?_) fun hv => ?_
    · have hv := Verdict.eq_done_of_beq hv
      exact ppasses_pure env fun ha => ⟨ha.1, ha.2.symm.trans hv⟩
    · rcases hb : (if v == .open && best.isNone then some (d, r, f) else best).getD first with ⟨db, rb, fb⟩
      simp only [hb, ReaderT.run_bind]
      refine ppasses_bind env (passes_report env c e { rb with retry := false } fb false) fun v' => ?_
      exact ppasses_pure env fun ⟨hp, _⟩ _ => ⟨hp, decide_done_of_not_retry _ rfl⟩
  | left + 1, level, d, atoms, v, r, f, best => by
    unfold checked.levels
    rw [run_ite]
    refine ppasses_ite env _ (fun hv => ?_) fun hv => ?_
    · have hv := Verdict.eq_done_of_beq hv
      exact ppasses_pure env fun ha => ⟨ha.1, ha.2.symm.trans hv⟩
    · simp only [ReaderT.run_bind]
      refine ppasses_bind_keeps env fun _ => ?_
      refine ppasses_bind_keeps env fun ⟨d', atoms'⟩ => ?_
      refine ppasses_bind_keeps env fun _ => ?_
      rw [run_ite]
      refine ppasses_ite env _ (fun _ => passes_levels env c e renderAt first left _ d atoms v r f _) fun _ => ?_
      simp only [ReaderT.run_bind, run_withReader]
      refine ppasses_bind env (passes_validateWith env _ e d' atoms' true) fun ⟨v', r', f'⟩ => ?_
      exact (passes_levels env c e renderAt first left _ d' atoms' v' r' f' _).mono fun p hp ⟨_, ha'⟩ _ => hp ha'

/-- `checked`, clean, ends on a clear read. -/
theorem passes_checked (env : Env) (c : Ctx Prog) (e : Expr)
    (renderAt : Nat → RenderIn Prog (Layout.Doc × Array Atom)) :
    PPasses env ((checked e Prog.problemsCell renderAt).run c) fun p => Clear p.2 := by
  unfold checked
  simp only [ReaderT.run_bind, run_read, pure_bind]
  refine ppasses_bind_keeps env fun _ => ?_
  refine ppasses_bind_keeps env fun ⟨d₀, atoms₀⟩ => ?_
  refine ppasses_bind_keeps env fun _ => ?_
  refine ppasses_bind env (passes_validateWith env c e d₀ atoms₀ _) fun ⟨v, r, f⟩ => ?_
  exact (passes_levels env c e renderAt _ _ _ d₀ atoms₀ v r f none).mono fun p hp h => hp h.2

/-- `renderTop`, under the syntax's problems cell with no atoms yet, clean,
ends on a clear read. -/
theorem passes_renderTop (env : Env) (c : Ctx Prog) (e : Expr) (hp : c.problems = some Prog.problemsCell)
    (ha : c.atoms = none) :
    PPasses env ((renderTop e).run c) fun p => ∀ r, p.2 = some r → Clear r := by
  unfold renderTop
  simp only [ReaderT.run_bind, run_read, pure_bind, hp, ha]
  refine ppasses_bind env (passes_checked env c e _) fun ⟨d, r⟩ => ?_
  exact ppasses_pure env fun hr r' h => by cases h; exact hr

/-- Opening a binder changes the scope alone. -/
theorem passes_withBinder' {α : Type} (env : Env) (c₀ c : Ctx Prog) (hp : c.problems = c₀.problems)
    (ha : c.atoms = c₀.atoms) (n : Name) (bi : BinderInfo) (t : Expr) {k : Expr → RenderIn Prog α} {P : α → Prop}
    (hk : ∀ x c', c'.problems = c₀.problems → c'.atoms = c₀.atoms → PPasses env ((k x).run c') P) :
    PPasses env ((withBinder n bi t k).run c) P :=
  ppasses_withLocal env n bi t fun x => hk x _ hp ha

theorem passes_withPart_go' {α : Type} (env : Env) (c₀ : Ctx Prog) (p : Part) {k : Expr → RenderIn Prog α}
    {P : α → Prop} (hk : ∀ x c', c'.problems = c₀.problems → c'.atoms = c₀.atoms → PPasses env ((k x).run c') P) :
    ∀ (n : Nat) (i : Nat) (xs : Array Expr) (c : Ctx Prog), c.problems = c₀.problems → c.atoms = c₀.atoms →
      p.scope.size - i ≤ n → PPasses env ((withPart.go p k i xs).run c) P := by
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
theorem passes_withPart' {α : Type} (env : Env) (c : Ctx Prog) (p : Part) {k : Expr → RenderIn Prog α}
    {P : α → Prop} (hk : ∀ x c', c'.problems = c.problems → c'.atoms = c.atoms → PPasses env ((k x).run c') P) :
    PPasses env ((withPart p k).run c) P :=
  passes_withPart_go' env c p hk _ 0 #[] c rfl rfl (Nat.le_refl _)

/-- A part printed, under the syntax's problems cell with no atoms yet,
clean, comes with a clear read. -/
theorem passes_printRead (env : Env) (c : Ctx Prog) (q : Part) (hp : c.problems = some Prog.problemsCell)
    (ha : c.atoms = none) : PPasses env ((printRead q).run c) fun p => ∀ r, p.2 = some r → Clear r := by
  unfold printRead
  exact ppasses_isolated env (passes_withPart' env c q fun x c' hp' ha' =>
    passes_renderTop env c' x (hp'.trans hp) (ha'.trans ha))

/-! ## The part -/

/-- **A part printed with no problem is a decision that found none.** -/
theorem decided_of_clean (R : Transcript) (q : Part) (hp : R.ctx.problems = some Prog.problemsCell)
    (ha : R.ctx.atoms = none) {d : Layout.Doc} {r : Read} (h : eval R (printRead q) = .ok (d, some r))
    (hc : (logs R (printRead q)).problems.isEmpty = true) :
    (Render.decide r).problem = none ∧ (Render.decide r).verdict = .done := by
  unfold eval at h
  unfold logs at hc
  rcases hr : Replay.run R.env (initial R.env) (Prog.run ((printRead q).run R.ctx)) with ⟨res, s'⟩
  rw [hr] at h hc
  simp only at h hc
  subst h
  exact ((passes_printRead R.env R.ctx q hp ha) _ _ _ hr hc).2 _ rfl r rfl

/-- **A part printed with no problem, the transcript's validator accepts.** -/
theorem accepts_of_clean (R : Transcript) (q : Part) (hp : R.ctx.problems = some Prog.problemsCell)
    (ha : R.ctx.atoms = none) {d : Layout.Doc} {r : Read} (h : eval R (printRead q) = .ok (d, some r))
    (hc : (logs R (printRead q)).problems.isEmpty = true) :
    (Validator.ofTranscript R).Accepts ((Notation.ofTranscript R (Validator.ofTranscript R)).text q) q :=
  let ⟨hn, hd⟩ := decided_of_clean R q hp ha h hc
  accepts_of_decide R q h hd hn

end Imprimatur.Model
