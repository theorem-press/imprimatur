/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Model.Verdict
import Model.Keep

/-!
# The frame, over programs

Over the views' computations as syntax (docs/verified-extraction.md,
phase H): what follows the verdict keeps
the problems, and a decision that names a problem grows them, of the
programs run by the interpreter. The predicates are lifted to programs
(`PKeeps p` is `Keeps (Prog.run p)`, and `PGrows` likewise), with a law
for each of the program's forms, from the interpreter's laws and
`Model.Host`'s: so the proofs step through a program as through a
computation of the pure host, and never rewrite under the interpreter,
which would make their terms too large.
-/

namespace Imprimatur.Model

open Lean Render Views Replay Prog

/-! ## The predicates, of programs -/

/-- A program keeps the problems: its run does. -/
def PKeeps {α : Type} (env : Env) (p : Prog α) : Prop := Keeps env (Prog.run p)

/-- A program grows the problems: its run does. -/
def PGrows {α : Type} (env : Env) (p : Prog α) : Prop := Grows env (Prog.run p)

/-- **Every program keeps the problems** (`keeps_run`). -/
theorem pkeeps_all {α : Type} (env : Env) (p : Prog α) : PKeeps env p := keeps_run env p

section
variable (env : Env)

theorem pkeeps_pure {α : Type} (a : α) : PKeeps env (pure a : Prog α) := keeps_pure env a
theorem pkeeps_hostFail {α : Type} (msg : String) : PKeeps env (Host.fail msg : Prog α) := keeps_hostFail env msg
theorem pkeeps_bind {α β : Type} {x : Prog α} {k : α → Prog β} (hx : PKeeps env x) (hk : ∀ a, PKeeps env (k a)) :
    PKeeps env (x >>= k) := by
  unfold PKeeps; rw [Prog.run_bind]; exact keeps_bind env hx hk
theorem pkeeps_map {α β : Type} (f : α → β) {x : Prog α} (hx : PKeeps env x) : PKeeps env (f <$> x) := by
  unfold PKeeps; rw [Prog.run_map]; exact keeps_map env f hx
theorem pkeeps_ite {α : Type} (p : Prop) {_ : Decidable p} {x y : Prog α} (hx : PKeeps env x) (hy : PKeeps env y) :
    PKeeps env (if p then x else y) := by
  split <;> assumption
theorem pkeeps_attempt {α : Type} {x : Prog α} (hx : PKeeps env x) : PKeeps env (Host.attempt x : Prog (Option α)) := by
  unfold PKeeps; rw [Prog.run_attempt]; exact keeps_attempt env hx
theorem pkeeps_guard {α : Type} {x : Prog α} (hx : PKeeps env x) :
    PKeeps env (Host.guard x : Prog (Except String α)) := by
  unfold PKeeps; rw [Prog.run_guard]; exact keeps_guard env hx
theorem pkeeps_withLocal {α : Type} (n : Name) (bi : BinderInfo) (t : Expr) {k : Expr → Prog α}
    (hk : ∀ x, PKeeps env (k x)) : PKeeps env (Host.withLocal n bi t k : Prog α) := by
  unfold PKeeps; rw [Prog.run_withLocal]; exact keeps_hostWithLocal env n bi t hk

theorem pkeeps_forIn_list {α β : Type} (f : α → β → Prog (ForInStep β)) (hf : ∀ a b, PKeeps env (f a b)) :
    ∀ (l : List α) (init : β), PKeeps env (forIn l init f)
  | [], init => pkeeps_pure env init
  | a :: l, init => by
    rw [List.forIn_cons]
    refine pkeeps_bind env (hf a init) fun step => ?_
    cases step with
    | done b => exact pkeeps_pure env b
    | yield b => exact pkeeps_forIn_list f hf l b

theorem pkeeps_forIn_array {α β : Type} (f : α → β → Prog (ForInStep β)) (hf : ∀ a b, PKeeps env (f a b))
    (xs : Array α) (init : β) : PKeeps env (forIn xs init f) := by
  rw [← Array.forIn_toList]
  exact pkeeps_forIn_list env f hf xs.toList init

theorem pkeeps_mapM'_list {α β : Type} (f : α → Prog β) (hf : ∀ a, PKeeps env (f a)) :
    ∀ (l : List α), PKeeps env (l.mapM' f)
  | [] => pkeeps_pure env []
  | a :: l => by
    simp only [List.mapM']
    exact pkeeps_bind env (hf a) fun _ => pkeeps_bind env (pkeeps_mapM'_list f hf l) fun _ => pkeeps_pure env _

theorem pkeeps_arrayMapM {α β : Type} (f : α → Prog β) (hf : ∀ a, PKeeps env (f a)) (xs : Array α) :
    PKeeps env (xs.mapM f) := by
  rw [Array.mapM_eq_mapM_toList, ← List.mapM'_eq_mapM]
  exact pkeeps_map env _ (pkeeps_mapM'_list env f hf xs.toList)

/-- Each of the host's operations, as a node of the syntax, keeps the
problems: its run is the pure host's method (`bind_pure`). -/
theorem pkeeps_op (q : Op) (h : Keeps env (Op.run q : ReplayM q.ans)) : PKeeps env (Prog.ask q) := by
  unfold PKeeps; rw [Prog.run_ask]; exact h

theorem pkeeps_print (strip : Array Name) (e : Expr) (explicit : Bool) (width : Nat) :
    PKeeps env (Host.print strip e explicit width : Prog String) := pkeeps_op env (.print strip e explicit width) (keeps_print env strip e explicit width)
theorem pkeeps_instantiate (e : Expr) : PKeeps env (Host.instantiate e : Prog Expr) :=
  pkeeps_op env (.instantiate e) (keeps_instantiate env e)
theorem pkeeps_typeKey (t : Expr) : PKeeps env (Host.typeKey t : Prog String) := pkeeps_op env (.typeKey t) (keeps_typeKey env t)
theorem pkeeps_openHoles (e : Expr) : PKeeps env (Host.openHoles e : Prog (Array MVarId)) :=
  pkeeps_op env (.openHoles e) (keeps_openHoles env e)
theorem pkeeps_mvarType? (h : MVarId) : PKeeps env (Host.mvarType? h : Prog (Option Expr)) :=
  pkeeps_op env (.mvarType? h) (keeps_mvarType? env h)
theorem pkeeps_record (tex : String) (explicit : Nat) (verdict : String) (e e' : Expr) (den : Option Expr) (agreed : Bool)
    (skeleton : Option Expr) : PKeeps env (Host.record tex explicit verdict e e' den agreed skeleton : Prog (Except String Unit)) :=
  pkeeps_op env (.record tex explicit verdict e e' den agreed skeleton)
    (keeps_record env tex explicit verdict e e' den agreed skeleton)
theorem pkeeps_event (ev : IndexEvent) : PKeeps env (Host.event ev : Prog Unit) := pkeeps_op env (.event ev) (keeps_event env ev)
theorem pkeeps_localName? (f : FVarId) : PKeeps env (Host.localName? f : Prog (Option Name)) :=
  pkeeps_op env (.localName? f) (keeps_localName? env f)
theorem pkeeps_flag (f : String) : PKeeps env (Host.flag f : Prog Bool) := pkeeps_op env (.flag f) (keeps_flag env f)
theorem pkeeps_now : PKeeps env (Host.now : Prog Nat) := pkeeps_op env .now (keeps_now env)
theorem pkeeps_heartbeats : PKeeps env (Host.heartbeats : Prog Nat) := pkeeps_op env .heartbeats (keeps_heartbeats env)
theorem pkeeps_eprintln (msg : String) : PKeeps env (Host.eprintln msg : Prog Unit) :=
  pkeeps_op env (.eprintln msg) (keeps_eprintln env msg)
theorem pkeeps_trace (msg : Prog String) : PKeeps env (Host.trace msg : Prog Unit) := keeps_pure env ()
theorem pkeeps_checking : PKeeps env (Host.checking : Prog Bool) := pkeeps_op env .checking (keeps_checking env)
theorem pkeeps_logging : PKeeps env (Host.logging : Prog Bool) := pkeeps_op env .logging (keeps_logging env)
theorem pkeeps_mark (name : String) : PKeeps env (Host.mark name : Prog Unit) := pkeeps_op env (.mark name) (keeps_mark env name)
theorem pkeeps_timing (what since : String) (spans : List (String × String × String)) (fields : List (String × Json)) :
    PKeeps env (Host.timing what since spans fields : Prog Unit) := pkeeps_op env (.timing what since spans fields) (keeps_timing env what since spans fields)
theorem pkeeps_note (kind : String) (decided against : Bool) (what : String) :
    PKeeps env (Host.note kind decided against what : Prog Unit) := pkeeps_op env (.note kind decided against what) (keeps_note env kind decided against what)
theorem pkeeps_log (spans : List (String × String × String)) (fields : List (String × Json)) :
    PKeeps env (Host.log spans fields : Prog Unit) := pkeeps_op env (.log spans fields) (keeps_log env spans fields)
theorem pkeeps_problemsGet : PKeeps env Prog.problemsCell.get := pkeeps_op env .getProblems (keeps_problemsGet env)
theorem pkeeps_problemsPush (msg : String) : PKeeps env (Prog.problemsCell.modify fun x => x.push msg) :=
  pkeeps_op env (.modifyProblems _) (keeps_problemsPush env msg)

theorem pgrows_problemsPush (msg : String) : PGrows env (Prog.problemsCell.modify fun x => x.push msg) := by
  unfold PGrows; rw [Prog.run_problemsCell_modify]; exact grows_problemsPush env msg
theorem pgrows_bind_left {α β : Type} {x : Prog α} {k : α → Prog β} (hx : PGrows env x) (hk : ∀ a, PKeeps env (k a)) :
    PGrows env (x >>= k) := by
  unfold PGrows; rw [Prog.run_bind]; exact grows_bind_left env hx hk
theorem pgrows_bind_right {α β : Type} {x : Prog α} {k : α → Prog β} (hx : PKeeps env x) (hk : ∀ a, PGrows env (k a)) :
    PGrows env (x >>= k) := by
  unfold PGrows; rw [Prog.run_bind]; exact grows_bind_right env hx hk
theorem pgrows_ite {α : Type} (p : Prop) {_ : Decidable p} {x y : Prog α} (hx : PGrows env x) (hy : PGrows env y) :
    PGrows env (if p then x else y) := by
  split <;> assumption

end

/-! ## The renderer, run in a context

Each of the renderer's operations, run in a context, is the syntax's own
node, by definition. -/

theorem run_ite {α : Type} (p : Prop) {_ : Decidable p} (x y : RenderIn Prog α) (c : Ctx Prog) :
    (if p then x else y).run c = if p then x.run c else y.run c := by
  split <;> rfl
theorem run_liftM {α : Type} (x : Prog α) (c : Ctx Prog) : (liftM x : RenderIn Prog α).run c = x := rfl
theorem run_forIn_list {α β : Type} (c : Ctx Prog) (f : α → β → RenderIn Prog (ForInStep β)) :
    ∀ (l : List α) (init : β), (forIn l init f).run c = forIn l init fun a b => (f a b).run c
  | [], init => rfl
  | a :: l, init => by
    simp only [List.forIn_cons, ReaderT.run_bind]
    congr
    funext step
    cases step with
    | done b => rfl
    | yield b => exact run_forIn_list c f l b
theorem run_forIn_array {α β : Type} (c : Ctx Prog) (f : α → β → RenderIn Prog (ForInStep β)) (xs : Array α)
    (init : β) : (forIn xs init f).run c = forIn xs init fun a b => (f a b).run c := by
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  exact run_forIn_list c f xs.toList init
theorem run_mapM'_list {α β : Type} (c : Ctx Prog) (f : α → RenderIn Prog β) :
    ∀ (l : List α), (l.mapM' f).run c = l.mapM' fun a => (f a).run c
  | [] => rfl
  | a :: l => by simp only [List.mapM', ReaderT.run_bind, ReaderT.run_pure, run_mapM'_list c f l]
theorem run_arrayMapM {α β : Type} (c : Ctx Prog) (f : α → RenderIn Prog β) (xs : Array α) :
    (xs.mapM f).run c = xs.mapM fun a => (f a).run c := by
  rw [Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList, ReaderT.run_map, ← List.mapM'_eq_mapM,
    ← List.mapM'_eq_mapM, run_mapM'_list]

section
variable (c : Ctx Prog)
theorem run_print (strip : Array Name) (e : Expr) (explicit : Bool) (width : Nat) :
    (Host.print strip e explicit width : RenderIn Prog String).run c = (Host.print strip e explicit width : Prog String) := rfl
theorem run_instantiate (e : Expr) : (Host.instantiate e : RenderIn Prog Expr).run c = (Host.instantiate e : Prog Expr) := rfl
theorem run_typeKey (t : Expr) : (Host.typeKey t : RenderIn Prog String).run c = (Host.typeKey t : Prog String) := rfl
theorem run_openHoles (e : Expr) :
    (Host.openHoles e : RenderIn Prog (Array MVarId)).run c = (Host.openHoles e : Prog (Array MVarId)) := rfl
theorem run_mvarType? (h : MVarId) :
    (Host.mvarType? h : RenderIn Prog (Option Expr)).run c = (Host.mvarType? h : Prog (Option Expr)) := rfl
theorem run_record (tex : String) (explicit : Nat) (verdict : String) (e e' : Expr) (den : Option Expr) (agreed : Bool)
    (skeleton : Option Expr) :
    (Host.record tex explicit verdict e e' den agreed skeleton : RenderIn Prog (Except String Unit)).run c =
      (Host.record tex explicit verdict e e' den agreed skeleton : Prog (Except String Unit)) := rfl
theorem run_event (ev : IndexEvent) : (Host.event ev : RenderIn Prog Unit).run c = (Host.event ev : Prog Unit) := rfl
theorem run_localName? (f : FVarId) :
    (Host.localName? f : RenderIn Prog (Option Name)).run c = (Host.localName? f : Prog (Option Name)) := rfl
theorem run_flag (f : String) : (Host.flag f : RenderIn Prog Bool).run c = (Host.flag f : Prog Bool) := rfl
theorem run_now : (Host.now : RenderIn Prog Nat).run c = (Host.now : Prog Nat) := rfl
theorem run_heartbeats : (Host.heartbeats : RenderIn Prog Nat).run c = (Host.heartbeats : Prog Nat) := rfl
theorem run_eprintln (msg : String) : (Host.eprintln msg : RenderIn Prog Unit).run c = (Host.eprintln msg : Prog Unit) := rfl
theorem run_trace (msg : RenderIn Prog String) :
    (Host.trace msg : RenderIn Prog Unit).run c = (Host.trace (msg.run c) : Prog Unit) := rfl
theorem run_checking : (Host.checking : RenderIn Prog Bool).run c = (Host.checking : Prog Bool) := rfl
theorem run_logging : (Host.logging : RenderIn Prog Bool).run c = (Host.logging : Prog Bool) := rfl
theorem run_mark (name : String) : (Host.mark name : RenderIn Prog Unit).run c = (Host.mark name : Prog Unit) := rfl
theorem run_timing (what since : String) (spans : List (String × String × String)) (fields : List (String × Json)) :
    (Host.timing what since spans fields : RenderIn Prog Unit).run c = (Host.timing what since spans fields : Prog Unit) := rfl
theorem run_note (kind : String) (decided against : Bool) (what : String) :
    (Host.note kind decided against what : RenderIn Prog Unit).run c = (Host.note kind decided against what : Prog Unit) := rfl
theorem run_log (spans : List (String × String × String)) (fields : List (String × Json)) :
    (Host.log spans fields : RenderIn Prog Unit).run c = (Host.log spans fields : Prog Unit) := rfl
theorem run_fail {α : Type} (msg : String) : (Host.fail msg : RenderIn Prog α).run c = (Host.fail msg : Prog α) := rfl
theorem run_attempt {α : Type} (x : RenderIn Prog α) :
    (Render.attempt x).run c = (Host.attempt (x.run c) : Prog (Option α)) := rfl
theorem run_budgeted {α : Type} (x : RenderIn Prog α) :
    (budgeted x).run c = (Host.guard (x.run c) : Prog (Except String α)) := rfl
theorem run_hostAttempt {α : Type} (x : RenderIn Prog α) :
    (Host.attempt x : RenderIn Prog (Option α)).run c = (Host.attempt (x.run c) : Prog (Option α)) := rfl
theorem run_categoriesStyle : (categoriesStyle : RenderIn Prog String).run c = pure c.categoriesStyle := rfl
theorem run_ctxEnv :
    (ctxEnv : RenderIn Prog Gather.Env).run c =
      pure { c.env with fvarType? := fun f => (c.scope.find? (·.1 == f)).map (·.2.2) } := rfl
theorem run_noteRead (kind : String) (decided against : Bool) (what : String) :
    (noteRead kind decided against what : RenderIn Prog Unit).run c = (Host.note kind decided against what : Prog Unit) := rfl
end

theorem pkeeps_withBinder {α : Type} (env : Env) (c : Ctx Prog) (n : Name) (bi : BinderInfo) (t : Expr)
    {k : Expr → RenderIn Prog α} (hk : ∀ x c', PKeeps env ((k x).run c')) :
    PKeeps env ((withBinder n bi t k).run c) :=
  pkeeps_withLocal env n bi t fun x => hk x _

theorem pkeeps_withTelescope {α : Type} (env : Env) (ty : Expr) (max : Option Nat) {k : Array Expr → Expr → RenderIn Prog α}
    (hk : ∀ xs e c, PKeeps env ((k xs e).run c)) :
    ∀ (fuel : Nat) (xs : Array Expr) (c : Ctx Prog), PKeeps env ((withTelescope ty max k xs fuel).run c) := by
  intro fuel
  induction fuel generalizing ty with
  | zero => intro xs c; exact hk xs ty c
  | succ fuel ih =>
    intro xs c
    unfold withTelescope
    rw [run_ite]
    refine pkeeps_ite env _ (hk xs ty c) ?_
    split
    · exact pkeeps_withBinder env c _ _ _ fun x c' => ih _ _ c'
    · exact ih _ _ c
    · exact hk xs ty c

/-- Bring a renderer computation to the syntax's level. -/
macro "psimp_run" : tactic => `(tactic| simp only [bind_assoc, pure_bind, ReaderT.run_bind, ReaderT.run_pure, ReaderT.run_map,
  run_read, run_liftM, run_ite, run_withReader, run_print, run_instantiate, run_typeKey, run_openHoles, run_mvarType?,
  run_record, run_event, run_localName?, run_flag, run_now, run_heartbeats, run_eprintln, run_trace, run_checking,
  run_logging, run_mark, run_timing, run_note, run_log, run_fail, run_attempt, run_budgeted, run_hostAttempt,
  run_forIn_array, run_arrayMapM, run_categoriesStyle, run_ctxEnv, run_noteRead])

/-- The steps of keeping, tried in turn. -/
macro "pkeeps_step" : tactic => `(tactic| first
  | with_reducible exact pkeeps_pure _ _
  | with_reducible exact pkeeps_hostFail _ _
  | with_reducible exact pkeeps_now _
  | with_reducible exact pkeeps_heartbeats _
  | with_reducible exact pkeeps_flag _ _
  | with_reducible exact pkeeps_eprintln _ _
  | with_reducible exact pkeeps_trace _ _
  | with_reducible exact pkeeps_checking _
  | with_reducible exact pkeeps_logging _
  | with_reducible exact pkeeps_mark _ _
  | with_reducible exact pkeeps_timing _ _ _ _ _
  | with_reducible exact pkeeps_note _ _ _ _ _
  | with_reducible exact pkeeps_log _ _ _
  | with_reducible exact pkeeps_instantiate _ _
  | with_reducible exact pkeeps_typeKey _ _
  | with_reducible exact pkeeps_print _ _ _ _ _
  | with_reducible exact pkeeps_openHoles _ _
  | with_reducible exact pkeeps_mvarType? _ _
  | with_reducible exact pkeeps_record _ _ _ _ _ _ _ _ _
  | with_reducible exact pkeeps_event _ _
  | with_reducible exact pkeeps_localName? _ _
  | with_reducible exact pkeeps_problemsGet _
  | with_reducible exact pkeeps_problemsPush _ _
  | with_reducible refine pkeeps_bind _ ?_ (fun _ => ?_)
  | with_reducible refine pkeeps_map _ _ ?_
  | with_reducible refine pkeeps_ite _ _ ?_ ?_
  | with_reducible refine pkeeps_attempt _ ?_
  | with_reducible refine pkeeps_guard _ ?_
  | with_reducible refine pkeeps_forIn_array _ _ (fun _ _ => ?_) _ _
  | with_reducible refine pkeeps_arrayMapM _ _ (fun _ => ?_) _
  | with_reducible refine pkeeps_withLocal _ _ _ _ (fun _ => ?_)
  | refine pkeeps_withTelescope _ _ _ (fun _ _ _ => ?_) _ _ _
  | split
  | psimp_run)

/-- Keeping: every program keeps the problems (`keeps_run`). -/
macro "pkeeps" : tactic => `(tactic| exact pkeeps_all _ _)

/-- A step of growing. -/
macro "pgrows_step" : tactic => `(tactic| first
  | with_reducible exact pgrows_problemsPush _ _
  | with_reducible refine pgrows_bind_left _ (pgrows_problemsPush _ _) fun _ => pkeeps_all _ _
  | with_reducible refine pgrows_bind_right _ (pkeeps_all _ _) fun _ => ?_
  | with_reducible refine pgrows_ite _ _ ?_ ?_
  | split
  | psimp_run)

/-- Growing, by the steps, on every goal. -/
macro "pgrows" : tactic => `(tactic| repeat' pgrows_step)

/-- What follows the verdict keeps the problems: as every program does. -/
theorem keeps_reportRest (env : Env) (c : Ctx Prog) (e : Expr) (rd : Read) (f : Found) (dec : Decision)
    (before : Nat) : PKeeps env ((reportRest e Prog.problemsCell rd f dec before).run c) :=
  pkeeps_all env _

/-- The debug output keeps the problems: as every program does. -/
theorem keeps_reportDebug (env : Env) (c : Ctx Prog) (e : Expr) (rd : Read) (f : Found) (dec : Decision) :
    PKeeps env ((reportDebug e rd f dec).run c) :=
  pkeeps_all env _

/-- The decision's problem, pushed, grows the problems. -/
theorem grows_pushDecision (env : Env) (c : Ctx Prog) (e : Expr) (rd : Read) (f : Found) (dec : Decision)
    {p : Problem} (hp : dec.problem = some p) : PGrows env ((pushDecision e Prog.problemsCell rd f dec).run c) := by
  unfold pushDecision
  split
  · rename_i heq
    rw [hp] at heq
    cases heq
  · rename_i problem heq
    rw [hp] at heq
    cases heq
    split <;> pgrows

set_option maxHeartbeats 1000000 in
/-- **The report grows the problems when the decision names one.** When
`decide` finds a problem with what was read, the report logs one more
problem than there were, whatever else it does. -/
theorem report_grows (env : Env) (c : Ctx Prog) (e : Expr) (rd : Read) (f : Found) {p : Problem}
    (hp : (Render.decide rd).problem = some p) :
    PGrows env ((report e Prog.problemsCell rd f).run c) := by
  have hd := decide_problem_done rd hp
  unfold report
  psimp_run
  simp only [hd, Verdict.beq_done, ↓reduceIte]
  with_reducible refine pgrows_bind_right _ ?_ fun _ => ?_
  · pkeeps
  with_reducible refine pgrows_bind_right _ ?_ fun _ => ?_
  · pkeeps
  with_reducible refine pgrows_ite _ _ ?_ ?_
  · with_reducible refine pgrows_bind_left _ (pgrows_problemsPush _ _) fun _ => ?_
    unfold logFormula
    pkeeps
  with_reducible refine pgrows_bind_right _ (keeps_reportDebug env c e rd f _) fun _ => ?_
  with_reducible refine pgrows_bind_left _ (grows_pushDecision env c e rd f _ hp) fun _ => ?_
  with_reducible refine pkeeps_bind _ (keeps_reportRest env c e rd f _ _) fun _ => ?_
  pkeeps

end Imprimatur.Model
