/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Model.Verdict

/-!
# What keeps the problems

The problems a view reports are the extractor's verdict on it; the model
reads the verdict off `decide` (`Model.Verdict`). To go from "the view's
problems are empty" to "the decision found no problem" one needs that
nothing but the decision's push changes the problems logged: `Keeps x`
says `x`, however it answers or fails, from any state, leaves the problems
logged before as a prefix of those after. Every operation of the pure host
keeps them (the ones that intern terms run on the world alone, `onWorld`,
by their definition), and the combinators preserve it; a push adds one
(`Grows`). `report` then grows the problems exactly when `decide` names a
problem (`report_grows`), for a text with tokens.
-/

namespace Imprimatur.Model

open Lean Render Views Replay

/-! ## Keeping -/

/-- The problems logged by `s` are a prefix of those logged by `s'`. -/
def Problems.le (s s' : State) : Prop := s.logs.problems.toList <+: s'.logs.problems.toList

theorem Problems.le_refl (s : State) : Problems.le s s := List.prefix_refl _

theorem Problems.le_trans {s₁ s₂ s₃ : State} (h₁ : Problems.le s₁ s₂) (h₂ : Problems.le s₂ s₃) :
    Problems.le s₁ s₃ := List.IsPrefix.trans h₁ h₂

/-- `x` keeps the problems: however it ends, from any state, the problems
logged before are a prefix of those after. -/
def Keeps {α : Type} (env : Env) (x : ReplayM α) : Prop :=
  ∀ s r s', Replay.run env s x = (r, s') → Problems.le s s'

theorem keeps_pure {α : Type} (env : Env) (a : α) : Keeps env (pure a : ReplayM α) := by
  intro s r s' h
  rw [run_pure] at h
  cases h
  exact Problems.le_refl s

theorem keeps_throw {α : Type} (env : Env) (e : String) : Keeps env (throw e : ReplayM α) := by
  intro s r s' h
  cases h
  exact Problems.le_refl s

theorem keeps_bind {α β : Type} (env : Env) {x : ReplayM α} {k : α → ReplayM β}
    (hx : Keeps env x) (hk : ∀ a, Keeps env (k a)) : Keeps env (x >>= k) := by
  intro s r s' h
  rw [run_bind] at h
  rcases hr : Replay.run env s x with ⟨r₁, s₁⟩
  rw [hr] at h
  cases r₁ with
  | ok a => exact Problems.le_trans (hx s _ s₁ hr) (hk a s₁ r s' h)
  | error e =>
    cases h
    exact hx s _ s' hr

theorem keeps_map {α β : Type} (env : Env) {x : ReplayM α} (f : α → β) (hx : Keeps env x) :
    Keeps env (f <$> x) := by
  intro s r s' h
  rw [run_map] at h
  rcases hr : Replay.run env s x with ⟨r₁, s₁⟩
  rw [hr] at h
  cases r₁ <;> cases h <;> exact hx s _ _ hr

theorem keeps_ite {α : Type} (env : Env) (p : Prop) {_ : Decidable p} {x y : ReplayM α}
    (hx : Keeps env x) (hy : Keeps env y) : Keeps env (if p then x else y) := by
  split <;> assumption

theorem keeps_run_ite {α : Type} (env : Env) (c : Ctx ReplayM) (p : Prop) {_ : Decidable p}
    {x y : RenderIn ReplayM α} (hx : Keeps env (x.run c)) (hy : Keeps env (y.run c)) :
    Keeps env ((if p then x else y).run c) := by
  split <;> assumption

theorem keeps_tryCatch {α : Type} (env : Env) {x : ReplayM α} {h : String → ReplayM α}
    (hx : Keeps env x) (hh : ∀ e, Keeps env (h e)) : Keeps env (tryCatch x h) := by
  intro s r s' hr
  rw [run_tryCatch] at hr
  rcases hx' : Replay.run env s x with ⟨r₁, s₁⟩
  rw [hx'] at hr
  cases r₁ with
  | ok a =>
    cases hr
    exact hx s _ _ hx'
  | error e => exact Problems.le_trans (hx s _ s₁ hx') (hh e s₁ r s' hr)

/-- Reading the state. -/
theorem keeps_get (env : Env) : Keeps env (get : ReplayM State) := by
  intro s r s' h
  cases h
  exact Problems.le_refl s

/-- Reading the record. -/
theorem keeps_read (env : Env) : Keeps env (read : ReplayM Env) := by
  intro s r s' h
  cases h
  exact Problems.le_refl s

/-- A change of state that leaves the problems. -/
theorem keeps_modify (env : Env) (f : State → State) (hf : ∀ s, (f s).logs.problems = s.logs.problems) :
    Keeps env (modify f : ReplayM Unit) := by
  intro s r s' h
  cases h
  show s.logs.problems.toList <+: (f s).logs.problems.toList
  rw [hf]
  exact List.prefix_refl _

/-- A computation on the world alone. -/
theorem keeps_onWorld {α : Type} (env : Env) (x : WorldM α) : Keeps env (onWorld x) := by
  intro s r s' h
  simp only [Replay.run, ReaderT.run, ExceptT.run] at h
  cases h
  exact Problems.le_refl s

/-- An isolated computation appends what it logged. -/
theorem keeps_isolated {α : Type} (env : Env) (x : ReplayM α) : Keeps env (Replay.isolated x) := by
  intro s r s' h
  rw [run_isolated] at h
  cases h
  show s.logs.problems.toList <+: (s.logs.append _).problems.toList
  simp only [Logs.append, Array.toList_append]
  exact List.prefix_append _ _

theorem keeps_mapM' {α β : Type} (env : Env) (f : α → ReplayM β) (hf : ∀ a, Keeps env (f a)) :
    ∀ (l : List α), Keeps env (l.mapM' f)
  | [] => keeps_pure env []
  | a :: l => by
    simp only [List.mapM']
    exact keeps_bind env (hf a) fun _ => keeps_bind env (keeps_mapM' env f hf l) fun _ => keeps_pure env _

theorem keeps_mapM {α β : Type} (env : Env) (f : α → ReplayM β) (hf : ∀ a, Keeps env (f a)) (l : List α) :
    Keeps env (l.mapM f) := by
  rw [← List.mapM'_eq_mapM]
  exact keeps_mapM' env f hf l

theorem keeps_forIn {α β : Type} (env : Env) (f : α → β → ReplayM (ForInStep β))
    (hf : ∀ a b, Keeps env (f a b)) : ∀ (l : List α) (init : β), Keeps env (forIn l init f)
  | [], init => by
    simp only [List.forIn_nil]
    exact keeps_pure env init
  | a :: l, init => by
    simp only [List.forIn_cons]
    refine keeps_bind env (hf a init) fun step => ?_
    cases step with
    | done b => exact keeps_pure env b
    | yield b => exact keeps_forIn env f hf l b

theorem keeps_forIn_array {α β : Type} (env : Env) (f : α → β → ReplayM (ForInStep β))
    (hf : ∀ a b, Keeps env (f a b)) (xs : Array α) (init : β) : Keeps env (forIn xs init f) := by
  rw [← Array.forIn_toList]
  exact keeps_forIn env f hf xs.toList init

/-- Opening a local. -/
theorem keeps_withLocal {α : Type} (env : Env) (n : Name) (bi : BinderInfo) (t : Expr)
    {k : Expr → ReplayM α} (hk : ∀ x, Keeps env (k x)) : Keeps env (Replay.withLocal n bi t k) := by
  unfold Replay.withLocal
  refine keeps_bind env ?_ fun f => ?_
  · unfold freshName
    exact keeps_bind env (keeps_get env) fun _ => keeps_bind env (keeps_modify env _ fun _ => rfl) fun _ =>
      keeps_pure env _
  refine keeps_bind env (keeps_get env) fun s => ?_
  refine keeps_bind env (keeps_modify env _ fun _ => rfl) fun _ => ?_
  refine keeps_bind env (keeps_tryCatch env (keeps_map env _ (hk _)) fun e => keeps_pure env _) fun r => ?_
  refine keeps_bind env (keeps_modify env _ fun _ => rfl) fun _ => ?_
  cases r with
  | ok a => exact keeps_pure env a
  | error e => exact keeps_throw env e

/-- Renaming locals. -/
theorem keeps_withRenamed {α : Type} (env : Env) (rs : Array (FVarId × Name)) {k : ReplayM α} (hk : Keeps env k) :
    Keeps env (Replay.withRenamed rs k) := by
  unfold Replay.withRenamed
  refine keeps_bind env (keeps_get env) fun s => ?_
  refine keeps_bind env (keeps_modify env _ fun _ => rfl) fun _ => ?_
  refine keeps_bind env (keeps_tryCatch env (keeps_map env _ hk) fun e => keeps_pure env _) fun r => ?_
  refine keeps_bind env (keeps_modify env _ fun _ => rfl) fun _ => ?_
  cases r with
  | ok a => exact keeps_pure env a
  | error e => exact keeps_throw env e

/-! ## The record decoded -/

theorem keeps_fail {α : Type} (env : Env) (msg : String) : Keeps env (Replay.fail msg : ReplayM α) :=
  keeps_throw env msg

theorem keeps_freshName (env : Env) (pre : String) : Keeps env (freshName pre) := by
  unfold freshName
  exact keeps_bind env (keeps_get env) fun _ => keeps_bind env (keeps_modify env _ fun _ => rfl) fun _ =>
    keeps_pure env _

theorem keeps_node (env : Env) (i : Nat) : Keeps env (node i) := by
  unfold node
  refine keeps_bind env (keeps_read env) fun e => ?_
  split
  · exact keeps_pure env _
  · exact keeps_fail env _

theorem keeps_level (env : Env) (sc : Scope) : ∀ (fuel i : Nat), Keeps env (level sc i fuel)
  | 0, i => keeps_fail env _
  | fuel + 1, i => by
    unfold level
    refine keeps_bind env (keeps_node env i) fun n => ?_
    split
    · exact keeps_pure env _
    · exact keeps_map env _ (keeps_level env sc fuel _)
    · exact keeps_bind env (keeps_level env sc fuel _) fun _ =>
        keeps_bind env (keeps_level env sc fuel _) fun _ => keeps_pure env _
    · exact keeps_bind env (keeps_level env sc fuel _) fun _ =>
        keeps_bind env (keeps_level env sc fuel _) fun _ => keeps_pure env _
    · exact keeps_pure env _
    · split
      · exact keeps_pure env _
      · exact keeps_fail env _
    · exact keeps_fail env _

theorem keeps_term (env : Env) (sc : Scope) : ∀ (fuel i : Nat), Keeps env (term sc i fuel)
  | 0, i => keeps_fail env _
  | fuel + 1, i => by
    unfold term
    refine keeps_bind env (keeps_node env i) fun n => ?_
    split
    · exact keeps_pure env _
    · split
      · exact keeps_pure env _
      · exact keeps_fail env _
    · split
      · exact keeps_pure env _
      · exact keeps_pure env _
    · exact keeps_map env _ (keeps_level env sc _ _)
    · exact keeps_bind env (keeps_mapM env _ (fun _ => keeps_level env sc _ _) _) fun _ => keeps_pure env _
    · exact keeps_bind env (keeps_term env sc fuel _) fun _ =>
        keeps_bind env (keeps_term env sc fuel _) fun _ => keeps_pure env _
    · exact keeps_bind env (keeps_term env sc fuel _) fun _ =>
        keeps_bind env (keeps_term env sc fuel _) fun _ => keeps_pure env _
    · exact keeps_bind env (keeps_term env sc fuel _) fun _ =>
        keeps_bind env (keeps_term env sc fuel _) fun _ => keeps_pure env _
    · exact keeps_bind env (keeps_term env sc fuel _) fun _ =>
        keeps_bind env (keeps_term env sc fuel _) fun _ =>
          keeps_bind env (keeps_term env sc fuel _) fun _ => keeps_pure env _
    · exact keeps_pure env _
    · exact keeps_pure env _
    · exact keeps_bind env (keeps_term env sc fuel _) fun _ => keeps_pure env _
    · exact keeps_fail env _


theorem keeps_answerScope (env : Env) (g : Judgement) (l : Record.Local) : Keeps env (answerScope g l) := by
  unfold answerScope
  refine keeps_bind env (keeps_get env) fun s => ?_
  refine keeps_bind env (keeps_forIn env _ (fun _ _ => keeps_pure env _) _ _) fun sc => ?_
  refine keeps_bind env (keeps_forIn env _ (fun _ _ => keeps_pure env _) _ _) fun sc => ?_
  refine keeps_bind env (keeps_forIn_array env _ (fun n sc => ?_) _ _) fun sc => ?_
  · refine keeps_ite env _ (keeps_pure env _) ?_
    exact keeps_bind env (keeps_freshName env _) fun _ => keeps_pure env _
  refine keeps_bind env (keeps_forIn_array env _ (fun nt sc => ?_) _ _) fun sc => keeps_pure env _
  rcases nt with ⟨n, t⟩
  refine keeps_ite env _ (keeps_pure env _) ?_
  refine keeps_bind env (keeps_term env sc _ _) fun ty => ?_
  refine keeps_bind env (keeps_freshName env _) fun v => ?_
  exact keeps_bind env (keeps_modify env _ fun _ => rfl) fun _ => keeps_pure env _

theorem keeps_question (env : Env) (kind : String) (args : Array Expr) (texts : Array String) :
    Keeps env (question kind args texts) := by
  unfold question
  exact keeps_tryCatch env (keeps_onWorld env _) fun e => keeps_fail env _

theorem keeps_ask {α : Type} (env : Env) (kind : String) (args : Array Expr) (texts : Array String)
    {dec : Scope → Json → ReplayM α} (hdec : ∀ sc j, Keeps env (dec sc j)) : Keeps env (ask kind args texts dec) := by
  unfold ask
  refine keeps_bind env (keeps_question env kind args texts) fun ⟨key, l⟩ => ?_
  refine keeps_bind env (keeps_read env) fun e => ?_
  split
  · exact keeps_bind env (keeps_answerScope env _ _) fun sc => hdec sc _
  · exact keeps_bind env (keeps_modify env _ fun _ => rfl) fun _ => keeps_fail env _

theorem keeps_decTerm (env : Env) (sc : Scope) (j : Json) : Keeps env (decTerm sc j) := by
  unfold decTerm
  split
  · exact keeps_term env sc _ _
  · exact keeps_fail env _

theorem keeps_decBool (env : Env) (sc : Scope) (j : Json) : Keeps env (decBool sc j) := by
  unfold decBool
  split
  · exact keeps_pure env _
  · exact keeps_fail env _

theorem keeps_decStr (env : Env) (sc : Scope) (j : Json) : Keeps env (decStr sc j) := by
  unfold decStr
  split
  · exact keeps_pure env _
  · exact keeps_fail env _

theorem keeps_decOpt {α : Type} (env : Env) {dec : Scope → Json → ReplayM α} (hdec : ∀ sc j, Keeps env (dec sc j))
    (sc : Scope) (j : Json) : Keeps env (decOpt dec sc j) := by
  unfold decOpt
  split
  · exact keeps_pure env _
  · exact keeps_map env _ (hdec sc _)

theorem keeps_decArr {α : Type} (env : Env) {dec : Scope → Json → ReplayM α} (hdec : ∀ sc j, Keeps env (dec sc j))
    (sc : Scope) (j : Json) : Keeps env (decArr dec sc j) := by
  unfold decArr
  split
  · rename_i xs _
    rw [Array.mapM_eq_mapM_toList]
    exact keeps_map env _ (keeps_mapM env _ (fun j => hdec sc j) xs.toList)
  · exact keeps_fail env _

theorem keeps_decField (env : Env) (j : Json) (k : String) : Keeps env (decField j k) := by
  unfold decField
  split
  · exact keeps_pure env _
  · exact keeps_fail env _

theorem keeps_decMVar (env : Env) (sc : Scope) (j : Json) : Keeps env (decMVar sc j) := by
  unfold decMVar
  refine keeps_bind env (keeps_decTerm env sc j) fun e => ?_
  split
  · exact keeps_pure env _
  · exact keeps_fail env _

/-! ## The host's methods -/

theorem keeps_instantiate (env : Env) (e : Expr) : Keeps env (Host.instantiate e : ReplayM Expr) :=
  keeps_ask env _ _ _ (keeps_decTerm env)

theorem keeps_typeKey (env : Env) (t : Expr) : Keeps env (Host.typeKey t : ReplayM String) :=
  keeps_ask env _ _ _ (keeps_decStr env)

theorem keeps_print (env : Env) (strip : Array Name) (e : Expr) (explicit : Bool) (width : Nat) :
    Keeps env (Host.print strip e explicit width : ReplayM String) :=
  keeps_ask env _ _ _ (keeps_decStr env)

theorem keeps_openHoles (env : Env) (e : Expr) : Keeps env (Host.openHoles e : ReplayM (Array MVarId)) :=
  keeps_ask env _ _ _ (keeps_decArr env (keeps_decMVar env))

theorem keeps_mvarType? (env : Env) (h : MVarId) : Keeps env (Host.mvarType? h : ReplayM (Option Expr)) :=
  keeps_ask env _ _ _ (keeps_decOpt env (keeps_decTerm env))

theorem keeps_record (env : Env) (tex : String) (explicit : Nat) (verdict : String) (e e' : Expr)
    (den : Option Expr) (agreed : Bool) (skeleton : Option Expr) :
    Keeps env (Host.record tex explicit verdict e e' den agreed skeleton : ReplayM (Except String Unit)) := by
  show Keeps env (onWorld (Record.formula tex explicit verdict e e' den agreed skeleton) >>= fun f =>
    (modify fun s => { s with logs.formulas := s.logs.formulas.push f } : ReplayM Unit) >>= fun _ =>
      pure (Except.ok ()))
  exact keeps_bind env (keeps_onWorld env _) fun f =>
    keeps_bind env (keeps_modify env _ fun _ => rfl) fun _ => keeps_pure env _

theorem keeps_event (env : Env) (ev : IndexEvent) : Keeps env (Host.event ev : ReplayM Unit) :=
  keeps_modify env _ fun _ => rfl

theorem keeps_localName? (env : Env) (f : FVarId) : Keeps env (Host.localName? f : ReplayM (Option Name)) :=
  keeps_bind env (keeps_get env) fun _ => keeps_pure env _

theorem keeps_attempt {α : Type} (env : Env) {x : ReplayM α} (hx : Keeps env x) :
    Keeps env (Host.attempt x : ReplayM (Option α)) :=
  keeps_tryCatch env (keeps_map env _ hx) fun _ => keeps_pure env _

theorem keeps_guard {α : Type} (env : Env) {x : ReplayM α} (hx : Keeps env x) :
    Keeps env (Host.guard x : ReplayM (Except String α)) :=
  keeps_tryCatch env (keeps_map env _ hx) fun _ =>
    keeps_bind env (keeps_modify env _ fun _ => rfl) fun _ => keeps_pure env _

theorem keeps_hostWithLocal {α : Type} (env : Env) (n : Name) (bi : BinderInfo) (t : Expr)
    {k : Expr → ReplayM α} (hk : ∀ x, Keeps env (k x)) : Keeps env (Host.withLocal n bi t k : ReplayM α) :=
  keeps_withLocal env n bi t hk

/-- The host's operations that answer at once. -/
theorem keeps_now (env : Env) : Keeps env (Host.now : ReplayM Nat) := keeps_pure env _
theorem keeps_heartbeats (env : Env) : Keeps env (Host.heartbeats : ReplayM Nat) := keeps_pure env _
theorem keeps_flag (env : Env) (f : String) : Keeps env (Host.flag f : ReplayM Bool) := keeps_pure env _
theorem keeps_eprintln (env : Env) (msg : String) : Keeps env (Host.eprintln msg : ReplayM Unit) := keeps_pure env _
theorem keeps_checking (env : Env) : Keeps env (Host.checking : ReplayM Bool) := keeps_pure env _
theorem keeps_logging (env : Env) : Keeps env (Host.logging : ReplayM Bool) := keeps_pure env _
theorem keeps_timing (env : Env) (what : String) (ms : Nat) (fields : List (String × Json)) :
    Keeps env (Host.timing what ms fields : ReplayM Unit) := keeps_pure env _
theorem keeps_note (env : Env) (kind : String) (decided against : Bool) (what : String) :
    Keeps env (Host.note kind decided against what : ReplayM Unit) := keeps_pure env _


/-! ## The renderer's helpers -/

/-- A host computation lifted into the renderer, run in a context. -/
theorem run_liftM {α : Type} (x : ReplayM α) (c : Ctx ReplayM) : (liftM x : RenderIn ReplayM α).run c = x := rfl

/-- A conditional of the renderer, run in a context. -/
theorem run_ite {α : Type} (p : Prop) {_ : Decidable p} (x y : RenderIn ReplayM α) (c : Ctx ReplayM) :
    (if p then x else y).run c = if p then x.run c else y.run c := by
  split <;> rfl

/-- The verdict `done` is itself. -/
theorem Verdict.beq_done : (Render.Verdict.done == Render.Verdict.done) = true := rfl

/-- A `for` over a list in the renderer, run in a context. -/
theorem run_forIn_list {α β : Type} (c : Ctx ReplayM) (f : α → β → RenderIn ReplayM (ForInStep β)) :
    ∀ (l : List α) (init : β), (forIn l init f).run c = forIn l init fun a b => (f a b).run c
  | [], init => rfl
  | a :: l, init => by
    simp only [List.forIn_cons, ReaderT.run_bind]
    congr
    funext step
    cases step with
    | done b => rfl
    | yield b => exact run_forIn_list c f l b

/-- A `for` over an array in the renderer, run in a context. -/
theorem run_forIn_array {α β : Type} (c : Ctx ReplayM) (f : α → β → RenderIn ReplayM (ForInStep β)) (xs : Array α)
    (init : β) : (forIn xs init f).run c = forIn xs init fun a b => (f a b).run c := by
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  exact run_forIn_list c f xs.toList init

/-- A `mapM` over a list in the renderer, run in a context. -/
theorem run_mapM'_list {α β : Type} (c : Ctx ReplayM) (f : α → RenderIn ReplayM β) :
    ∀ (l : List α), (l.mapM' f).run c = l.mapM' fun a => (f a).run c
  | [] => rfl
  | a :: l => by
    simp only [List.mapM', ReaderT.run_bind, ReaderT.run_pure, run_mapM'_list c f l]

theorem run_mapM_list {α β : Type} (c : Ctx ReplayM) (f : α → RenderIn ReplayM β) (l : List α) :
    (l.mapM f).run c = l.mapM fun a => (f a).run c := by
  rw [← List.mapM'_eq_mapM, ← List.mapM'_eq_mapM]
  exact run_mapM'_list c f l

theorem keeps_run_arrayMapM {α β : Type} (env : Env) (c : Ctx ReplayM) (f : α → RenderIn ReplayM β)
    (hf : ∀ a, Keeps env ((f a).run c)) (xs : Array α) : Keeps env ((xs.mapM f).run c) := by
  rw [Array.mapM_eq_mapM_toList, ReaderT.run_map, run_mapM_list]
  exact keeps_map env _ (keeps_mapM env _ hf xs.toList)

theorem keeps_run_forIn_array {α β : Type} (env : Env) (c : Ctx ReplayM) (f : α → β → RenderIn ReplayM (ForInStep β))
    (hf : ∀ a b, Keeps env ((f a b).run c)) (xs : Array α) (init : β) : Keeps env ((forIn xs init f).run c) := by
  rw [run_forIn_array]
  exact keeps_forIn_array env _ hf xs init

theorem keeps_withBinder {α : Type} (env : Env) (c : Ctx ReplayM) (n : Name) (bi : BinderInfo) (t : Expr)
    {k : Expr → RenderIn ReplayM α} (hk : ∀ x c', Keeps env ((k x).run c')) :
    Keeps env ((withBinder n bi t k).run c) := by
  show Keeps env (Replay.withLocal n bi t fun x => (k x).run { c with scope := c.scope.push (x.fvarId!, n, t) })
  exact keeps_withLocal env n bi t fun x => hk x _

theorem keeps_withTelescope {α : Type} (env : Env) (ty : Expr) (max : Option Nat) {k : Array Expr → Expr → RenderIn ReplayM α}
    (hk : ∀ xs e c, Keeps env ((k xs e).run c)) :
    ∀ (fuel : Nat) (xs : Array Expr) (c : Ctx ReplayM), Keeps env ((withTelescope ty max k xs fuel).run c) := by
  intro fuel
  induction fuel generalizing ty with
  | zero => intro xs c; exact hk xs ty c
  | succ fuel ih =>
    intro xs c
    unfold withTelescope
    refine keeps_run_ite env c _ (hk xs ty c) ?_
    split
    · exact keeps_withBinder env c _ _ _ fun x c' => ih _ _ c'
    · exact ih _ _ c
    · exact hk xs ty c

/-- The problems grow: an answer logs one more. -/
def Grows {α : Type} (env : Env) (x : ReplayM α) : Prop :=
  ∀ s b s', Replay.run env s x = (.ok b, s') → s.logs.problems.size < s'.logs.problems.size

theorem Keeps.size_le {α : Type} {env : Env} {x : ReplayM α} (hx : Keeps env x) {s : State} {r : Except String α}
    {s' : State} (h : Replay.run env s x = (r, s')) : s.logs.problems.size ≤ s'.logs.problems.size := by
  have := (hx s r s' h).length_le
  simpa using this

theorem grows_push (env : Env) (p : String) :
    Grows env (modify fun s => { s with logs.problems := s.logs.problems.push p } : ReplayM Unit) := by
  intro s b s' h
  cases h
  simp

/-- A push keeps the problems. -/
theorem keeps_push (env : Env) (p : String) :
    Keeps env (modify fun s => { s with logs.problems := s.logs.problems.push p } : ReplayM Unit) := by
  intro s r s' h
  cases h
  show s.logs.problems.toList <+: (s.logs.problems.push p).toList
  rw [Array.toList_push]
  exact List.prefix_append _ _

/-- Reading the problems cell. -/
theorem keeps_problemsGet (env : Env) : Keeps env problemsCell.get :=
  keeps_bind env (keeps_get env) fun _ => keeps_pure env _

/-- A push through the problems cell. -/
theorem keeps_problemsPush (env : Env) (msg : String) : Keeps env (problemsCell.modify fun x => x.push msg) :=
  keeps_push env msg

theorem grows_problemsPush (env : Env) (msg : String) : Grows env (problemsCell.modify fun x => x.push msg) :=
  grows_push env msg

theorem grows_ite {α : Type} (env : Env) (p : Prop) {_ : Decidable p} {x y : ReplayM α}
    (hx : Grows env x) (hy : Grows env y) : Grows env (if p then x else y) := by
  split <;> assumption

theorem grows_run_ite {α : Type} (env : Env) (c : Ctx ReplayM) (p : Prop) {_ : Decidable p}
    {x y : RenderIn ReplayM α} (hx : Grows env (x.run c)) (hy : Grows env (y.run c)) :
    Grows env ((if p then x else y).run c) := by
  split <;> assumption

theorem grows_bind_left {α β : Type} (env : Env) {x : ReplayM α} {k : α → ReplayM β} (hx : Grows env x)
    (hk : ∀ a, Keeps env (k a)) : Grows env (x >>= k) := by
  intro s b s' h
  rw [run_bind] at h
  rcases hr : Replay.run env s x with ⟨r₁, s₁⟩
  rw [hr] at h
  cases r₁ with
  | ok a => exact Nat.lt_of_lt_of_le (hx s a s₁ hr) ((hk a).size_le h)
  | error e => cases h

theorem grows_bind_right {α β : Type} (env : Env) {x : ReplayM α} {k : α → ReplayM β} (hx : Keeps env x)
    (hk : ∀ a, Grows env (k a)) : Grows env (x >>= k) := by
  intro s b s' h
  rw [run_bind] at h
  rcases hr : Replay.run env s x with ⟨r₁, s₁⟩
  rw [hr] at h
  cases r₁ with
  | ok a => exact Nat.lt_of_le_of_lt (hx.size_le hr) (hk a s₁ b s' h)
  | error e => cases h

/-- A decision that names a problem is `done`. -/
theorem decide_problem_done (r : Read) {p : Problem} (hp : (Render.decide r).problem = some p) :
    (Render.decide r).verdict = .done := by
  obtain ⟨dec, hdec⟩ : ∃ dec, Render.decide r = dec := ⟨_, rfl⟩
  rw [hdec] at hp ⊢
  rw [Render.decide] at hdec
  by_cases hts : (Validate.tokenize r.tex).isEmpty = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hts)] at hdec
    subst hdec
    rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false hts)] at hdec
  split at hdec
  · subst hdec; rfl
  split at hdec
  · subst hdec; rfl
  split at hdec
  · subst hdec; rfl
  split at hdec
  · subst hdec; rfl
  split at hdec
  · subst hdec; rfl
  split at hdec
  · subst hdec; rfl
  split at hdec
  · subst hdec; rfl
  split at hdec
  · subst hdec; rfl
  split at hdec
  · split at hdec <;> subst hdec
    · cases hp
    · rfl
  · split at hdec
    · subst hdec; rfl
    · split at hdec
      · subst hdec; cases hp
      · split at hdec
        · subst hdec; cases hp
        · split at hdec
          · subst hdec; rfl
          · split at hdec <;> subst hdec
            · cases hp
            · rfl

/-! ## The host's operations, run in a context

The renderer's host lifts each operation of the host (`Render.instHostRenderIn`);
run in a context, each is the host's own, by definition. These laws, with
`ReaderT.run_bind` and the others, bring a renderer computation to the
host's level, where the lemmas above apply syntactically. -/

theorem run_print (strip : Array Name) (e : Expr) (explicit : Bool) (width : Nat) (c : Ctx ReplayM) :
    (Host.print strip e explicit width : RenderIn ReplayM String).run c = (Host.print strip e explicit width : ReplayM String) := rfl
theorem run_instantiate (e : Expr) (c : Ctx ReplayM) :
    (Host.instantiate e : RenderIn ReplayM Expr).run c = (Host.instantiate e : ReplayM Expr) := rfl
theorem run_typeKey (t : Expr) (c : Ctx ReplayM) :
    (Host.typeKey t : RenderIn ReplayM String).run c = (Host.typeKey t : ReplayM String) := rfl
theorem run_openHoles (e : Expr) (c : Ctx ReplayM) :
    (Host.openHoles e : RenderIn ReplayM (Array MVarId)).run c = (Host.openHoles e : ReplayM (Array MVarId)) := rfl
theorem run_mvarType? (h : MVarId) (c : Ctx ReplayM) :
    (Host.mvarType? h : RenderIn ReplayM (Option Expr)).run c = (Host.mvarType? h : ReplayM (Option Expr)) := rfl
theorem run_record (tex : String) (explicit : Nat) (verdict : String) (e e' : Expr) (den : Option Expr) (agreed : Bool)
    (skeleton : Option Expr) (c : Ctx ReplayM) :
    (Host.record tex explicit verdict e e' den agreed skeleton : RenderIn ReplayM (Except String Unit)).run c =
      (Host.record tex explicit verdict e e' den agreed skeleton : ReplayM (Except String Unit)) := rfl
theorem run_event (ev : IndexEvent) (c : Ctx ReplayM) :
    (Host.event ev : RenderIn ReplayM Unit).run c = (Host.event ev : ReplayM Unit) := rfl
theorem run_localName? (f : FVarId) (c : Ctx ReplayM) :
    (Host.localName? f : RenderIn ReplayM (Option Name)).run c = (Host.localName? f : ReplayM (Option Name)) := rfl
theorem run_flag (f : String) (c : Ctx ReplayM) : (Host.flag f : RenderIn ReplayM Bool).run c = (Host.flag f : ReplayM Bool) := rfl
theorem run_now (c : Ctx ReplayM) : (Host.now : RenderIn ReplayM Nat).run c = (Host.now : ReplayM Nat) := rfl
theorem run_heartbeats (c : Ctx ReplayM) : (Host.heartbeats : RenderIn ReplayM Nat).run c = (Host.heartbeats : ReplayM Nat) := rfl
theorem run_eprintln (msg : String) (c : Ctx ReplayM) :
    (Host.eprintln msg : RenderIn ReplayM Unit).run c = (Host.eprintln msg : ReplayM Unit) := rfl
theorem run_trace (msg : RenderIn ReplayM String) (c : Ctx ReplayM) :
    (Host.trace msg : RenderIn ReplayM Unit).run c = (Host.trace (msg.run c) : ReplayM Unit) := rfl
theorem run_checking (c : Ctx ReplayM) : (Host.checking : RenderIn ReplayM Bool).run c = (Host.checking : ReplayM Bool) := rfl
theorem run_logging (c : Ctx ReplayM) : (Host.logging : RenderIn ReplayM Bool).run c = (Host.logging : ReplayM Bool) := rfl
theorem run_timing (what : String) (ms : Nat) (fields : List (String × Json)) (c : Ctx ReplayM) :
    (Host.timing what ms fields : RenderIn ReplayM Unit).run c = (Host.timing what ms fields : ReplayM Unit) := rfl
theorem run_note (kind : String) (decided against : Bool) (what : String) (c : Ctx ReplayM) :
    (Host.note kind decided against what : RenderIn ReplayM Unit).run c = (Host.note kind decided against what : ReplayM Unit) := rfl
theorem run_log (fields : List (String × Json)) (c : Ctx ReplayM) :
    (Host.log fields : RenderIn ReplayM Unit).run c = (Host.log fields : ReplayM Unit) := rfl
theorem run_fail {α : Type} (msg : String) (c : Ctx ReplayM) : (Host.fail msg : RenderIn ReplayM α).run c = (Host.fail msg : ReplayM α) := rfl
theorem run_attempt {α : Type} (x : RenderIn ReplayM α) (c : Ctx ReplayM) :
    (Render.attempt x).run c = (Host.attempt (x.run c) : ReplayM (Option α)) := rfl
theorem run_budgeted {α : Type} (x : RenderIn ReplayM α) (c : Ctx ReplayM) :
    (budgeted x).run c = (Host.guard (x.run c) : ReplayM (Except String α)) := rfl
theorem run_hostAttempt {α : Type} (x : RenderIn ReplayM α) (c : Ctx ReplayM) :
    (Host.attempt x : RenderIn ReplayM (Option α)).run c = (Host.attempt (x.run c) : ReplayM (Option α)) := rfl

theorem keeps_trace (env : Env) (msg : ReplayM String) : Keeps env (Host.trace msg : ReplayM Unit) := keeps_pure env _
theorem keeps_log (env : Env) (fields : List (String × Json)) : Keeps env (Host.log fields : ReplayM Unit) := keeps_pure env _
theorem keeps_hostFail {α : Type} (env : Env) (msg : String) : Keeps env (Host.fail msg : ReplayM α) := keeps_throw env msg

/-- Reading the categories' style. -/
theorem run_categoriesStyle (c : Ctx ReplayM) : (categoriesStyle : RenderIn ReplayM String).run c = pure c.categoriesStyle := rfl

/-- The environment's view, read. -/
theorem run_ctxEnv (c : Ctx ReplayM) :
    (ctxEnv : RenderIn ReplayM Gather.Env).run c =
      pure { c.env with fvarType? := fun f => (c.scope.find? (·.1 == f)).map (·.2.2) } := rfl

/-- A reading counted, in the renderer. -/
theorem run_noteRead (kind : String) (decided against : Bool) (what : String) (c : Ctx ReplayM) :
    (noteRead kind decided against what : RenderIn ReplayM Unit).run c =
      (Host.note kind decided against what : ReplayM Unit) := rfl

/-- Bring a renderer computation to the host's level. -/
macro "simp_run" : tactic => `(tactic| simp only [bind_assoc, ReaderT.run_bind, ReaderT.run_pure, ReaderT.run_map, run_read, run_liftM,
  run_ite, run_withReader, run_print, run_instantiate, run_typeKey, run_openHoles, run_mvarType?, run_record, run_event,
  run_localName?, run_flag, run_now, run_heartbeats, run_eprintln, run_trace, run_checking, run_logging, run_timing,
  run_note, run_log, run_fail, run_attempt, run_budgeted, run_hostAttempt, run_forIn_array, run_categoriesStyle, run_ctxEnv, run_noteRead])

/-- The steps of keeping, tried in turn. -/
macro "keeps_step" : tactic => `(tactic| first
  | with_reducible exact keeps_pure _ _
  | with_reducible exact keeps_throw _ _
  | with_reducible exact keeps_fail _ _
  | with_reducible exact keeps_hostFail _ _
  | with_reducible exact keeps_get _
  | with_reducible exact keeps_read _
  | with_reducible exact keeps_now _
  | with_reducible exact keeps_heartbeats _
  | with_reducible exact keeps_flag _ _
  | with_reducible exact keeps_eprintln _ _
  | with_reducible exact keeps_trace _ _
  | with_reducible exact keeps_checking _
  | with_reducible exact keeps_logging _
  | with_reducible exact keeps_timing _ _ _ _
  | with_reducible exact keeps_note _ _ _ _ _
  | with_reducible exact keeps_log _ _
  | with_reducible exact keeps_instantiate _ _
  | with_reducible exact keeps_typeKey _ _
  | with_reducible exact keeps_print _ _ _ _ _
  | with_reducible exact keeps_openHoles _ _
  | with_reducible exact keeps_mvarType? _ _
  | with_reducible exact keeps_record _ _ _ _ _ _ _ _ _
  | with_reducible exact keeps_event _ _
  | with_reducible exact keeps_localName? _ _
  | with_reducible exact keeps_problemsGet _
  | with_reducible exact keeps_problemsPush _ _
  | with_reducible refine keeps_bind _ ?_ (fun _ => ?_)
  | with_reducible refine keeps_map _ _ ?_
  | with_reducible refine keeps_ite _ _ ?_ ?_
  | with_reducible refine keeps_tryCatch _ ?_ (fun _ => ?_)
  | with_reducible refine keeps_attempt _ ?_
  | with_reducible refine keeps_guard _ ?_
  | with_reducible refine keeps_forIn_array _ _ (fun _ _ => ?_) _ _
  | with_reducible refine keeps_run_arrayMapM _ _ _ (fun _ => ?_) _
  | with_reducible refine keeps_hostWithLocal _ _ _ _ (fun _ => ?_)
  | refine keeps_withTelescope _ _ _ (fun _ _ _ => ?_) _ _ _
  | split
  | simp_run)

/-- Keeping, by the steps. -/
macro "keeps" : tactic => `(tactic| ((try simp_run); repeat' keeps_step))

/-- A step of growing: a push through the problems cell, followed by what
keeps; a step that keeps, followed by what grows; a conditional whose
branches grow. -/
macro "grows_step" : tactic => `(tactic| first
  | with_reducible exact grows_problemsPush _ _
  | with_reducible refine grows_bind_left _ (grows_problemsPush _ _) fun _ => ?_
  | (with_reducible refine grows_bind_right _ ?_ fun _ => ?_; keeps)
  | with_reducible refine grows_ite _ _ ?_ ?_
  | split
  | simp_run)

/-- Growing, by the steps, on every goal; what the pushes leave, keeps. -/
macro "grows" : tactic => `(tactic| (repeat' grows_step; all_goals keeps))

set_option maxHeartbeats 4000000 in
/-- What follows the verdict keeps the problems, pushing only the problems
beside the reading. -/
theorem keeps_reportRest (env : Env) (c : Ctx ReplayM) (e : Expr) (rd : Read) (f : Found) (dec : Decision)
    (before : Nat) : Keeps env ((reportRest e problemsCell rd f dec before).run c) := by
  unfold reportRest logFormula
  keeps

set_option maxHeartbeats 4000000 in
/-- The debug output keeps the problems. -/
theorem keeps_reportDebug (env : Env) (c : Ctx ReplayM) (e : Expr) (rd : Read) (f : Found) (dec : Decision) :
    Keeps env ((reportDebug e rd f dec).run c) := by
  unfold reportDebug
  keeps

/-- The decision's problem, pushed, grows the problems. -/
theorem grows_pushDecision (env : Env) (c : Ctx ReplayM) (e : Expr) (rd : Read) (f : Found) (dec : Decision)
    {p : Problem} (hp : dec.problem = some p) : Grows env ((pushDecision e problemsCell rd f dec).run c) := by
  unfold pushDecision
  split
  · rename_i heq
    rw [hp] at heq
    cases heq
  · rename_i problem heq
    rw [hp] at heq
    cases heq
    split <;> grows

set_option maxHeartbeats 1000000 in
/-- **The report grows the problems when the decision names one.** When
`decide` finds a problem with what was read, the report logs one more
problem than there were, whatever else it does. -/
theorem report_grows (env : Env) (c : Ctx ReplayM) (e : Expr) (renderMs : Nat) (rd : Read) (f : Found) {p : Problem}
    (hp : (Render.decide rd).problem = some p) :
    Grows env ((report e problemsCell renderMs rd f).run c) := by
  have hd := decide_problem_done rd hp
  unfold report
  simp_run
  simp only [pure_bind, hd, Verdict.beq_done, ↓reduceIte]
  with_reducible refine grows_bind_right _ ?_ fun _ => ?_
  · keeps
  with_reducible refine grows_bind_right _ ?_ fun _ => ?_
  · keeps
  with_reducible refine grows_bind_right _ ?_ fun _ => ?_
  · keeps
  with_reducible refine grows_bind_right _ ?_ fun _ => ?_
  · keeps
  with_reducible refine grows_ite _ _ ?_ ?_
  · with_reducible refine grows_bind_left _ (grows_problemsPush _ _) fun _ => ?_
    unfold logFormula
    keeps
  with_reducible refine grows_bind_right _ (keeps_reportDebug env c e rd f _) fun _ => ?_
  with_reducible refine grows_bind_left _ (grows_pushDecision env c e rd f _ hp) fun _ => ?_
  with_reducible refine keeps_bind _ (keeps_reportRest env c e rd f _ _) fun _ => ?_
  keeps

end Imprimatur.Model
