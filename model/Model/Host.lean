/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Imprimatur
import SpliceModel.Summary

/-!
# The laws of the pure host

What the model reasons with of a computation of the pure host
(`Imprimatur.Replay`): what it returns (`Returns`), satisfies
(`Satisfies`), keeps of the problems (`Keeps`, `Grows`, `Marks`) and passes
clean (`Passes`), with a law for each of the host's forms and operations,
the decoders of the transcript and the scoped operations, and the decisions on
a read (`Render.decide`). The model of the extractor over programs
(`Model.Adequacy` and after, docs/verified-extraction.md, phase H) lifts
them to the views' programs run by the interpreter.
-/

namespace Imprimatur.Model

open Lean Render Views Replay

/-- Running a bind: the first computation, then the second from the state
it left, unless it failed (`Imprimatur.ReplayLaws`). -/
theorem run_bind {α β : Type} (env : Env) (s : State) (x : ReplayM α) (k : α → ReplayM β) :
    Replay.run env s (x >>= k) =
      match Replay.run env s x with
      | (.ok a, s') => Replay.run env s' (k a)
      | (.error e, s') => (.error e, s') :=
  Replay.run_bind env s x k

/-- Running a map. -/
theorem run_map {α β : Type} (env : Env) (s : State) (f : α → β) (x : ReplayM α) :
    Replay.run env s (f <$> x) =
      match Replay.run env s x with
      | (.ok a, s') => (.ok (f a), s')
      | (.error e, s') => (.error e, s') :=
  Replay.run_map env s f x

/-- Running `pure`. -/
theorem run_pure {α : Type} (env : Env) (s : State) (a : α) :
    Replay.run env s (pure a : ReplayM α) = (.ok a, s) := rfl

/-- Running an isolated computation: the computation from the transcript's own
world with nothing logged, its answer, the world as it was, and its logs
appended. This is `isolated`'s definition. -/
theorem run_isolated {α : Type} (env : Env) (s : State) (x : ReplayM α) :
    Replay.run env s (Replay.isolated x) =
      ((Replay.run env (initial env) x).1,
       { world := s.world, logs := s.logs.append (Replay.run env (initial env) x).2.logs }) := rfl

/-- `x` returns `b`: whenever it answers, from any state, the answer is `b`. -/
def Returns {α : Type} (env : Env) (x : ReplayM α) (b : α) : Prop :=
  ∀ s b' s', Replay.run env s x = (.ok b', s') → b' = b

theorem returns_pure {α : Type} (env : Env) (a : α) : Returns env (pure a) a := by
  intro s b' s' h
  rw [run_pure] at h
  cases h; rfl

theorem returns_bind {α β : Type} (env : Env) {x : ReplayM α} {k : α → ReplayM β} {b : α} {c : β}
    (hx : Returns env x b) (hk : Returns env (k b) c) : Returns env (x >>= k) c := by
  intro s c' s' h
  rw [run_bind] at h
  rcases hr : Replay.run env s x with ⟨r, s₁⟩
  rw [hr] at h
  cases r with
  | ok a =>
    rw [hx s a s₁ hr] at h
    exact hk s₁ c' s' h
  | error e => cases h

theorem returns_map {α β : Type} (env : Env) {x : ReplayM α} {b : α} (f : α → β)
    (hx : Returns env x b) : Returns env (f <$> x) (f b) := by
  intro s c' s' h
  rw [run_map] at h
  rcases hr : Replay.run env s x with ⟨r, s₁⟩
  rw [hr] at h
  cases r with
  | ok a =>
    cases h
    rw [hx _ _ _ hr]
  | error e => cases h

/-- A conditional returns `b` when both branches do. -/
theorem returns_ite {α : Type} (env : Env) (p : Prop) [Decidable p] {x y : ReplayM α} {b : α}
    (hx : Returns env x b) (hy : Returns env y b) : Returns env (if p then x else y) b := by
  split <;> assumption

/-- A computation of `Unit` returns `()`. -/
theorem returns_unit (env : Env) (x : ReplayM Unit) : Returns env x () := by
  intro _ b' _ _
  cases b'; rfl

/-- An isolated computation returns what it answers from the transcript's own
world, whatever `d` stands for a failure. -/
theorem returns_isolated {α : Type} (env : Env) (x : ReplayM α) (d : α) :
    Returns env (Replay.isolated x) ((Replay.run env (initial env) x).1.toOption.getD d) := by
  intro s b' s' h
  rw [run_isolated] at h
  have h1 := congrArg Prod.fst h
  simp only at h1
  rw [h1]
  rfl

/-- `Except.toOption` is `some` only of `ok`. -/
theorem Except.toOption_eq_some {ε α : Type} {e : Except ε α} {a : α} (h : e.toOption = some a) : e = .ok a := by
  cases e with
  | error _ => simp [Except.toOption] at h
  | ok b => simp [Except.toOption] at h; rw [h]

/-- `x` satisfies `P`: whenever it answers, from any state, the answer has `P`. -/
def Satisfies {α : Type} (env : Env) (x : ReplayM α) (P : α → Prop) : Prop :=
  ∀ s b s', Replay.run env s x = (.ok b, s') → P b

theorem satisfies_pure {α : Type} (env : Env) {a : α} {P : α → Prop} (h : P a) : Satisfies env (pure a) P := by
  intro s b s' hr
  rw [run_pure] at hr
  cases hr
  exact h

theorem satisfies_of_returns {α : Type} (env : Env) {x : ReplayM α} {b : α} (h : Returns env x b) :
    Satisfies env x (· = b) := h

theorem satisfies_bind {α β : Type} (env : Env) {x : ReplayM α} {k : α → ReplayM β} {P : α → Prop} {Q : β → Prop}
    (hx : Satisfies env x P) (hk : ∀ a, P a → Satisfies env (k a) Q) : Satisfies env (x >>= k) Q := by
  intro s c s' h
  rw [run_bind] at h
  rcases hr : Replay.run env s x with ⟨r, s₁⟩
  rw [hr] at h
  cases r with
  | ok a => exact hk a (hx s a s₁ hr) s₁ c s' h
  | error e => cases h

theorem satisfies_map {α β : Type} (env : Env) {x : ReplayM α} {P : α → Prop} {Q : β → Prop} (f : α → β)
    (hx : Satisfies env x P) (hf : ∀ a, P a → Q (f a)) : Satisfies env (f <$> x) Q := by
  intro s c s' h
  rw [run_map] at h
  rcases hr : Replay.run env s x with ⟨r, s₁⟩
  rw [hr] at h
  cases r with
  | ok a =>
    cases h
    exact hf a (hx _ _ _ hr)
  | error e => cases h

theorem satisfies_ite {α : Type} (env : Env) (p : Prop) [Decidable p] {x y : ReplayM α} {P : α → Prop}
    (hx : Satisfies env x P) (hy : Satisfies env y P) : Satisfies env (if p then x else y) P := by
  split <;> assumption

theorem satisfies_isolated {α : Type} (env : Env) {x : ReplayM α} {P : α → Prop} (hx : Satisfies env x P) :
    Satisfies env (Replay.isolated x) P := by
  intro s b s' h
  rw [run_isolated] at h
  have h1 := congrArg Prod.fst h
  simp only at h1
  rcases hr : Replay.run env (initial env) x with ⟨r, s₁⟩
  rw [hr] at h1
  cases r with
  | ok a =>
    cases h1
    exact hx _ _ _ hr
  | error e => cases h1

/-- Running a framed computation: the computation itself, its answer, and
the problems before it, then what it added. This is `framed`'s definition. -/
theorem run_framed {α : Type} (env : Env) (s : State) (x : ReplayM α) :
    Replay.run env s (Replay.framed x) =
      ((Replay.run env s x).1,
       { (Replay.run env s x).2 with logs.problems :=
           s.logs.problems ++ (Replay.run env s x).2.logs.problems.extract s.logs.problems.size }) := rfl

theorem satisfies_framed {α : Type} (env : Env) {x : ReplayM α} {P : α → Prop} (hx : Satisfies env x P) :
    Satisfies env (Replay.framed x) P := by
  intro s b s' h
  rw [run_framed] at h
  have h1 := congrArg Prod.fst h
  simp only at h1
  rcases hr : Replay.run env s x with ⟨r, s₁⟩
  rw [hr] at h1
  cases r with
  | ok a =>
    cases h1
    exact hx _ _ _ hr
  | error e => cases h1

/-- Any answer of a computation of `Unit` is `()`. -/
theorem satisfies_true {α : Type} (env : Env) (x : ReplayM α) : Satisfies env x fun _ => True :=
  fun _ _ _ _ => trivial

/-- Weakening. -/
theorem Satisfies.mono {α : Type} {env : Env} {x : ReplayM α} {P Q : α → Prop} (hx : Satisfies env x P)
    (h : ∀ a, P a → Q a) : Satisfies env x Q :=
  fun s b s' hr => h b (hx s b s' hr)

/-- Running a `try … catch`: the computation, or on failure the handler
from the state it left. -/
theorem run_tryCatch {α : Type} (env : Env) (s : State) (x : ReplayM α) (h : String → ReplayM α) :
    Replay.run env s (tryCatch x h) =
      match Replay.run env s x with
      | (.ok a, s') => (.ok a, s')
      | (.error e, s') => Replay.run env s' (h e) :=
  Replay.run_tryCatch env s x h

theorem satisfies_tryCatch {α : Type} (env : Env) {x : ReplayM α} {h : String → ReplayM α} {P : α → Prop}
    (hx : Satisfies env x P) (hh : ∀ e, Satisfies env (h e) P) : Satisfies env (tryCatch x h) P := by
  intro s b s' hr
  rw [run_tryCatch] at hr
  rcases hx' : Replay.run env s x with ⟨r, s₁⟩
  rw [hx'] at hr
  cases r with
  | ok a =>
    cases hr
    exact hx _ _ _ hx'
  | error e => exact hh e _ _ _ hr

/-- A failure answers nothing. -/
theorem satisfies_throw {α : Type} (env : Env) (e : String) (P : α → Prop) :
    Satisfies env (throw e : ReplayM α) P := by
  intro s b s' h
  cases h

/-- Opening a local in the pure host: the continuation's answer. -/
theorem satisfies_withLocal {α : Type} (env : Env) (n : Name) (bi : BinderInfo) (t : Expr)
    {k : Expr → ReplayM α} {P : α → Prop} (hk : ∀ x, Satisfies env (k x) P) :
    Satisfies env (Replay.withLocal n bi t k) P := by
  unfold Replay.withLocal
  refine satisfies_bind env (satisfies_true env _) fun f _ => ?_
  refine satisfies_bind env (satisfies_true env _) fun saved _ => ?_
  refine satisfies_bind env (satisfies_true env _) fun _ _ => ?_
  refine satisfies_bind env (P := fun r : Except String α => ∀ a, r = .ok a → P a)
    (satisfies_tryCatch env (satisfies_map env _ (hk _) fun a ha b hb => by cases hb; exact ha)
      fun e => satisfies_pure env fun a h => by cases h) fun r hr => ?_
  refine satisfies_bind env (satisfies_true env _) fun _ _ => ?_
  cases r with
  | ok a => exact satisfies_pure env (hr a rfl)
  | error e => exact satisfies_throw env e P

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

theorem keeps_withoutRaw {α : Type} (env : Env) {x : ReplayM α} (hx : Keeps env.withoutRaw x) :
    Keeps env (withReader Env.withoutRaw x) :=
  fun s r s' h => hx s r s' h

theorem keeps_readRaw {α : Type} (env : Env) (j : RawJudgement) {dec : Scope → Answer → ReplayM α}
    (hdec : ∀ env sc a, Keeps env (dec sc a)) : Keeps env (readRaw j dec) := by
  unfold readRaw
  refine keeps_bind env (keeps_modify env _ fun _ => rfl) fun _ => ?_
  split
  · exact keeps_fail env _
  · exact keeps_withoutRaw env (hdec _ _ _)

/-- A decoding keeps the problems when its body does, with the judgements
out of reach. -/
theorem keeps_decoding {α : Type} (env : Env) {x : ReplayM α} (hx : Keeps env.withoutJudgements x) :
    Keeps env (decoding x) := by
  intro s r s' h
  have hd : Replay.run env s (decoding x) =
      ((Replay.run env.withoutJudgements s x).1,
       { (Replay.run env.withoutJudgements s x).2 with logs.missing := s.logs.missing }) := rfl
  rw [hd] at h
  cases h
  exact hx s (Replay.run env.withoutJudgements s x).1 (Replay.run env.withoutJudgements s x).2 rfl

theorem keeps_ask {α : Type} (env : Env) (kind : String) (args : Array Expr) (texts : Array String)
    {dec : Scope → Answer → ReplayM α} (hdec : ∀ env sc a, Keeps env (dec sc a)) :
    Keeps env (ask kind args texts dec) := by
  unfold ask
  refine keeps_bind env (keeps_read env) fun e => ?_
  refine keeps_bind env (keeps_get env) fun s => ?_
  split
  · exact keeps_readRaw env _ hdec
  · refine keeps_bind env (keeps_question env kind args texts) fun ⟨key, l⟩ => ?_
    refine keeps_bind env (keeps_read env) fun e => ?_
    split
    · exact keeps_decoding env (keeps_bind _ (keeps_answerScope _ _ _) fun sc => hdec _ sc _)
    · exact keeps_bind env (keeps_modify env _ fun _ => rfl) fun _ => keeps_fail env _

theorem keeps_decTerm (env : Env) (sc : Scope) (a : Answer) : Keeps env (decTerm sc a) := by
  unfold decTerm
  split
  · split
    · exact keeps_term env sc _ _
    · exact keeps_fail env _
  · exact keeps_pure env _
  · exact keeps_fail env _

theorem keeps_decBool (env : Env) (sc : Scope) (a : Answer) : Keeps env (decBool sc a) := by
  unfold decBool
  split
  · split
    · exact keeps_pure env _
    · exact keeps_fail env _
  · exact keeps_pure env _
  · exact keeps_fail env _

theorem keeps_decStr (env : Env) (sc : Scope) (a : Answer) : Keeps env (decStr sc a) := by
  unfold decStr
  split
  · split
    · exact keeps_pure env _
    · exact keeps_fail env _
  · exact keeps_pure env _
  · exact keeps_fail env _

theorem keeps_decNat (env : Env) (sc : Scope) (a : Answer) : Keeps env (decNat sc a) := by
  unfold decNat
  split
  · split
    · exact keeps_pure env _
    · exact keeps_fail env _
  · exact keeps_pure env _
  · exact keeps_fail env _

theorem keeps_decOpt {α : Type} (env : Env) {dec : Scope → Answer → ReplayM α} (hdec : ∀ sc a, Keeps env (dec sc a))
    (sc : Scope) (a : Answer) : Keeps env (decOpt dec sc a) := by
  unfold decOpt
  split
  · exact keeps_pure env _
  · exact keeps_pure env _
  · exact keeps_map env _ (hdec sc _)

theorem keeps_decArr {α : Type} (env : Env) {dec : Scope → Answer → ReplayM α} (hdec : ∀ sc a, Keeps env (dec sc a))
    (sc : Scope) (a : Answer) : Keeps env (decArr dec sc a) := by
  unfold decArr
  split
  · split
    · rename_i xs _
      rw [Array.mapM_eq_mapM_toList]
      exact keeps_map env _ (keeps_mapM env _ (fun j => hdec sc _) xs.toList)
    · exact keeps_fail env _
  · rename_i xs
    rw [Array.mapM_eq_mapM_toList]
    exact keeps_map env _ (keeps_mapM env _ (fun a => hdec sc a) xs.toList)
  · exact keeps_fail env _

theorem keeps_decField? (env : Env) (a : Answer) (k : String) : Keeps env (decField? a k) := by
  unfold decField?
  split
  · split
    · exact keeps_pure env _
    · exact keeps_pure env _
  · exact keeps_pure env _
  · exact keeps_fail env _

theorem keeps_decField (env : Env) (a : Answer) (k : String) : Keeps env (decField a k) := by
  unfold decField
  refine keeps_bind env (keeps_decField? env a k) fun v => ?_
  split
  · exact keeps_pure env _
  · exact keeps_fail env _

theorem keeps_decMVar (env : Env) (sc : Scope) (a : Answer) : Keeps env (decMVar sc a) := by
  unfold decMVar
  refine keeps_bind env (keeps_decTerm env sc a) fun e => ?_
  split
  · exact keeps_pure env _
  · exact keeps_fail env _

theorem keeps_instantiate (env : Env) (e : Expr) : Keeps env (Host.instantiate e : ReplayM Expr) :=
  keeps_ask env _ _ _ fun env => keeps_decTerm env

theorem keeps_typeKey (env : Env) (t : Expr) : Keeps env (Host.typeKey t : ReplayM String) :=
  keeps_ask env _ _ _ fun env => keeps_decStr env

theorem keeps_print (env : Env) (strip : Array Name) (e : Expr) (explicit : Bool) (width : Nat) :
    Keeps env (Host.print strip e explicit width : ReplayM String) :=
  keeps_ask env _ _ _ fun env => keeps_decStr env

theorem keeps_openHoles (env : Env) (e : Expr) : Keeps env (Host.openHoles e : ReplayM (Array MVarId)) :=
  keeps_ask env _ _ _ fun env => keeps_decArr env (keeps_decMVar env)

theorem keeps_mvarType? (env : Env) (h : MVarId) : Keeps env (Host.mvarType? h : ReplayM (Option Expr)) :=
  keeps_ask env _ _ _ fun env => keeps_decOpt env (keeps_decTerm env)

theorem keeps_record (env : Env) (tex : String) (explicit : Nat) (verdict : String) (e e' : Expr)
    (den : Option Expr) (agreed : Bool) (skeleton : Option Expr) :
    Keeps env (Host.record tex explicit verdict e e' den agreed skeleton : ReplayM (Except String Unit)) := by
  show Keeps env (onWorld (Record.formula tex explicit verdict e e' den agreed skeleton) >>= fun f =>
    (modify fun s => { s with logs.formulas := s.logs.formulas.push f,
                              logs.rawFormulas := s.logs.rawFormulas.push
                                { tex, explicit, verdict, part := e, normalised := e', denotation := den,
                                  agrees := agreed, skeleton, locals := s.world.locals } } : ReplayM Unit) >>= fun _ =>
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

theorem keeps_mark (env : Env) (name : String) : Keeps env (Host.mark name : ReplayM Unit) := keeps_pure env _

theorem keeps_timing (env : Env) (what since : String) (spans : List (String × String × String))
    (fields : List (String × Json)) : Keeps env (Host.timing what since spans fields : ReplayM Unit) := keeps_pure env _

theorem keeps_note (env : Env) (kind : String) (decided against : Bool) (what : String) :
    Keeps env (Host.note kind decided against what : ReplayM Unit) := keeps_pure env _

/-- The verdict `done` is itself. -/
theorem Verdict.beq_done : (Render.Verdict.done == Render.Verdict.done) = true := rfl

/-- The problems grow: an answer logs one more. -/
def Grows {α : Type} (env : Env) (x : ReplayM α) : Prop :=
  ∀ s b s', Replay.run env s x = (.ok b, s') → s.logs.problems.size < s'.logs.problems.size

theorem Keeps.size_le {α : Type} {env : Env} {x : ReplayM α} (hx : Keeps env x) {s : State} {r : Except String α}
    {s' : State} (h : Replay.run env s x = (r, s')) : s.logs.problems.size ≤ s'.logs.problems.size := by
  have := (hx s r s' h).length_le
  simpa using this

/-- Reading the problems cell. -/
theorem keeps_problemsGet (env : Env) : Keeps env problemsCell.get :=
  keeps_bind env (keeps_get env) fun _ => keeps_pure env _

/-- An append-only update of the problems keeps them. -/
theorem prefix_appendOnly (ps qs : Array String) : ps.toList <+: (appendOnly ps qs).toList := by
  unfold appendOnly
  rw [Array.toList_append]
  exact List.prefix_append _ _

/-- A push, append-only, is the push. -/
theorem appendOnly_push (ps : Array String) (m : String) : appendOnly ps (ps.push m) = ps.push m := by
  unfold appendOnly
  apply Array.ext'
  simp [Array.toList_extract, List.extract]

/-- Any update through the problems cell keeps them. -/
theorem keeps_problemsModify (env : Env) (f : Array String → Array String) : Keeps env (problemsCell.modify f) := by
  intro s r s' h
  cases h
  exact prefix_appendOnly _ _

/-- A push through the problems cell. -/
theorem keeps_problemsPush (env : Env) (msg : String) : Keeps env (problemsCell.modify fun x => x.push msg) :=
  keeps_problemsModify env _

theorem grows_problemsPush (env : Env) (msg : String) : Grows env (problemsCell.modify fun x => x.push msg) := by
  intro s b s' h
  cases h
  show s.logs.problems.size < (appendOnly s.logs.problems (s.logs.problems.push msg)).size
  rw [appendOnly_push]
  simp

theorem grows_ite {α : Type} (env : Env) (p : Prop) {_ : Decidable p} {x y : ReplayM α}
    (hx : Grows env x) (hy : Grows env y) : Grows env (if p then x else y) := by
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

theorem keeps_trace (env : Env) (msg : ReplayM String) : Keeps env (Host.trace msg : ReplayM Unit) := keeps_pure env _

theorem keeps_log (env : Env) (spans : List (String × String × String)) (fields : List (String × Json)) :
    Keeps env (Host.log spans fields : ReplayM Unit) := keeps_pure env _

theorem keeps_hostFail {α : Type} (env : Env) (msg : String) : Keeps env (Host.fail msg : ReplayM α) := keeps_throw env msg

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

/-- A framed computation keeps the problems, by definition. -/
theorem keeps_framed {α : Type} (env : Env) (x : ReplayM α) : Keeps env (Replay.framed x) := by
  intro s r s' h
  rw [run_framed] at h
  cases h
  show s.logs.problems.toList <+: (s.logs.problems ++ _).toList
  rw [Array.toList_append]
  exact List.prefix_append _ _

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

/-- An isolated computation passes as it does from the transcript's own world:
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

/-- A decision that is not `done` names no problem. -/
theorem decide_not_done (r : Read) (hv : (Render.decide r).verdict ≠ .done) :
    (Render.decide r).problem = none := by
  obtain ⟨dec, hdec⟩ : ∃ dec, Render.decide r = dec := ⟨_, rfl⟩
  rw [hdec] at hv ⊢
  rw [Render.decide] at hdec
  by_cases hts : (Validate.tokenize r.tex).isEmpty = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hts)] at hdec
    subst hdec
    exact absurd rfl hv
  rw [ite_eq_right_of_eq_false _ _ (eq_false hts)] at hdec
  repeat' split at hdec
  all_goals (subst hdec; first | exact absurd rfl hv | rfl)

/-- Without `retry`, every decision is `done`. -/
theorem decide_done_of_not_retry (r : Read) (hr : r.retry = false) : (Render.decide r).verdict = .done := by
  obtain ⟨dec, hdec⟩ : ∃ dec, Render.decide r = dec := ⟨_, rfl⟩
  rw [hdec]
  rw [Render.decide] at hdec
  by_cases hts : (Validate.tokenize r.tex).isEmpty = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hts)] at hdec
    subst hdec
    rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false hts)] at hdec
  repeat' split at hdec
  all_goals (subst hdec; first | rfl | simp_all)

theorem Verdict.eq_done_of_beq {v : Render.Verdict} (h : (v == .done) = true) : v = .done := by
  cases v <;> first | rfl | cases h

theorem Verdict.beq_done_eq_false {v : Render.Verdict} (h : v ≠ .done) : (v == .done) = false := by
  cases v <;> first | exact absurd rfl h | rfl

/-- A read is clear: the decision on it found no problem and is `done`. -/
def Clear (r : Read) : Prop :=
  (Render.decide r).problem = none ∧ (Render.decide r).verdict = .done

/-- A verdict answered on a read, clean: the decision found no problem and
the verdict is the decision's. -/
def Answered (v : Render.Verdict) (r : Read) : Prop :=
  (Render.decide r).problem = none ∧ v = (Render.decide r).verdict

theorem satisfies_and {α : Type} {env : Env} {x : ReplayM α} {P Q : α → Prop} (hp : Satisfies env x P)
    (hq : Satisfies env x Q) : Satisfies env x fun b => P b ∧ Q b :=
  fun s b s' h => ⟨hp s b s' h, hq s b s' h⟩

theorem passes_and_satisfies {α : Type} {env : Env} {x : ReplayM α} {P Q : α → Prop} (hp : Passes env x P)
    (hs : Satisfies env x Q) : Passes env x fun b => P b ∧ Q b :=
  fun s r s' h he => ⟨(hp s r s' h he).1, fun b hb => ⟨(hp s r s' h he).2 b hb, hs s b s' (hb ▸ h)⟩⟩

theorem passes_map_const {α β : Type} (env : Env) {x : ReplayM α} {A : Prop} (f : α → β)
    (hx : Passes env x fun _ => A) : Passes env (f <$> x) fun _ => A :=
  passes_map env f hx fun _ h => h

/-- A `for` over a list whose body yields, each step saying `P` of its element. -/
theorem passes_forIn {α : Type} (env : Env) (f : α → Unit → ReplayM (ForInStep Unit)) (P : α → Prop)
    (hf : ∀ a, Passes env (f a ()) fun step => step = .yield () ∧ P a) :
    ∀ (l : List α), Passes env (forIn l () f) fun _ => ∀ a ∈ l, P a
  | [] => by
    rw [List.forIn_nil]
    exact passes_pure env fun _ h => nomatch h
  | a :: l => by
    rw [List.forIn_cons]
    refine passes_bind env (hf a) fun step => ?_
    cases step with
    | done b => exact passes_pure env fun ⟨h, _⟩ => nomatch h
    | yield b =>
      cases b
      exact (passes_forIn env f P hf l).mono fun _ hl ⟨_, ha⟩ x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ha
        · exact hl x hx

/-- An isolated computation, clean, logged no problem from the transcript's own world. -/
theorem passes_isolated_clean {α : Type} (env : Env) (x : ReplayM α) :
    Passes env (Replay.isolated x) fun _ =>
      (Replay.run env (initial env) (Replay.isolated x)).2.logs.problems.isEmpty = true := by
  intro s r s' h he
  rw [run_isolated] at h
  cases h
  simp only [Logs.append] at he
  rw [Array.isEmpty_iff_size_eq_zero, Array.size_append] at he
  have h0 : (initial env).logs.problems.size = 0 := rfl
  refine ⟨by rw [Array.isEmpty_iff_size_eq_zero]; omega, fun _ _ => ?_⟩
  rw [run_isolated]
  simp only [Logs.append]
  rw [Array.isEmpty_iff_size_eq_zero, Array.size_append]
  omega

/-- An isolated computation answers what it answers from the transcript's own world. -/
theorem satisfies_isolated_eval {α : Type} (env : Env) (x : ReplayM α) :
    Satisfies env (Replay.isolated x) fun b => (Replay.run env (initial env) (Replay.isolated x)).1 = .ok b := by
  intro s b s' h
  rw [run_isolated] at h ⊢
  have h1 := congrArg Prod.fst h
  simp only at h1
  exact h1

/-- A bind that answers has its first part answer, and its second answer
from the state the first left. -/
theorem ok_bind {α β : Type} (env : Env) (s : State) (x : ReplayM α) (k : α → ReplayM β) {b : β} {s' : State}
    (h : Replay.run env s (x >>= k) = (.ok b, s')) :
    ∃ a s₁, Replay.run env s x = (.ok a, s₁) ∧ Replay.run env s₁ (k a) = (.ok b, s') := by
  rw [run_bind] at h
  rcases hx : Replay.run env s x with ⟨r, s₁⟩
  rw [hx] at h
  cases r with
  | ok a => exact ⟨a, s₁, rfl, h⟩
  | error e => simp at h

/-- An isolated computation that answers answers as the transcript's own. -/
theorem ok_isolated {α : Type} (env : Env) (s : State) (x : ReplayM α) {a : α} {s' : State}
    (h : Replay.run env s (Replay.isolated x) = (.ok a, s')) : (Replay.run env (initial env) x).1 = .ok a := by
  rw [run_isolated] at h
  exact (Prod.mk.inj h).1

end Imprimatur.Model
