/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Model.Host
import Model.ProgReplay

/-!
# Every program keeps the problems

The pure host's problems only grow: its problems cell is append-only
(`Replay.appendOnly`), `framed` keeps those before a block, `isolated`
appends what it logged, and nothing else writes them. So every program,
run over the pure host, keeps the problems (`keeps_run`): by induction on
the program (docs/verified-extraction.md, phase H), once, where
`Model.Frame` proves it of each function of the renderer by unfolding it.
A scope's run answers the continuation to run after it, so what is proved
of a program at a depth is that its run keeps the problems and so does
every continuation it answers (`RK`).
-/

namespace Imprimatur.Model

open Lean Render Replay Prog

/-! ## What a computation answers -/

/-- `x` can answer `b`. -/
def Ret {β : Type} (env : Env) (x : ReplayM β) (b : β) : Prop := ∃ s s', Replay.run env s x = (.ok b, s')

theorem keeps_bind_ret {α β : Type} {env : Env} {x : ReplayM α} {k : α → ReplayM β} (hx : Keeps env x)
    (hk : ∀ a, Ret env x a → Keeps env (k a)) : Keeps env (x >>= k) := by
  intro s r s' h
  rw [Replay.run_bind] at h
  rcases hx' : Replay.run env s x with ⟨rx, s₁⟩
  rw [hx'] at h
  cases rx with
  | ok a => exact Problems.le_trans (hx s _ s₁ hx') (hk a ⟨s, s₁, hx'⟩ s₁ r s' h)
  | error e =>
    simp only [Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact hx s _ s₁ hx'

theorem ret_bind {α β : Type} {env : Env} {x : ReplayM α} {k : α → ReplayM β} {b : β} (h : Ret env (x >>= k) b) :
    ∃ a, Ret env x a ∧ Ret env (k a) b := by
  obtain ⟨s, s', h⟩ := h
  rw [Replay.run_bind] at h
  rcases hx : Replay.run env s x with ⟨rx, s₁⟩
  rw [hx] at h
  cases rx with
  | ok a => exact ⟨a, ⟨s, s₁, hx⟩, ⟨s₁, s', h⟩⟩
  | error e => simp at h

theorem ret_pure {α : Type} {env : Env} {a b : α} (h : Ret env (pure a : ReplayM α) b) : b = a := by
  obtain ⟨s, s', h⟩ := h
  simp only [Replay.run_pure, Prod.mk.injEq, Except.ok.injEq] at h
  exact h.1.symm

theorem ret_fail {α : Type} {env : Env} {e : String} {b : α} (h : Ret env (Host.fail e : ReplayM α) b) : False := by
  obtain ⟨s, s', h⟩ := h
  cases h

theorem ret_isolated {α : Type} {env : Env} {x : ReplayM α} {b : α} (h : Ret env (Replay.isolated x) b) :
    Ret env x b := by
  obtain ⟨s, s', h⟩ := h
  rw [Replay.run_isolated] at h
  rcases hx : Replay.run env (initial env) x with ⟨rx, s₁⟩
  rw [hx] at h
  simp only [Prod.mk.injEq] at h
  rw [h.1] at hx
  exact ⟨_, _, hx⟩

theorem ret_framed {α : Type} {env : Env} {x : ReplayM α} {b : α} (h : Ret env (Replay.framed x) b) : Ret env x b := by
  obtain ⟨s, s', h⟩ := h
  rw [Replay.run_framed] at h
  rcases hx : Replay.run env s x with ⟨rx, s₁⟩
  rw [hx] at h
  simp only [Prod.mk.injEq] at h
  rw [h.1] at hx
  exact ⟨_, _, hx⟩

theorem ret_withLocal {α : Type} {env : Env} {n : Name} {bi : BinderInfo} {t : Expr} {k : Expr → ReplayM α} {b : α}
    (h : Ret env (Replay.withLocal n bi t k) b) : ∃ v, Ret env (k v) b := by
  obtain ⟨s, s', h⟩ := h
  rw [Replay.run_withLocal] at h
  rcases hx : Replay.run env (pushed s n bi t) (k (mkFVar (freshVar s))) with ⟨rx, s₁⟩
  rw [hx] at h
  simp only [Prod.mk.injEq] at h
  rw [h.1] at hx
  exact ⟨_, _, _, hx⟩

theorem ret_withRenamed {α : Type} {env : Env} {rs : Array (FVarId × Name)} {k : ReplayM α} {b : α}
    (h : Ret env (Replay.withRenamed rs k) b) : Ret env k b := by
  obtain ⟨s, s', h⟩ := h
  rw [Replay.run_withRenamed] at h
  rcases hx : Replay.run env (renamed rs s) k with ⟨rx, s₁⟩
  rw [hx] at h
  simp only [Prod.mk.injEq] at h
  rw [h.1] at hx
  exact ⟨_, _, hx⟩

theorem ret_attempt {α : Type} {env : Env} {x : ReplayM α} {c : α} (h : Ret env (Host.attempt x : ReplayM (Option α)) (some c)) :
    Ret env x c := by
  obtain ⟨s, s', h⟩ := h
  change Replay.run env s (tryCatch (some <$> x) fun _ => pure none) = _ at h
  rw [Replay.run_tryCatch, Replay.run_map] at h
  rcases hx : Replay.run env s x with ⟨rx, s₁⟩
  rw [hx] at h
  cases rx with
  | ok a =>
    simp only [Prod.mk.injEq, Except.ok.injEq, Option.some.injEq] at h
    rw [h.1] at hx
    exact ⟨_, _, hx⟩
  | error e => simp [Replay.run_pure] at h

theorem ret_guard {α : Type} {env : Env} {x : ReplayM α} {c : α}
    (h : Ret env (Host.guard x : ReplayM (Except String α)) (.ok c)) : Ret env x c := by
  obtain ⟨s, s', h⟩ := h
  change Replay.run env s (tryCatch (Except.ok <$> x) fun e => do
    modify fun s => { s with logs.failures := appendOnce s.logs.failures #[e] }
    pure (Except.error e)) = _ at h
  rw [Replay.run_tryCatch, Replay.run_map] at h
  rcases hx : Replay.run env s x with ⟨rx, s₁⟩
  rw [hx] at h
  cases rx with
  | ok a =>
    simp only [Prod.mk.injEq, Except.ok.injEq] at h
    rw [h.1] at hx
    exact ⟨_, _, hx⟩
  | error e =>
    simp only at h
    rw [Replay.run_bind, Replay.run_modify] at h
    simp [Replay.run_pure] at h

/-! ## Each operation keeps the problems -/

/-- Steps for a decoder. -/
macro "kdec" : tactic => `(tactic| repeat' first
  | exact keeps_pure _ _
  | exact keeps_fail _ _
  | exact keeps_decTerm _ _ _
  | exact keeps_decBool _ _ _
  | exact keeps_decStr _ _ _
  | exact keeps_decNat _ _ _
  | exact keeps_decMVar _ _ _
  | exact keeps_decField _ _ _
  | exact keeps_decField? _ _ _
  | refine keeps_decOpt _ (fun _ _ => ?_) _ _
  | refine keeps_decArr _ (fun _ _ => ?_) _ _
  | refine keeps_bind _ ?_ (fun _ => ?_)
  | refine keeps_map _ _ ?_
  | split)

theorem keeps_decMatcher (env : Env) (sc : Scope) (a : Answer) : Keeps env (decMatcher sc a) := by
  unfold decMatcher; kdec
theorem keeps_decModule (env : Env) (sc : Scope) (a : Answer) : Keeps env (decModule sc a) := by
  unfold decModule; kdec
theorem keeps_decDenotation (env : Env) (r : Validate.Reading) (sc : Scope) (a : Answer) :
    Keeps env (decDenotation r sc a) := by
  unfold decDenotation; kdec
theorem keeps_decSignature (env : Env) (sc : Scope) (a : Answer) : Keeps env (decSignature sc a) := by
  unfold decSignature; kdec
theorem keeps_decTypeCode (env : Env) (sc : Scope) (a : Answer) : Keeps env (decTypeCode sc a) := by
  unfold decTypeCode; kdec
theorem keeps_decNames (env : Env) (sc : Scope) (a : Answer) : Keeps env (decNames sc a) := by
  unfold decNames; kdec

/-- Every question's decoder keeps the problems. -/
theorem keeps_asked (q : Op) {a : Asked q.ans} (hq : Op.asked q = some a) :
    ∀ env sc ans, Keeps env (a.dec sc ans) := by
  intro env sc ans
  cases q <;> simp only [Op.asked, reduceCtorEq, Option.some.injEq] at hq <;> subst hq <;> dsimp only <;>
    first
    | exact keeps_decTerm env sc ans
    | exact keeps_decBool env sc ans
    | exact keeps_decStr env sc ans
    | exact keeps_decMatcher env sc ans
    | exact keeps_decModule env sc ans
    | exact keeps_decDenotation env _ sc ans
    | exact keeps_decSignature env sc ans
    | exact keeps_decTypeCode env sc ans
    | exact keeps_decNames env sc ans
    | kdec

/-- Steps for an operation that asks nothing of the record. -/
macro "kop" : tactic => `(tactic| repeat' first
  | exact keeps_pure _ _
  | exact keeps_get _
  | exact keeps_read _
  | exact keeps_modify _ _ (fun _ => rfl)
  | exact keeps_problemsGet _
  | exact keeps_problemsModify _ _
  | exact keeps_record _ _ _ _ _ _ _ _ _
  | refine keeps_bind _ ?_ (fun _ => ?_)
  | refine keeps_map _ _ ?_)

set_option maxHeartbeats 1000000 in
/-- Every operation keeps the problems. -/
theorem keeps_op (env : Env) (q : Op) : Keeps env (Op.run q : ReplayM q.ans) := by
  match hq : Op.asked q with
  | some a =>
    rw [op_run_asked q hq]
    exact keeps_ask env _ _ _ (keeps_asked q hq)
  | none =>
    cases q
    case getProblems => exact keeps_problemsGet env
    case getUsed => exact keeps_bind env (keeps_get env) fun _ => keeps_pure env _
    case modifyUsed f => exact keeps_modify env _ fun _ => rfl
    case modifyProblems f => exact keeps_problemsModify env f
    case record tex explicit verdict e e' den agreed skeleton =>
      exact keeps_record env tex explicit verdict e e' den agreed skeleton
    all_goals first
      | (cases hq; done)
      | (dsimp only [Op.run]; show Keeps env (_ : ReplayM _); kop)

/-! ## Every program keeps the problems -/

/-- What a program at a depth leaves keeps the problems: at depth 0,
nothing to keep; further in, the continuation's run keeps them, and so
does every continuation it answers. -/
def RK (env : Env) {α : Type} : (n : Nat) → Rest ReplayM n α → Prop
  | 0, _ => True
  | n + 1, c => Keeps env c ∧ ∀ r, Ret env c r → RK env n r

theorem rk_run (env : Env) {α : Type} : ∀ {n : Nat} (p : Tree α n), RK env (n + 1) (Prog.run p : ReplayM _) := by
  intro n p
  induction p with
  | done a =>
    refine ⟨keeps_pure env a, fun r _ => trivial⟩
  | exit r ih =>
    refine ⟨keeps_pure env _, fun r' h => ?_⟩
    rw [ret_pure h]
    exact ih
  | op q c ih =>
    refine ⟨keeps_bind env (keeps_op env q) fun b => (ih b).1, fun r h => ?_⟩
    obtain ⟨b, -, hb⟩ := ret_bind h
    exact (ih b).2 r hb
  | fail e =>
    exact ⟨keeps_hostFail env e, fun r h => (ret_fail h).elim⟩
  | isolated b ih =>
    refine ⟨keeps_bind_ret (keeps_isolated env _) fun c hc => (ih.2 c (ret_isolated hc)).1, fun r h => ?_⟩
    obtain ⟨c, hc, hr⟩ := ret_bind h
    exact (ih.2 c (ret_isolated hc)).2 r hr
  | framed b ih =>
    refine ⟨keeps_bind_ret (keeps_framed env _) fun c hc => (ih.2 c (ret_framed hc)).1, fun r h => ?_⟩
    obtain ⟨c, hc, hr⟩ := ret_bind h
    exact (ih.2 c (ret_framed hc)).2 r hr
  | withLocal x bi t b ih =>
    refine ⟨keeps_bind_ret (keeps_withLocal env x bi t fun v => (ih v).1) fun c hc => ?_, fun r h => ?_⟩
    · obtain ⟨v, hv⟩ := ret_withLocal hc
      exact ((ih v).2 c hv).1
    · obtain ⟨c, hc, hr⟩ := ret_bind h
      obtain ⟨v, hv⟩ := ret_withLocal hc
      exact ((ih v).2 c hv).2 r hr
  | withRenamed rs b ih =>
    refine ⟨keeps_bind_ret (keeps_withRenamed env rs ih.1) fun c hc => (ih.2 c (ret_withRenamed hc)).1,
      fun r h => ?_⟩
    obtain ⟨c, hc, hr⟩ := ret_bind h
    exact (ih.2 c (ret_withRenamed hc)).2 r hr
  | attempt b h ihb ihh =>
    refine ⟨keeps_bind_ret (keeps_attempt env ihb.1) fun o ho => ?_, fun r hr => ?_⟩
    · cases o with
      | some c => exact (ihb.2 c (ret_attempt ho)).1
      | none => exact ihh.1
    · obtain ⟨o, ho, hr⟩ := ret_bind hr
      cases o with
      | some c => exact (ihb.2 c (ret_attempt ho)).2 r hr
      | none => exact ihh.2 r hr
  | guard b h ihb ihh =>
    rw [Prog.run_guard']
    refine ⟨keeps_bind_ret (keeps_guard env ihb.1) fun o ho => ?_, fun r hr => ?_⟩
    · cases o with
      | ok c => exact (ihb.2 c (ret_guard ho)).1
      | error e => exact (ihh e).1
    · obtain ⟨o, ho, hr⟩ := ret_bind hr
      cases o with
      | ok c => exact (ihb.2 c (ret_guard ho)).2 r hr
      | error e => exact (ihh e).2 r hr

/-- **Every program keeps the problems.** -/
theorem keeps_run (env : Env) {α : Type} (p : Prog α) : Keeps env (Prog.run p) := (rk_run env p).1

end Imprimatur.Model
