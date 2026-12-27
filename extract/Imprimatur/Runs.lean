/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Imprimatur.ReplayLaws

/-!
# A program's run over the transcript, as a certificate

`Runs E s p out s'` says that the program `p` (`Imprimatur.Prog`), run over
the pure host from the transcript `E` and the state `s`, ends with `out` in
the state `s'`, node by node: a question that the transcript holds raw is
answered by its raw judgement (`Replay.readRaw`), an operation that asks
nothing of the transcript by the pure host's own, and a scope as the pure host
runs it. It is the certificate the driver (`Imprimatur.Drive`) builds as
it runs a program with Lean as the oracle (docs/verified-extraction.md,
phase H). Two theorems make it one:

- *Soundness* (`Runs.run`): a run is the pure host's run of the program,
  `Replay.run E s (Prog.run p) = (out, s')`.
- *Stability* (`Runs.mono`): a run over a transcript is a run over any transcript
  with more raw judgements (`RawExt`), since a question found stays found
  and nothing else reads the raw judgements.

At depth `n + 1` a program ends by leaving its scope: what it ends with is
the program to continue with (`Out`), which the scope's node runs once the
scope is left.
-/

namespace Imprimatur.Replay

open Lean Meta Render Prog

/-- What a program at a depth ends with: at depth 0 its answer; further in,
the program to continue with once the scope is left. -/
abbrev Out (α : Type) : Nat → Type
  | 0 => α
  | n + 1 => Tree α n

/-- What a program's end is, as the interpreter has it (`Prog.Rest`): the
answer; or the continuation's run. -/
def Out.denote {α : Type} : {n : Nat} → Out α n → Rest ReplayM n α
  | 0, a => a
  | _ + 1, k => Prog.run k

/-- The problems after a framed computation (`Replay.framed`). -/
abbrev framedState (s s₁ : State) : State :=
  { s₁ with logs.problems := s.logs.problems ++ s₁.logs.problems.extract s.logs.problems.size }

/-- The state after a scope that opened a local or renamed some: the
locals as they were. -/
abbrev restored (s s₁ : State) : State := { s₁ with world.locals := s.world.locals }

/-- The state after an isolated computation (`Replay.isolated`). -/
abbrev isolatedState (s s₁ : State) : State := { world := s.world, logs := s.logs.append s₁.logs }

/-- The state after a failure under a formula's budget (`Host.guard`). -/
abbrev failedState (s : State) (e : String) : State :=
  { s with logs.failures := appendOnce s.logs.failures #[e] }

/-- A program's run over the transcript, node by node. -/
inductive Runs (E : Env) {α : Type} : {n : Nat} → State → Tree α n → Except String (Out α n) → State → Prop where
  /-- The answer. -/
  | done {s : State} (a : α) : Runs E s (.done a) (.ok a) s
  /-- The scope left, with the program to continue with. -/
  | exit {n : Nat} {s : State} (r : Tree α n) : Runs E s (.exit r) (.ok r) s
  /-- A failure. -/
  | fail {n : Nat} {s : State} (e : String) : Runs E s (.fail e : Tree α n) (.error e) s
  /-- An operation that asks nothing of the transcript: the pure host's, with
  the raw judgements out of reach. -/
  | opOk {n : Nat} {s s₁ s' : State} {q : Op} {c : q.ans → Tree α n} {b : q.ans} {out : Except String (Out α n)}
      (hq : Op.asked q = none) (h : Replay.run E.withoutRaw s (Op.run q) = (.ok b, s₁))
      (hc : Runs E s₁ (c b) out s') : Runs E s (.op q c) out s'
  /-- An operation that asks nothing of the transcript, failing. -/
  | opErr {n : Nat} {s s₁ : State} {q : Op} {c : q.ans → Tree α n} {e : String}
      (hq : Op.asked q = none) (h : Replay.run E.withoutRaw s (Op.run q) = (.error e, s₁)) :
      Runs E s (.op q c) (.error e) s₁
  /-- A question, answered by its raw judgement. -/
  | askOk {n : Nat} {s s₁ s' : State} {q : Op} {c : q.ans → Tree α n} {a : Asked q.ans} {j : RawJudgement}
      {b : q.ans} {out : Except String (Out α n)}
      (hq : Op.asked q = some a) (hf : E.raw.find? (rawKey s a.kind a.args a.texts) = some j)
      (h : Replay.run E s (readRaw j a.dec) = (.ok b, s₁)) (hc : Runs E s₁ (c b) out s') :
      Runs E s (.op q c) out s'
  /-- A question, its raw judgement failing to read. -/
  | askErr {n : Nat} {s s₁ : State} {q : Op} {c : q.ans → Tree α n} {a : Asked q.ans} {j : RawJudgement} {e : String}
      (hq : Op.asked q = some a) (hf : E.raw.find? (rawKey s a.kind a.args a.texts) = some j)
      (h : Replay.run E s (readRaw j a.dec) = (.error e, s₁)) : Runs E s (.op q c) (.error e) s₁
  /-- An isolated body, from the transcript's own world, then the rest. -/
  | isolatedOk {n : Nat} {s s₁ s' : State} {b : Tree α (n + 1)} {k : Tree α n} {out : Except String (Out α n)}
      (hb : Runs E (initial E) b (.ok k) s₁) (hk : Runs E (isolatedState s s₁) k out s') :
      Runs E s (.isolated b) out s'
  /-- An isolated body, failing. -/
  | isolatedErr {n : Nat} {s s₁ : State} {b : Tree α (n + 1)} {e : String}
      (hb : Runs E (initial E) b (.error e) s₁) : Runs E s (.isolated b) (.error e) (isolatedState s s₁)
  /-- A framed body, then the rest. -/
  | framedOk {n : Nat} {s s₁ s' : State} {b : Tree α (n + 1)} {k : Tree α n} {out : Except String (Out α n)}
      (hb : Runs E s b (.ok k) s₁) (hk : Runs E (framedState s s₁) k out s') : Runs E s (.framed b) out s'
  /-- A framed body, failing. -/
  | framedErr {n : Nat} {s s₁ : State} {b : Tree α (n + 1)} {e : String}
      (hb : Runs E s b (.error e) s₁) : Runs E s (.framed b) (.error e) (framedState s s₁)
  /-- A body under a fresh local, then the rest, the locals restored. -/
  | withLocalOk {n : Nat} {s s₁ s' : State} {x : Name} {bi : BinderInfo} {t : Expr} {b : Expr → Tree α (n + 1)}
      {k : Tree α n} {out : Except String (Out α n)}
      (hb : Runs E (pushed s x bi t) (b (mkFVar (freshVar s))) (.ok k) s₁) (hk : Runs E (restored s s₁) k out s') :
      Runs E s (.withLocal x bi t b) out s'
  /-- A body under a fresh local, failing. -/
  | withLocalErr {n : Nat} {s s₁ : State} {x : Name} {bi : BinderInfo} {t : Expr} {b : Expr → Tree α (n + 1)}
      {e : String} (hb : Runs E (pushed s x bi t) (b (mkFVar (freshVar s))) (.error e) s₁) :
      Runs E s (.withLocal x bi t b) (.error e) (restored s s₁)
  /-- A body with locals renamed, then the rest, the locals restored. -/
  | withRenamedOk {n : Nat} {s s₁ s' : State} {rs : Array (FVarId × Name)} {b : Tree α (n + 1)} {k : Tree α n}
      {out : Except String (Out α n)}
      (hb : Runs E (renamed rs s) b (.ok k) s₁) (hk : Runs E (restored s s₁) k out s') :
      Runs E s (.withRenamed rs b) out s'
  /-- A body with locals renamed, failing. -/
  | withRenamedErr {n : Nat} {s s₁ : State} {rs : Array (FVarId × Name)} {b : Tree α (n + 1)} {e : String}
      (hb : Runs E (renamed rs s) b (.error e) s₁) : Runs E s (.withRenamed rs b) (.error e) (restored s s₁)
  /-- An attempt that answered, then the rest. -/
  | attemptOk {n : Nat} {s s₁ s' : State} {b : Tree α (n + 1)} {h : Tree α n} {k : Tree α n}
      {out : Except String (Out α n)}
      (hb : Runs E s b (.ok k) s₁) (hk : Runs E s₁ k out s') : Runs E s (.attempt b h) out s'
  /-- An attempt that failed, then the handler, from the state it left. -/
  | attemptErr {n : Nat} {s s₁ s' : State} {b : Tree α (n + 1)} {h : Tree α n} {e : String}
      {out : Except String (Out α n)}
      (hb : Runs E s b (.error e) s₁) (hh : Runs E s₁ h out s') : Runs E s (.attempt b h) out s'
  /-- A guarded body that answered, then the rest. -/
  | guardOk {n : Nat} {s s₁ s' : State} {b : Tree α (n + 1)} {h : String → Tree α n} {k : Tree α n}
      {out : Except String (Out α n)}
      (hb : Runs E s b (.ok k) s₁) (hk : Runs E s₁ k out s') : Runs E s (.guard b h) out s'
  /-- A guarded body that failed, the failure logged, then the handler. -/
  | guardErr {n : Nat} {s s₁ s' : State} {b : Tree α (n + 1)} {h : String → Tree α n} {e : String}
      {out : Except String (Out α n)}
      (hb : Runs E s b (.error e) s₁) (hh : Runs E (failedState s₁ e) (h e) out s') : Runs E s (.guard b h) out s'

/-! ## Soundness -/

/-- An operation that asks nothing of the transcript runs the same with the raw
judgements out of reach: it does not read them. -/
theorem run_op_withoutRaw (E : Env) (s : State) (q : Op) (hq : Op.asked q = none) :
    Replay.run E s (Op.run q) = Replay.run E.withoutRaw s (Op.run q) := by
  cases q <;> first | rfl | cases hq

/-- A question runs as `ask` of it. -/
theorem op_run_asked (q : Op) {a : Asked q.ans} (hq : Op.asked q = some a) :
    (Op.run q : ReplayM q.ans) = ask a.kind a.args a.texts a.dec := by
  cases q <;> (cases hq <;> rfl)

/-- A question the transcript holds raw runs as its raw judgement. -/
theorem run_ask_raw {α : Type} (E : Env) (s : State) (kind : String) (args : Array Expr) (texts : Array String)
    (dec : Scope → Answer → ReplayM α) {j : RawJudgement} (hf : E.raw.find? (rawKey s kind args texts) = some j) :
    Replay.run E s (ask kind args texts dec) = Replay.run E s (readRaw j dec) := by
  unfold ask
  simp only [run_bind, run_read, run_get]
  rw [hf]

/-- A bind after a computation that answered. -/
theorem run_bind_ok {α β : Type} {E : Env} {s s₁ : State} {x : ReplayM α} {a : α} (k : α → ReplayM β)
    (h : Replay.run E s x = (.ok a, s₁)) : Replay.run E s (x >>= k) = Replay.run E s₁ (k a) := by
  rw [run_bind, h]

/-- A bind after a computation that failed. -/
theorem run_bind_err {α β : Type} {E : Env} {s s₁ : State} {x : ReplayM α} {e : String} (k : α → ReplayM β)
    (h : Replay.run E s x = (.error e, s₁)) : Replay.run E s (x >>= k) = (.error e, s₁) := by
  rw [run_bind, h]

/-- Soundness: a run is the pure host's run of the program. -/
theorem Runs.run {E : Env} {α : Type} {n : Nat} {s s' : State} {p : Tree α n} {out : Except String (Out α n)}
    (h : Runs E s p out s') : Replay.run E s (Prog.run p) = (out.map Out.denote, s') := by
  induction h with
  | done a => rfl
  | exit r => rfl
  | fail e => rfl
  | opOk hq h _ ih =>
    rw [Prog.run_op, run_bind, run_op_withoutRaw _ _ _ hq, h]
    exact ih
  | opErr hq h =>
    rw [Prog.run_op, run_bind, run_op_withoutRaw _ _ _ hq, h]
    rfl
  | askOk hq hf h _ ih =>
    rw [Prog.run_op, run_bind, op_run_asked _ hq, run_ask_raw _ _ _ _ _ _ hf, h]
    exact ih
  | askErr hq hf h =>
    rw [Prog.run_op, run_bind, op_run_asked _ hq, run_ask_raw _ _ _ _ _ _ hf, h]
    rfl
  | @isolatedOk n s s₁ s' b k out hb hk ihb ihk =>
    have h1 : Replay.run E s (Host.isolated (Prog.run b) : ReplayM _) = (.ok (Prog.run k), isolatedState s s₁) := by
      show Replay.run E s (Replay.isolated (Prog.run b)) = _
      rw [run_isolated, ihb]; rfl
    rw [Prog.run_isolated', run_bind_ok _ h1]; exact ihk
  | @isolatedErr n s s₁ b e hb ihb =>
    have h1 : Replay.run E s (Host.isolated (Prog.run b) : ReplayM _) = (.error e, isolatedState s s₁) := by
      show Replay.run E s (Replay.isolated (Prog.run b)) = _
      rw [run_isolated, ihb]; rfl
    rw [Prog.run_isolated', run_bind_err _ h1]; rfl
  | @framedOk n s s₁ s' b k out hb hk ihb ihk =>
    have h1 : Replay.run E s (Host.framed (Prog.run b) : ReplayM _) = (.ok (Prog.run k), framedState s s₁) := by
      show Replay.run E s (Replay.framed (Prog.run b)) = _
      rw [run_framed, ihb]; rfl
    rw [Prog.run_framed', run_bind_ok _ h1]; exact ihk
  | @framedErr n s s₁ b e hb ihb =>
    have h1 : Replay.run E s (Host.framed (Prog.run b) : ReplayM _) = (.error e, framedState s s₁) := by
      show Replay.run E s (Replay.framed (Prog.run b)) = _
      rw [run_framed, ihb]; rfl
    rw [Prog.run_framed', run_bind_err _ h1]; rfl
  | @withLocalOk n s s₁ s' x bi t b k out hb hk ihb ihk =>
    have h1 : Replay.run E s (Host.withLocal x bi t (fun v => Prog.run (b v)) : ReplayM _) =
        (.ok (Prog.run k), restored s s₁) := by
      show Replay.run E s (Replay.withLocal x bi t fun v => Prog.run (b v)) = _
      rw [run_withLocal, ihb]; rfl
    rw [Prog.run_withLocal', run_bind_ok _ h1]; exact ihk
  | @withLocalErr n s s₁ x bi t b e hb ihb =>
    have h1 : Replay.run E s (Host.withLocal x bi t (fun v => Prog.run (b v)) : ReplayM _) =
        (.error e, restored s s₁) := by
      show Replay.run E s (Replay.withLocal x bi t fun v => Prog.run (b v)) = _
      rw [run_withLocal, ihb]; rfl
    rw [Prog.run_withLocal', run_bind_err _ h1]; rfl
  | @withRenamedOk n s s₁ s' rs b k out hb hk ihb ihk =>
    have h1 : Replay.run E s (Host.withRenamed rs (Prog.run b) : ReplayM _) = (.ok (Prog.run k), restored s s₁) := by
      show Replay.run E s (Replay.withRenamed rs (Prog.run b)) = _
      rw [run_withRenamed, ihb]; rfl
    rw [Prog.run_withRenamed', run_bind_ok _ h1]; exact ihk
  | @withRenamedErr n s s₁ rs b e hb ihb =>
    have h1 : Replay.run E s (Host.withRenamed rs (Prog.run b) : ReplayM _) = (.error e, restored s s₁) := by
      show Replay.run E s (Replay.withRenamed rs (Prog.run b)) = _
      rw [run_withRenamed, ihb]; rfl
    rw [Prog.run_withRenamed', run_bind_err _ h1]; rfl
  | @attemptOk n s s₁ s' b h k out hb hk ihb ihk =>
    have h1 : Replay.run E s (Host.attempt (Prog.run b) : ReplayM _) = (.ok (some (Prog.run k)), s₁) := by
      show Replay.run E s (tryCatch (some <$> Prog.run b) fun _ => pure none) = _
      rw [run_tryCatch, run_map, ihb]; rfl
    rw [Prog.run_attempt', run_bind_ok _ h1]; exact ihk
  | @attemptErr n s s₁ s' b h e out hb hh ihb ihh =>
    have h1 : Replay.run E s (Host.attempt (Prog.run b) : ReplayM _) = (.ok none, s₁) := by
      show Replay.run E s (tryCatch (some <$> Prog.run b) fun _ => pure none) = _
      rw [run_tryCatch, run_map, ihb]; rfl
    rw [Prog.run_attempt', run_bind_ok _ h1]; exact ihh
  | @guardOk n s s₁ s' b h k out hb hk ihb ihk =>
    have h1 : Replay.run E s (Host.guard (Prog.run b) : ReplayM _) = (.ok (.ok (Prog.run k)), s₁) := by
      show Replay.run E s (tryCatch (Except.ok <$> Prog.run b) fun e => do
        modify fun s => { s with logs.failures := appendOnce s.logs.failures #[e] }
        pure (Except.error e)) = _
      rw [run_tryCatch, run_map, ihb]; rfl
    rw [Prog.run_guard', run_bind_ok _ h1]; exact ihk
  | @guardErr n s s₁ s' b h e out hb hh ihb ihh =>
    have h1 : Replay.run E s (Host.guard (Prog.run b) : ReplayM _) = (.ok (.error e), failedState s₁ e) := by
      show Replay.run E s (tryCatch (Except.ok <$> Prog.run b) fun e => do
        modify fun s => { s with logs.failures := appendOnce s.logs.failures #[e] }
        pure (Except.error e)) = _
      rw [run_tryCatch, run_map, ihb]; rfl
    rw [Prog.run_guard', run_bind_ok _ h1]; exact ihh

/-- H1, for a program: a run over the transcript is the pure host's answer. -/
theorem Runs.run_prog {E : Env} {α : Type} {s s' : State} {p : Prog α} {out : Except String α}
    (h : Runs E s p out s') : Replay.run E s (Prog.run p) = (out, s') := by
  rw [h.run]
  cases out <;> rfl

/-! ## Stability -/

/-- More raw judgements: every question the first table holds, the second
holds, with the same judgement. -/
def RawExt (t t' : RawTable) : Prop :=
  ∀ k j, t.find? k = some j → t'.find? k = some j

theorem RawExt.refl (t : RawTable) : RawExt t t := fun _ _ h => h

theorem RawExt.trans {t₁ t₂ t₃ : RawTable} (h₁ : RawExt t₁ t₂) (h₂ : RawExt t₂ t₃) : RawExt t₁ t₃ :=
  fun k j h => h₂ k j (h₁ k j h)

/-- Recording a judgement keeps every question found: it goes after those
of its bucket. -/
theorem RawExt.insert (t : RawTable) (k : RawKey) (j : RawJudgement) : RawExt t (t.insert k j) := by
  intro k' j' h
  unfold RawTable.find? RawTable.insert at *
  rw [Std.HashMap.getElem?_insert]
  split
  · rename_i heq
    have : k.hash = k'.hash := by simpa using heq
    rw [← this] at h
    rw [Option.getD_some, Array.find?_push]
    rcases hb : (t[k.hash]?.getD #[]).find? (·.1.beq k') with _ | x
    · rw [hb] at h; cases h
    · rw [hb] at h ⊢
      simp at h ⊢
      exact h
  · exact h

/-- The transcript with other raw judgements. -/
abbrev Env.withRaw (E : Env) (t : RawTable) : Env := { E with raw := t }

/-- A raw table's own transcript, without the raw judgements, is the transcript's. -/
theorem Env.withRaw_withoutRaw (E : Env) (t : RawTable) : (E.withRaw t).withoutRaw = E.withoutRaw := rfl

/-- What runs without the raw judgements runs the same over any table. -/
theorem run_withoutRaw_withRaw {α : Type} (E : Env) (t : RawTable) (s : State) (x : ReplayM α) :
    Replay.run (E.withRaw t) s (withReader Env.withoutRaw x) = Replay.run E s (withReader Env.withoutRaw x) := rfl

/-- Reading a raw judgement runs the same over any table. -/
theorem run_readRaw_withRaw {α : Type} (E : Env) (t : RawTable) (s : State) (j : RawJudgement)
    (dec : Scope → Answer → ReplayM α) :
    Replay.run (E.withRaw t) s (readRaw j dec) = Replay.run E s (readRaw j dec) := by
  unfold readRaw
  simp only [run_bind, run_modify]
  split
  · rfl
  · rfl

/-- Stability: a run over a transcript is a run over the transcript with more raw
judgements. -/
theorem Runs.mono {E : Env} {α : Type} {n : Nat} {s s' : State} {p : Tree α n} {out : Except String (Out α n)}
    (h : Runs E s p out s') {t : RawTable} (ht : RawExt E.raw t) : Runs (E.withRaw t) s p out s' := by
  induction h with
  | done a => exact .done a
  | exit r => exact .exit r
  | fail e => exact .fail e
  | opOk hq h _ ih => exact .opOk hq h ih
  | opErr hq h => exact .opErr hq h
  | askOk hq hf h _ ih => exact .askOk hq (ht _ _ hf) ((run_readRaw_withRaw _ _ _ _ _).trans h) ih
  | askErr hq hf h => exact .askErr hq (ht _ _ hf) ((run_readRaw_withRaw _ _ _ _ _).trans h)
  | isolatedOk _ _ ihb ihk => exact .isolatedOk ihb ihk
  | isolatedErr _ ihb => exact .isolatedErr ihb
  | framedOk _ _ ihb ihk => exact .framedOk ihb ihk
  | framedErr _ ihb => exact .framedErr ihb
  | withLocalOk _ _ ihb ihk => exact .withLocalOk ihb ihk
  | withLocalErr _ ihb => exact .withLocalErr ihb
  | withRenamedOk _ _ ihb ihk => exact .withRenamedOk ihb ihk
  | withRenamedErr _ ihb => exact .withRenamedErr ihb
  | attemptOk _ _ ihb ihk => exact .attemptOk ihb ihk
  | attemptErr _ _ ihb ihh => exact .attemptErr ihb ihh
  | guardOk _ _ ihb ihk => exact .guardOk ihb ihk
  | guardErr _ _ ihb ihh => exact .guardErr ihb ihh

end Imprimatur.Replay
