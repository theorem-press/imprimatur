/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Imprimatur.Replay

/-!
# The laws of running the pure host

What running a computation of the pure host (`Imprimatur.Replay`) from a
state gives, operation by operation: `pure`, a bind, a map, a failure, the
state's reads and writes, `try … catch`, and the scoped operations
(`isolated`, `framed`, `withLocal`, `withRenamed`), each by unfolding. The
model of the extractor (`model/`) reasons with them; the driver that runs
the views in Lean (`Imprimatur.Drive`, docs/verified-extraction.md, phase
H) builds its certificate from them.
-/

namespace Imprimatur.Replay

open Lean Meta Render

/-- Two computations that run the same are the same. -/
theorem ext {α : Type} {x y : ReplayM α} (h : ∀ env s, Replay.run env s x = Replay.run env s y) : x = y := by
  apply ReaderT.ext
  intro env
  apply ExceptT.ext
  apply StateT.ext
  intro s
  exact h env s

/-- Running a bind: the first computation, then the second from the state
it left, unless it failed. -/
theorem run_bind {α β : Type} (env : Env) (s : State) (x : ReplayM α) (k : α → ReplayM β) :
    Replay.run env s (x >>= k) =
      match Replay.run env s x with
      | (.ok a, s') => Replay.run env s' (k a)
      | (.error e, s') => (.error e, s') := by
  rcases h : Replay.run env s x with ⟨r, s'⟩
  simp only [Replay.run] at h ⊢
  cases r <;> simp [ReaderT.run_bind, ExceptT.run_bind, StateT.run_bind, h] <;> rfl

/-- Running a map. -/
theorem run_map {α β : Type} (env : Env) (s : State) (f : α → β) (x : ReplayM α) :
    Replay.run env s (f <$> x) =
      match Replay.run env s x with
      | (.ok a, s') => (.ok (f a), s')
      | (.error e, s') => (.error e, s') := by
  rcases h : Replay.run env s x with ⟨r, s'⟩
  simp only [Replay.run] at h ⊢
  cases r <;> simp [ReaderT.run_map, ExceptT.run_map, StateT.run_map, h] <;> rfl

/-- Running `pure`. -/
theorem run_pure {α : Type} (env : Env) (s : State) (a : α) :
    Replay.run env s (pure a : ReplayM α) = (.ok a, s) := rfl

/-- Running a failure. -/
theorem run_fail {α : Type} (env : Env) (s : State) (e : String) :
    Replay.run env s (Replay.fail e : ReplayM α) = (.error e, s) := rfl

/-- Running a `throw`. -/
theorem run_throw {α : Type} (env : Env) (s : State) (e : String) :
    Replay.run env s (throw e : ReplayM α) = (.error e, s) := rfl

/-- Running `read`. -/
theorem run_read (env : Env) (s : State) : Replay.run env s (read : ReplayM Env) = (.ok env, s) := rfl

/-- Running `get`. -/
theorem run_get (env : Env) (s : State) : Replay.run env s (get : ReplayM State) = (.ok s, s) := rfl

/-- Running `modify`. -/
theorem run_modify (env : Env) (s : State) (f : State → State) :
    Replay.run env s (modify f : ReplayM Unit) = (.ok (), f s) := rfl

/-- Running `freshName`. -/
theorem run_freshName (env : Env) (s : State) (pre : String) :
    Replay.run env s (freshName pre) =
      (.ok (Name.num (Name.mkSimple pre) s.world.fresh), { s with world.fresh := s.world.fresh + 1 }) := rfl

/-- Running a `try … catch`: the computation, or on failure the handler
from the state it left. -/
theorem run_tryCatch {α : Type} (env : Env) (s : State) (x : ReplayM α) (h : String → ReplayM α) :
    Replay.run env s (tryCatch x h) =
      match Replay.run env s x with
      | (.ok a, s') => (.ok a, s')
      | (.error e, s') => Replay.run env s' (h e) := by
  rcases hr : Replay.run env s x with ⟨r, s'⟩
  simp only [Replay.run, ReaderT.run, ExceptT.run] at hr ⊢
  change StateT.run (ExceptT.tryCatch (x env) fun e => h e env) s = _
  cases r <;> simp [ExceptT.tryCatch, ExceptT.mk, StateT.run_bind, hr] <;> rfl

/-- Running an isolated computation: the computation from the transcript's own
world with nothing logged, its answer, the world as it was, and its logs
appended. This is `isolated`'s definition. -/
theorem run_isolated {α : Type} (env : Env) (s : State) (x : ReplayM α) :
    Replay.run env s (Replay.isolated x) =
      ((Replay.run env (initial env) x).1,
       { world := s.world, logs := s.logs.append (Replay.run env (initial env) x).2.logs }) := rfl

/-- Running a framed computation: the computation itself, its answer, and
the problems before it, then what it added. This is `framed`'s definition. -/
theorem run_framed {α : Type} (env : Env) (s : State) (x : ReplayM α) :
    Replay.run env s (Replay.framed x) =
      ((Replay.run env s x).1,
       { (Replay.run env s x).2 with logs.problems :=
           s.logs.problems ++ (Replay.run env s x).2.logs.problems.extract s.logs.problems.size }) := rfl

/-- The variable a local's opening takes. -/
abbrev freshVar (s : State) : FVarId := ⟨Name.num (Name.mkSimple "pure.x") s.world.fresh⟩

/-- The state a local's continuation starts from: the counter advanced, the
local pushed. -/
abbrev pushed (s : State) (n : Name) (bi : BinderInfo) (t : Expr) : State :=
  { s with world.fresh := s.world.fresh + 1,
           world.locals := s.world.locals.push { fvarId := freshVar s, name := n, type := t, bi } }

/-- Running a local's opening: the continuation from the state with the
local pushed, then the locals restored, whatever it answers. -/
theorem run_withLocal {α : Type} (env : Env) (s : State) (n : Name) (bi : BinderInfo) (t : Expr)
    (k : Expr → ReplayM α) :
    Replay.run env s (Replay.withLocal n bi t k) =
      ((Replay.run env (pushed s n bi t) (k (mkFVar (freshVar s)))).1,
       { (Replay.run env (pushed s n bi t) (k (mkFVar (freshVar s)))).2 with world.locals := s.world.locals }) := by
  simp only [Replay.withLocal, run_bind, run_freshName, run_get, run_modify, run_tryCatch, run_map]
  rcases Replay.run env (pushed s n bi t) (k (mkFVar (freshVar s))) with ⟨r, s₂⟩
  cases r <;> simp only [run_pure, run_throw]

/-- The locals renamed. -/
abbrev renamed (rs : Array (FVarId × Name)) (s : State) : State :=
  { s with world.locals := renameLocals rs s.world.locals }

/-- Running a renaming: the continuation from the state with the locals
renamed, then the locals restored, whatever it answers. -/
theorem run_withRenamed {α : Type} (env : Env) (s : State) (rs : Array (FVarId × Name)) (k : ReplayM α) :
    Replay.run env s (Replay.withRenamed rs k) =
      ((Replay.run env (renamed rs s) k).1, { (Replay.run env (renamed rs s) k).2 with world.locals := s.world.locals }) := by
  simp only [Replay.withRenamed, run_bind, run_get, run_modify, run_tryCatch, run_map]
  rcases Replay.run env (renamed rs s) k with ⟨r, s₂⟩
  cases r <;> simp only [run_pure, run_throw]

end Imprimatur.Replay
