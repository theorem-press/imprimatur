/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Model.Prog

/-!
# Syntax runs in the pure host

The pure host (`Imprimatur.Replay`) keeps the renderer's cells in its logs,
so it is a host for syntax (`Prog.Cells`), and its scoped operations commute
with `map` and its failure absorbs a continuation (`Prog.LawfulHost`), so
running syntax in it is a homomorphism (`Prog.run_bind`, `Prog.run_isolated`,
...): a view over syntax, run in the pure host, is the view over the pure
host, method by method.
-/

namespace Imprimatur.Replay

open Lean Meta Render

/-- The pure host's scoped operations commute with `map`, and its failure
absorbs a continuation: each is written on the monad's representation, or
restores its state around the computation whatever the answer. -/
instance : Prog.LawfulHost ReplayM where
  isolated_map f x := ext fun env s => by
    show Replay.run env s (Replay.isolated (f <$> x)) = Replay.run env s (f <$> Replay.isolated x)
    rw [run_map, run_isolated, run_isolated, run_map]
    rcases Replay.run env (initial env) x with ⟨r, s'⟩
    cases r <;> rfl
  framed_map f x := ext fun env s => by
    show Replay.run env s (Replay.framed (f <$> x)) = Replay.run env s (f <$> Replay.framed x)
    rw [run_map, run_framed, run_framed, run_map]
    rcases Replay.run env s x with ⟨r, s'⟩
    cases r <;> rfl
  withLocal_map f n bi t k := ext fun env s => by
    show Replay.run env s (Replay.withLocal n bi t fun v => f <$> k v) = Replay.run env s (f <$> Replay.withLocal n bi t k)
    rw [run_map, run_withLocal, run_withLocal, run_map]
    rcases Replay.run env (pushed s n bi t) (k (mkFVar (freshVar s))) with ⟨r, s'⟩
    cases r <;> rfl
  withRenamed_map f rs x := ext fun env s => by
    show Replay.run env s (Replay.withRenamed rs (f <$> x)) = Replay.run env s (f <$> Replay.withRenamed rs x)
    rw [run_map, run_withRenamed, run_withRenamed, run_map]
    rcases Replay.run env (renamed rs s) x with ⟨r, s'⟩
    cases r <;> rfl
  attempt_map f x := ext fun env s => by
    show Replay.run env s (tryCatch (some <$> f <$> x) fun _ => pure none) =
      Replay.run env s (Option.map f <$> tryCatch (some <$> x) fun _ => pure none)
    rw [run_tryCatch, run_map, run_map, run_map, run_tryCatch, run_map]
    rcases Replay.run env s x with ⟨r, s'⟩
    cases r <;> rfl
  guard_map f x := ext fun env s => by
    show Replay.run env s (tryCatch (.ok <$> f <$> x) fun e => do
        modify fun s => { s with logs.failures := appendOnce s.logs.failures #[e] }
        pure (.error e)) =
      Replay.run env s (Except.map f <$> tryCatch (.ok <$> x) fun e => do
        modify fun s => { s with logs.failures := appendOnce s.logs.failures #[e] }
        pure (.error e))
    rw [run_tryCatch, run_map, run_map, run_map, run_tryCatch, run_map]
    rcases Replay.run env s x with ⟨r, s'⟩
    cases r <;> rfl
  fail_bind e g := ext fun env s => by
    show Replay.run env s (Replay.fail e >>= g) = Replay.run env s (Replay.fail e)
    rw [run_bind, run_fail]
    rfl

/-- The views over syntax run in the pure host: the instances are all that
`Prog.run` asks. -/
example (c : ConstantInfo) (ctx : Ctx Prog) : ReplayM String :=
  Prog.run ((Views.mathViewWith c 80 #[] : RenderIn Prog String).run ctx)

end Imprimatur.Replay
