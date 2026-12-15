/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Imprimatur

/-!
# Running syntax is a homomorphism

The views' computations as syntax (`Imprimatur.Prog`) run in any host
with cells (`Prog.run`). This module proves the run a homomorphism, for a
host whose scoped operations commute with `Functor.map` and whose failure
absorbs a continuation (`LawfulHost`): running a program bound to a
continuation is running the program then the continuation (`run_bind`),
and each method of `Host Prog` runs as the host's own method
(`run_isolated`, `run_withLocal`, `run_attempt`, ...), by `run_lift` and
`run_andThen`, inductions on the tree. The pure host's instances are in
`Model.ProgReplay`.
-/

namespace Imprimatur

open Lean Meta Render

namespace Prog

/-! ## `Prog` is a lawful monad -/

/-- A reader's bind, applied to its context. -/
@[simp] theorem readerT_bind_apply {ρ : Type} {m : Type → Type} [Monad m] {α β : Type} (x : ReaderT ρ m α)
    (k : α → ReaderT ρ m β) (c : ρ) : (x >>= k) c = x c >>= fun a => k a c := rfl

/-- Continuing an answer is the continuation on it. -/
@[simp] theorem andThen_done_left {α β : Type} (a : α) (k : α → Prog β) : andThen (.done a) k = k a := rfl

theorem andThen_done {α : Type} {n : Nat} (p : Tree α n) : andThen p (fun a => .done a) = p := by
  induction p with
  | done a => rfl
  | exit r ih => simp only [andThen, ih]
  | op q c ih => simp only [andThen, ih]
  | fail e => rfl
  | isolated b ih => simp only [andThen, ih]
  | framed b ih => simp only [andThen, ih]
  | withLocal x bi t b ih => simp only [andThen, ih]
  | withRenamed rs b ih => simp only [andThen, ih]
  | attempt b h ihb ihh => simp only [andThen, ihb, ihh]
  | guard b h ihb ihh => simp only [andThen, ihb, ihh]

theorem andThen_assoc {α β γ : Type} {n : Nat} (p : Tree α n) (k : α → Prog β) (h : β → Prog γ) :
    andThen (andThen p k) h = andThen p fun a => andThen (k a) h := by
  induction p with
  | done a => rfl
  | exit r ih => simp only [andThen, ih]
  | op q c ih => simp only [andThen, ih]
  | fail e => rfl
  | isolated b ih => simp only [andThen, ih]
  | framed b ih => simp only [andThen, ih]
  | withLocal x bi t b ih => simp only [andThen, ih]
  | withRenamed rs b ih => simp only [andThen, ih]
  | attempt b h' ihb ihh => simp only [andThen, ihb, ihh]
  | guard b h' ihb ihh => simp only [andThen, ihb, ihh]

instance : LawfulMonad Prog := LawfulMonad.mk'
  (id_map := fun x => andThen_done x)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun x k h => andThen_assoc x k h)


/-- The views elaborate over syntax: the host's instance is all they ask. -/
example (c : ConstantInfo) : RenderIn Prog String := Views.mathViewWith c 80 #[]

example (c : ConstantInfo) : RenderIn Prog String := Views.proseView c 80

example (cs : Array Name) : RenderIn Prog String := Views.rulesView cs


/-- A host whose scoped operations commute with `Functor.map`, and whose
failure absorbs it: the laws running syntax in it needs. Lean's host and
the pure host satisfy them; the pure host's instance is in
`Model.ProgReplay`. -/
class LawfulHost (m : Type → Type) [Monad m] [Host m] : Prop where
  /-- `isolated` commutes with `map`. -/
  isolated_map {α β : Type} (f : α → β) (x : m α) : Host.isolated (f <$> x) = f <$> Host.isolated x
  /-- `framed` commutes with `map`. -/
  framed_map {α β : Type} (f : α → β) (x : m α) : Host.framed (f <$> x) = f <$> Host.framed x
  /-- `withLocal` commutes with `map`. -/
  withLocal_map {α β : Type} (f : α → β) (x : Name) (bi : BinderInfo) (t : Expr) (k : Expr → m α) :
    Host.withLocal x bi t (fun v => f <$> k v) = f <$> Host.withLocal x bi t k
  /-- `withRenamed` commutes with `map`. -/
  withRenamed_map {α β : Type} (f : α → β) (rs : Array (FVarId × Name)) (x : m α) :
    Host.withRenamed rs (f <$> x) = f <$> Host.withRenamed rs x
  /-- `attempt` commutes with `map`. -/
  attempt_map {α β : Type} (f : α → β) (x : m α) : Host.attempt (f <$> x) = Option.map f <$> Host.attempt x
  /-- `guard` commutes with `map`. -/
  guard_map {α β : Type} (f : α → β) (x : m α) : Host.guard (f <$> x) = Except.map f <$> Host.guard x
  /-- Failure absorbs a continuation. -/
  fail_bind {α β : Type} (e : String) (g : α → m β) : (Host.fail e : m α) >>= g = Host.fail e

section

variable {m : Type → Type} [Monad m]

/-- What a program lifted one depth leaves: at depth 0, the answer as a
computation; further in, the continuation, lifted when it is run. -/
def Rest.lift : {n : Nat} → {α : Type} → Rest m n α → Rest m (n + 1) α
  | 0, α, a => (pure a : m α)
  | n + 1, α, c => (Rest.lift (n := n) <$> (c : m (Rest m n α)) : m (Rest m (n + 1) α))

@[simp] theorem Rest.lift_zero {α : Type} (a : α) : Rest.lift (m := m) (n := 0) a = (pure a : m α) := rfl

@[simp] theorem Rest.lift_succ {n : Nat} {α : Type} (c : Rest m (n + 1) α) :
    Rest.lift (m := m) (n := n + 1) c = (Rest.lift <$> (c : m (Rest m n α)) : m (Rest m (n + 1) α)) := rfl

/-- `Rest.lift` at depth 0, as a function. -/
theorem Rest.lift_zero_fun {α : Type} : (Rest.lift (m := m) (n := 0) : α → m α) = pure := rfl

/-- `Rest.lift` one scope in, as a function. -/
theorem Rest.lift_succ_fun {n : Nat} {α : Type} :
    (Rest.lift (m := m) (n := n + 1) : m (Rest m n α) → m (Rest m (n + 1) α)) = fun c => Rest.lift <$> c := rfl

end

section

variable {m : Type → Type} [Monad m] [Host m] [Cells m]

/-- A continuation's run, after what a program at a depth leaves: at depth 0
the continuation on the answer; further in, the computation that runs the
rest and then the continuation. -/
def Rest.bind {α β : Type} (k : α → Prog β) : {n : Nat} → Rest m n α → m (Rest m n β)
  | 0, a => run (k a)
  | n + 1, c => (pure ((c : m (Rest m n α)) >>= Rest.bind k) : m (m (Rest m n β)))

@[simp] theorem Rest.bind_zero {α β : Type} (k : α → Prog β) (a : α) :
    Rest.bind (m := m) k (n := 0) a = run (k a) := rfl

@[simp] theorem Rest.bind_succ {n : Nat} {α β : Type} (k : α → Prog β) (c : Rest m (n + 1) α) :
    Rest.bind (m := m) k (n := n + 1) c = (pure ((c : m (Rest m n α)) >>= Rest.bind k) : m (m (Rest m n β))) := rfl

/-- `Rest.bind` at depth 0, as a function. -/
theorem Rest.bind_zero_fun {α β : Type} (k : α → Prog β) :
    (Rest.bind (m := m) k (n := 0) : α → m β) = fun a => run (k a) := rfl

/-- `Rest.bind` one scope in, as a function. -/
theorem Rest.bind_succ_fun {n : Nat} {α β : Type} (k : α → Prog β) :
    (Rest.bind (m := m) k (n := n + 1) : m (Rest m n α) → m (m (Rest m n β))) =
      fun c => pure (c >>= Rest.bind k) := rfl

end

section

variable {m : Type → Type} [Monad m] [LawfulMonad m] [Host m] [LawfulHost m]

open LawfulHost

/-- Failure absorbs `map`. -/
theorem fail_map {α β : Type} (f : α → β) (e : String) : f <$> (Host.fail e : m α) = Host.fail e := by
  rw [← bind_pure_comp, fail_bind]

end

section

variable {m : Type → Type} [Monad m] [LawfulMonad m] [Host m] [LawfulHost m] [Cells m]

open LawfulHost

/-- Running a lifted program is running the program, its rest lifted. -/
theorem run_lift {α : Type} {n : Nat} (p : Tree α n) : run (m := m) (lift p) = Rest.lift <$> run p := by
  induction p with
  | done a => simp [lift]
  | exit r ih => simp [lift, ih]
  | op q c ih => simp [lift, ih, map_bind]
  | fail e => simp [lift, fail_map]
  | isolated b ih =>
    simp only [lift, run_isolated', ih, isolated_map, map_bind, bind_map_left, Rest.lift_succ]
  | framed b ih =>
    simp only [lift, run_framed', ih, framed_map, map_bind, bind_map_left, Rest.lift_succ]
  | withLocal x bi t b ih =>
    simp only [lift, run_withLocal', ih, withLocal_map, map_bind, bind_map_left, Rest.lift_succ]
  | withRenamed rs b ih =>
    simp only [lift, run_withRenamed', ih, withRenamed_map, map_bind, bind_map_left, Rest.lift_succ]
  | attempt b h ihb ihh =>
    simp only [lift, run_attempt', ihb, ihh, attempt_map, map_bind, bind_map_left]
    congr 1
    funext o
    cases o <;> simp
  | guard b h ihb ihh =>
    simp only [lift, run_guard', ihb, ihh, guard_map, map_bind, bind_map_left]
    congr 1
    funext o
    cases o <;> simp [Except.map]

/-- Running a program continued is running the program, then the
continuation after what it leaves. -/
theorem run_andThen {α β : Type} {n : Nat} (p : Tree α n) (k : α → Prog β) :
    run (m := m) (andThen p k) = run p >>= Rest.bind k := by
  induction p with
  | done a => simp [andThen]
  | exit r ih => simp [andThen, ih]
  | op q c ih => simp [andThen, ih]
  | fail e => simp [andThen, fail_bind]
  | isolated b ih =>
    simp only [andThen, run_isolated', ih, Rest.bind_succ_fun, bind_pure_comp, isolated_map, bind_map_left, bind_assoc]
  | framed b ih =>
    simp only [andThen, run_framed', ih, Rest.bind_succ_fun, bind_pure_comp, framed_map, bind_map_left, bind_assoc]
  | withLocal x bi t b ih =>
    simp only [andThen, run_withLocal', ih, Rest.bind_succ_fun, bind_pure_comp, withLocal_map, bind_map_left, bind_assoc]
  | withRenamed rs b ih =>
    simp only [andThen, run_withRenamed', ih, Rest.bind_succ_fun, bind_pure_comp, withRenamed_map, bind_map_left,
      bind_assoc]
  | attempt b h ihb ihh =>
    simp only [andThen, run_attempt', ihb, ihh, Rest.bind_succ_fun, bind_pure_comp, attempt_map, bind_map_left,
      bind_assoc]
    congr 1
    funext o
    cases o <;> simp
  | guard b h ihb ihh =>
    simp only [andThen, run_guard', ihb, ihh, Rest.bind_succ_fun, bind_pure_comp, guard_map, bind_map_left, bind_assoc]
    congr 1
    funext o
    cases o <;> simp [Except.map]

/-! ## A program runs as its host's methods -/

/-- Running a bind: the program, then the continuation on its answer. -/
theorem run_bind {α β : Type} (x : Prog α) (k : α → Prog β) :
    run (m := m) (x >>= k) = run x >>= fun a => run (k a) :=
  run_andThen x k

/-- Running a map. -/
theorem run_map {α β : Type} (f : α → β) (x : Prog α) : run (m := m) (f <$> x) = f <$> run x := by
  show run (andThen x fun a => .done (f a)) = _
  rw [run_andThen, Rest.bind_zero_fun]
  simp [bind_pure_comp]

theorem run_isolated {α : Type} (x : Prog α) : run (m := m) (Host.isolated x) = Host.isolated (run x) := by
  show run (.isolated (lift x)) = _
  simp [run_lift, isolated_map]

theorem run_framed {α : Type} (x : Prog α) : run (m := m) (Host.framed x) = Host.framed (run x) := by
  show run (.framed (lift x)) = _
  simp [run_lift, framed_map]

theorem run_withLocal {α : Type} (x : Name) (bi : BinderInfo) (t : Expr) (k : Expr → Prog α) :
    run (m := m) (Host.withLocal x bi t k) = Host.withLocal x bi t fun v => run (k v) := by
  show run (.withLocal x bi t fun v => lift (k v)) = _
  simp [run_lift, withLocal_map]

theorem run_withRenamed {α : Type} (rs : Array (FVarId × Name)) (x : Prog α) :
    run (m := m) (Host.withRenamed rs x) = Host.withRenamed rs (run x) := by
  show run (.withRenamed rs (lift x)) = _
  simp [run_lift, withRenamed_map]

theorem run_attempt {α : Type} (x : Prog α) : run (m := m) (Host.attempt x) = Host.attempt (run x) := by
  show run (.attempt (lift (some <$> x)) (.done none)) = _
  simp only [run_attempt', run_lift, run_map, attempt_map, bind_map_left, run_done]
  conv => rhs; rw [← bind_pure (Host.attempt (run x))]
  congr 1
  funext o
  cases o <;> simp

theorem run_guard {α : Type} (x : Prog α) : run (m := m) (Host.guard x) = Host.guard (run x) := by
  show run (.guard (lift (Except.ok <$> x)) fun e => .done (Except.error e)) = _
  simp only [run_guard', run_lift, run_map, guard_map, bind_map_left, run_done]
  conv => rhs; rw [← bind_pure (Host.guard (run x))]
  congr 1
  funext o
  cases o <;> simp [Except.map]

end

section

variable {m : Type → Type} [Monad m] [LawfulMonad m] [Host m] [Cells m]

theorem run_atomsCell : run (m := m) (Host.atomsCell : Prog _) = atomsCellAt <$> Cells.newAtoms := by
  show (Cells.newAtoms : m Nat) >>= (fun i => pure (atomsCellAt i)) = _
  exact bind_pure_comp _ _

theorem run_openedCell : run (m := m) (Host.openedCell : Prog _) = openedCellAt <$> Cells.newOpened := by
  show (Cells.newOpened : m Nat) >>= (fun i => pure (openedCellAt i)) = _
  exact bind_pure_comp _ _

theorem run_atomsCellAt_get (i : Nat) : run (m := m) (atomsCellAt i).get = Cells.getAtoms i := bind_pure _

theorem run_atomsCellAt_modify (i : Nat) (f : Array Atom → Array Atom) :
    run (m := m) ((atomsCellAt i).modify f) = Cells.modifyAtoms i f := bind_pure _

theorem run_openedCellAt_get (i : Nat) : run (m := m) (openedCellAt i).get = Cells.getOpened i := bind_pure _

theorem run_openedCellAt_modify (i : Nat) (f : Array (FVarId × Name × Expr) → Array (FVarId × Name × Expr)) :
    run (m := m) ((openedCellAt i).modify f) = Cells.modifyOpened i f := bind_pure _

theorem run_usedCell_get : run (m := m) usedCell.get = Cells.getUsed := bind_pure _

theorem run_usedCell_modify (f : Array String → Array String) :
    run (m := m) (usedCell.modify f) = Cells.modifyUsed f := bind_pure _

theorem run_problemsCell_get : run (m := m) problemsCell.get = Cells.getProblems := bind_pure _

theorem run_problemsCell_modify (f : Array String → Array String) :
    run (m := m) (problemsCell.modify f) = Cells.modifyProblems f := bind_pure _

/-- A question runs as the host's method: `run_ask`, with `Op.run`
unfolded. Stated for the judgements the views ask most, with the host's
instance on the left as the views' code has it; the other questions are
the same. -/
theorem run_isProp (t : Expr) : run (m := m) (Host.isProp t : Prog Bool) = Host.isProp t := bind_pure _

theorem run_inferType (e : Expr) : run (m := m) (Host.inferType e : Prog Expr) = Host.inferType e := bind_pure _

theorem run_defEqR (a b : Expr) : run (m := m) (Host.defEqR a b : Prog Bool) = Host.defEqR a b := bind_pure _

theorem run_print (strip : Array Name) (e : Expr) (explicit : Bool) (width : Nat) :
    run (m := m) (Host.print strip e explicit width : Prog String) = Host.print strip e explicit width := bind_pure _

theorem run_denote (rules : Array NotationRule) (atoms : Array Atom) (r : Validate.Reading) (τ : Option Expr) :
    run (m := m) (Host.denote rules atoms r τ : Prog _) = Host.denote rules atoms r τ := bind_pure _

theorem run_record (tex : String) (explicit : Nat) (verdict : String) (e e' : Expr) (den : Option Expr)
    (agreed : Bool) (skeleton : Option Expr) :
    run (m := m) (Host.record tex explicit verdict e e' den agreed skeleton : Prog _) =
      Host.record tex explicit verdict e e' den agreed skeleton := bind_pure _

end

end Prog

end Imprimatur
