/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Imprimatur.Gather

/-!
# The names the views looked up

The renderer's context holds the environment as functions of a name
(`Imprimatur.Gather.Env`: a constant's declaration, a structure's fields,
whether a name is reducible) and the coercion functions (`Render.Ctx.coe`),
which the views consult in pure code. For a verifier that asks Lean nothing
(docs/verified-extraction.md, phase J), the export writes into the bundle
what those functions answered, for the names they were asked: this module
notes each name as it is looked up, so that the bundle holds the part of
the environment the views read, and no more.

A lookup is noted by a side effect of an otherwise pure function
(`noted`), compiled in place of the identity it is in the logic. If the
compiler dropped a note, the bundle would lack a constant the replay looks
up, the replay would differ from the export, and the verifier would refuse
the bundle: a note lost cannot make a bundle verify.
-/

namespace Imprimatur.Looked

open Lean

/-- The names looked up since the last `reset`. -/
initialize lookedRef : IO.Ref (Std.HashSet Name) ← IO.mkRef {}

/-- Forget the names looked up: an export is starting. -/
def reset : IO Unit := lookedRef.set {}

/-- The names looked up, sorted. -/
def names : IO (Array Name) := do
  return (← lookedRef.get).toArray.qsort (·.toString < ·.toString)

/-- Note a name. -/
def note (n : Name) : IO Unit := lookedRef.modify (·.insert n)

/-- `noted`, compiled: the name is noted, and the answer returned. -/
@[never_extract, noinline] unsafe def notedImpl {α : Type} (n : Name) (a : α) : α :=
  unsafeBaseIO do
    lookedRef.modify (·.insert n)
    pure a

/-- An answer about a name, the name noted as looked up. In the logic it is
the answer. -/
@[implemented_by notedImpl] def noted {α : Type} (_n : Name) (a : α) : α := a

/-- The environment's view, each lookup noted. -/
def env (e : Gather.Env) : Gather.Env :=
  { e with find? := fun n => noted n (e.find? n), fields := fun n => noted n (e.fields n),
           isStructure := fun n => noted n (e.isStructure n), reducible := fun n => noted n (e.reducible n) }

/-- The coercion functions, each lookup noted. -/
def coe (c : Name → Option (Nat × Nat)) : Name → Option (Nat × Nat) := fun n => noted n (c n)

end Imprimatur.Looked
