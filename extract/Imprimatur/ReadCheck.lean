/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean

/-!
# The check mode of the term's readings

The gatherer and the renderer read what they need off the term
(`Imprimatur.Gather`, `Imprimatur.Typing`) and ask Lean only where the
reading is undecided. With `IMPRIMATUR_GATHER_DEBUG=1`, every reading is
also asked of Lean and the two compared; the counts, by kind, are the gate
of docs/verified-extraction.md (phases C and D): how many were decided
from the term, how many left to Lean, and how many decided against Lean,
which must be none.
-/

namespace Imprimatur.ReadCheck

/-- Whether readings are compared with Lean's. -/
initialize checkRef : IO.Ref Bool ← IO.mkRef false

/-- The counts by kind: decided from the term, left to Lean, decided
against Lean. -/
initialize statsRef : IO.Ref (Std.HashMap String (Nat × Nat × Nat)) ← IO.mkRef {}

/-- Whether readings are compared with Lean's. -/
def on : IO Bool := checkRef.get

/-- Turn the comparison on or off, and start the counts afresh. -/
def set (b : Bool) : IO Unit := do
  checkRef.set b
  statsRef.set {}

/-- Count a reading of `kind`: decided from the term or left to Lean, and,
when compared, whether it was decided against Lean, which is printed. -/
def note (kind : String) (decided : Bool) (against : Bool := false) (what : String := "") : IO Unit := do
  statsRef.modify fun m =>
    let (d, u, x) := m.getD kind (0, 0, 0)
    m.insert kind (if decided then (d + 1, u, x) else (d, u + 1, x)) |>
      fun m => if against then m.insert kind (let (d, u, x) := m.getD kind (0, 0, 0); (d, u, x + 1)) else m
  if against then IO.eprintln s!"read: {kind}: decided against Lean: {what}"

/-- The counts of one kind. -/
def stats (kind : String) : IO (Nat × Nat × Nat) := return (← statsRef.get).getD kind (0, 0, 0)

/-- Every kind's counts, as lines. -/
def summary : IO (Array String) := do
  let m ← statsRef.get
  let kinds := m.toArray.qsort (·.1 < ·.1)
  return kinds.map fun (k, d, u, x) =>
    s!"read: {k}: {d} decided from the term, {u} left to Lean, {x} decided against Lean"

end Imprimatur.ReadCheck
