/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Completion

/-!
# `imprimatur-complete`

    imprimatur-complete [--verbose] FILE

checks every formula and every block of what `imprimatur-export --completion FILE` wrote
(docs/completion.md), and exits with 1 when one does not pass. With `--verbose` it prints
what each of those says, and what Lean has.
-/

open Completion

/-- Entry point. -/
def main (args : List String) : IO UInt32 := do
  let verbose := args.contains "--verbose"
  let [file] := args.filter (· ≠ "--verbose") | IO.eprintln "usage: imprimatur-complete [--verbose] FILE"; return 2
  let ls ← match ← (IO.FS.lines file).toBaseIO with
    | .ok ls => pure ls
    | .error e => IO.eprintln s!"imprimatur-complete: cannot read {file}: {e}"; return 2
  let d ← match File.parse ls with
    | .ok d => pure d
    | .error n => IO.eprintln s!"imprimatur-complete: {file}:{n}: this line is not one that the extractor writes"; return 2
  let rows := d.instances
  let faults := d.faults rows
  unless faults.isEmpty do
    IO.eprintln s!"imprimatur-complete: the tables are not what the theorems ask: {", ".intercalate faults}"
    return 2
  let T := d.table rows
  let mut counts : List (String × Nat × Nat) := []
  for (ws, said) in d.items do
    let what := if ws.head? = some "F" then "formulas" else "blocks"
    let some (r, s) := d.item T ws
      | IO.eprintln s!"imprimatur-complete: {said}: this item cannot be read"; return 2
    let (n, m) := (counts.lookup what).getD (0, 0)
    counts := (what, n + 1, if r.ok then m + 1 else m) :: counts.filter (·.1 ≠ what)
    unless r.ok do
      IO.println s!"{said}: {r.verdict}"
      if verbose then
        for t in r.terms do IO.println s!"  the page: {d.show t}"
        IO.println s!"  Lean:     {d.show s}"
  for (what, n, m) in counts.reverse do IO.println s!"imprimatur-complete: {m} of {n} {what} pass"
  return if counts.all fun (_, n, m) => n = m then 0 else 1
