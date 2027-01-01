/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Completion
import Lean.Data.Json

/-!
# `imprimatur-complete`

    imprimatur-complete [--verbose] [--alter] [--bundle BUNDLE] FILE

checks every formula and every block of what `imprimatur-export --completion FILE` wrote
(docs/completion.md), and exits with 1 when one does not pass. With `--verbose` it prints
what each of those says, and what Lean has. With `--bundle` the texts that are read must be
those of the bundle, which `imprimatur check` compares with the document. With `--alter` it
also says how many statements still pass when one constant of each is replaced by another.
-/

open Completion

/-- The text of each view of a bundle, by the key and the view. -/
def viewsOf (bundle : String) : Except String (Std.HashMap String String) := do
  let b ← Lean.Json.parse bundle
  let mut out := {}
  for (key, e) in (← (← b.getObjVal? "entries").getObj?).toList do
    for (view, text) in (← (← e.getObjVal? "views").getObj?).toList do
      out := out.insert s!"{key}/{view}" (← text.getStr?)
  return out

/-- Entry point. -/
def main (args : List String) : IO UInt32 := do
  let verbose := args.contains "--verbose"
  let alter := args.contains "--alter"
  let (bundle, args) : Option String × List String := match args.filter (fun a => a ≠ "--verbose" && a ≠ "--alter") with
    | "--bundle" :: b :: rest => (some b, rest)
    | [file, "--bundle", b] => (some b, [file])
    | rest => (none, rest)
  let [file] := args | IO.eprintln "usage: imprimatur-complete [--verbose] [--alter] [--bundle BUNDLE] FILE"; return 2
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
  if let some b := bundle then
    let views ← match ← (IO.FS.readFile b).toBaseIO with
      | .ok s => match viewsOf s with
        | .ok v => pure v
        | .error e => IO.eprintln s!"imprimatur-complete: {b}: {e}"; return 2
      | .error e => IO.eprintln s!"imprimatur-complete: cannot read {b}: {e}"; return 2
    let other := d.strays views
    unless other.isEmpty do
      IO.eprintln s!"imprimatur-complete: {file} is not of the bundle {b}: it reads other text in {", ".intercalate other}"
      return 2
    let left := d.unread views
    unless left.isEmpty do IO.println s!"imprimatur-complete: not read, of the bundle: {", ".intercalate left}"
  let T := d.table rows
  let mut counts : List (String × Nat × Nat) := []
  for l in d.lines do
    let what := if l.block then "blocks" else "formulas"
    let said := l.said
    let some (r, s) := d.says T l
      | IO.eprintln s!"imprimatur-complete: {said}: this item cannot be read"; return 2
    let (n, m) := (counts.lookup what).getD (0, 0)
    counts := (what, n + 1, if r.ok then m + 1 else m) :: counts.filter (·.1 ≠ what)
    unless r.ok do
      IO.println s!"{said}: {r.verdict}"
      if verbose then
        for t in r.terms do IO.println s!"  the page: {d.show t}"
        IO.println s!"  Lean:     {d.show s}"
  for (what, n, m) in counts.reverse do IO.println s!"imprimatur-complete: {m} of {n} {what} pass"
  if alter then
    let (n, still) := altered d T
    IO.println s!"imprimatur-complete: {still.length} of {n} altered statements pass"
    for s in still do IO.println s!"  {s}"
  return if counts.all fun (_, n, m) => n = m then 0 else 1
