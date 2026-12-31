/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Completion
import Testkit

/-!
# Tests of the completion check

Run with `lake test` in this directory, after building the extractor and the fixture
`test/fixtures/Completion` (`scripts/test-all.sh --only completion` does all of it).
-/

open Testkit Completion

/-- The fixture's directory. -/
def fixture : System.FilePath := ".." / ".." / "test" / "fixtures" / "Completion"

/-- What the extractor writes of the fixture. -/
def exported : IO (Except String (Array String)) := do
  let file ← IO.FS.realPath "."
  let file := file / ".lake" / "pages.txt"
  let exe : System.FilePath := ".." / ".." / ".." / "extract" / ".lake" / "build" / "bin" / "imprimatur-export"
  let args := #["env", exe.toString, "--requests", "requests.json", "--completion", file.toString, "--base", "."]
  let out ← IO.Process.output { cmd := "lake", args, cwd := some fixture }
  if out.exitCode != 0 then return .error out.stderr
  return .ok (← IO.FS.lines file)

/-- An item without the links and tooltips of its TeX. -/
partial def plain (s : String) : String :=
  go s.toList ""
where
  go : List Char → String → String
    | [], out => out
    | cs@(c :: rest), out =>
      match ["\\LeanRef{", "\\LeanVar{"].find? fun p => p.toList.isPrefixOf cs with
      | some p => go ((cs.drop p.length).dropWhile (· != '}') |>.drop 1) out
      | none => go rest (out.push c)

/-- A line for each item: what it is, and what the check says. -/
def report (d : File) (T : Table) : String :=
  String.join (d.items.toList.map fun (ws, said) => match d.item T ws with
    | some (r, _) => s!"{if ws.head? == some "F" then "formula" else "block"} {plain said}: {r.verdict}\n"
    | none => s!"unreadable {said}\n")

/-- A term with the constant `a` replaced by `b`; but in a rule or a definition, whose
variables have the statement's own types, not in those. -/
def replace (a b : Nat) (types : Bool) : Term → Term
  | .const n => .const (if n = a then b else n)
  | .app f x => .app (replace a b true f) (replace a b true x)
  | .lam t e => .lam (replace a b true t) (replace a b true e)
  | .pi k t e => .pi k (if types || k != .plain then replace a b true t else t) (replace a b types e)
  | .proj s i e => .proj s i (replace a b true e)
  | .asc t e => .asc (replace a b true t) (replace a b true e)
  | t => t

/-- The constants of a term. -/
def constsOf : Term → List Nat → List Nat
  | .const n, acc => if acc.contains n then acc else acc ++ [n]
  | .app f x, acc | .lam f x, acc | .pi _ f x, acc | .asc f x, acc => constsOf x (constsOf f acc)
  | .proj _ _ e, acc => constsOf e acc
  | _, acc => acc

/-- Alter each statement that passes, one constant at a time, and leave the page: those
that still pass. The first number is of all that were altered. -/
def altered (d : File) (T : Table) : Nat × List String := Id.run do
  let mut n := 0
  let mut out := []
  let all := (d.consts.toList.map (·.1)).mergeSort
  for (ws, said) in d.items do
    let block := ws.head? == some "B"
    -- where the statement stands among the words
    let stated := 2
    let some i := (ws[stated]?).bind (·.toNat?) | continue
    let some s := d.terms[i]? | continue
    let some (r, _) := d.item T ws | continue
    unless r.ok do continue
    for (a, k) in (constsOf s []).zipIdx do
      let some b := (all.filter (· ≠ a))[(7 * k + 3 * i) % (all.length - 1)]? | continue
      let s' := replace a b (!block || ws[1]? == some "prose") s
      if s' == s then continue
      n := n + 1
      let d' := { d with terms := d.terms.push s' }
      if let some (r, _) := d'.item T (ws.set stated (toString d.terms.size)) then
        if r.ok then out := s!"{plain said}: {d.names.getD a ""} altered: {r.verdict}" :: out
  return (n, out.reverse)

/-- Entry point. -/
def main : IO UInt32 := runSuite do
  group "file" do
    checkEq "completion/file/bad-line" (match File.parse #["N 0 a", "T s", "T q 1"] with | .ok _ => 0 | .error n => n) 3
    let ls := #["N 0 a", "T s", "K 0 0 - 0"]
    match File.parse ls with
    | .error n => fail "completion/file/reads" s!"line {n}"
    | .ok d =>
      checkEq "completion/file/reads" (d.items.size, d.consts.size) (0, 1)
      check "completion/file/bad-item" (d.item (d.table []) ["F", "0", "7"]).isNone
    match File.parse #["N 0 a", "T v 0", "K 0 0 - 0"] with
    | .error n => fail "completion/file/faults" s!"line {n}"
    | .ok d => checkEq "completion/file/faults" (d.faults []) ["a"]
  group "document" do
    match ← exported with
    | .error e => fail "completion/document/exported" e
    | .ok ls => match File.parse ls with
      | .error n => fail "completion/document/exported" s!"line {n}: {ls[n - 1]?.getD ""}"
      | .ok d =>
        let rows := d.instances
        checkEq "completion/document/exported" (d.faults rows) []
        let T := d.table rows
        golden "completion/document/verdicts" ("golden" / "verdicts.txt") (report d T)
        let (n, still) := altered d T
        check "completion/document/altered-many" (n > 100) s!"{n}"
        golden "completion/document/altered" ("golden" / "altered.txt") (String.join (still.map (· ++ "\n")))
