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
  String.join (d.lines.map fun l => match d.says T l with
    | some (r, _) => s!"{if l.block then "block" else "formula"} {plain l.said}: {r.verdict}\n"
    | none => s!"unreadable {l.said}\n")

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
  for l in d.lines do
    -- where the statement stands among the words
    let stated := if l.block then 2 else 3
    let some i := (l.words[stated]?).bind (·.toNat?) | continue
    let some s := d.terms[i]? | continue
    let some (r, _) := d.says T l | continue
    unless r.ok do continue
    for (a, k) in (constsOf s []).zipIdx do
      let some b := (all.filter (· ≠ a))[(7 * k + 3 * i) % (all.length - 1)]? | continue
      let s' := replace a b (!l.block || l.words[1]? == some "prose") s
      if s' == s then continue
      n := n + 1
      let d' := { d with terms := d.terms.push s' }
      if let some (r, _) := d'.says T { l with words := l.words.set stated (toString d.terms.size) } then
        if r.ok then out := s!"{plain l.said}: {d.names.getD a ""} altered: {r.verdict}" :: out
  return (n, out.reverse)

/-- Leave out of each formula's text that passes one sign at a time, and leave the
statement: those that still pass. The first number is of all that were altered. -/
def shortened (d : File) (T : Table) : Nat × List String := Id.run do
  let mut n := 0
  let mut out := []
  for l in d.lines do
    if l.block then continue
    let some (r, _) := d.says T l | continue
    unless r.ok do continue
    let [src, tex] := l.said.splitOn " | " | continue
    let signs := (Imprimatur.Validate.tokenize tex).toList
    for i in List.range signs.length do
      let tex' := " ".intercalate (signs.eraseIdx i)
      n := n + 1
      if let some (r, _) := d.says T { l with said := s!"{src} | {tex'}" } then
        if r.ok then out := s!"{src}: {tex'}: {r.verdict}" :: out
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
      check "completion/file/bad-item" (d.ask (d.table []) { block := false, words := ["F", "0", "7"], said := "" }).isNone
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
        -- the texts are those of a bundle that has them, and not of one that has others
        let views := d.texts.foldl (fun m (src, _, text) => m.insert src text) ({} : Std.HashMap String String)
        let blocks := { d with items := d.items.filter fun (_, said) => d.texts.any fun (src, _) => src == (said.splitOn " | ").headD "" }
        checkEq "completion/document/bundle" (blocks.strays views) []
        checkEq "completion/document/bundle-other" (blocks.strays (views.insert "Pages.stuck/prose" "other")) ["Pages.stuck/prose"]
        -- the check of a view's text, of which the theorem is
        let text (src : String) := (views[src]?).getD ""
        check "completion/document/accepts" (d.accepts "Pages.stuck/prose" (text "Pages.stuck/prose"))
        check "completion/document/accepts-not" (!d.accepts "Pages.sub_then/prose" (text "Pages.sub_then/prose"))
        check "completion/document/accepts-other-text" (!d.accepts "Pages.stuck/prose" (text "Pages.half_int/prose"))
        check "completion/document/accepts-unknown" (!d.accepts "Pages.nothing/prose" "")
        -- a figure that says more than the file has: none of it is taken
        let more := { d with texts := d.texts.map fun ((src, kind, text) : String × String × String) =>
          (src, kind, if src == "Pages.Value/rules" then text.replace "\\end{mathpar}" "\\and\n  \\inferrule[More]\n    { }\n    {x}\n\\end{mathpar}" else text) }
        check "completion/document/more" <| more.lines.all fun l => !l.said.startsWith "Pages.Value/rules" || !l.block || l.text.isNone
        let (n, still) := shortened d T
        check "completion/document/shortened-many" (n > 100) s!"{n}"
        checkEq "completion/document/shortened" still []
        let (n, still) := altered d T
        check "completion/document/altered-many" (n > 100) s!"{n}"
        golden "completion/document/altered" ("golden" / "altered.txt") (String.join (still.map (· ++ "\n")))
