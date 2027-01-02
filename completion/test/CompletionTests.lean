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

/-- A line for each item: what it is, and what the check says. -/
def report (d : File) (T : Table) : String :=
  String.join (d.lines.map fun l => match d.says T l with
    | some (r, _) => s!"{if l.block then "block" else "formula"} {plain l.said}: {r.verdict}\n"
    | none => s!"unreadable {l.said}\n")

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
  group "fields" do
    -- the constructor 1 makes the structure 0, and takes one parameter
    let T : Table := { const := fun _ => none, ctor := fun c => if c = 1 then some (0, 1) else none, convs := [], nat := 90, string := 91 }
    let e : Term := .app (.app (.app (.const 1) (.const 2)) (.const 3)) (.const 4)
    checkEq "completion/fields/unfolds" (whnf T {} 10 (.proj 0 1 e) == .const 4) true
    checkEq "completion/fields/other-structure" (whnf T {} 10 (.proj 5 1 e) == .proj 5 1 e) true
    checkEq "completion/fields/apart" (apart T (.proj 0 0 (.free 7)) (.proj 0 1 (.free 7))) true
    checkEq "completion/fields/apart-variable" (apart T (.proj 0 0 (.free 7)) (.proj 5 0 (.free 8))) true
    checkEq "completion/fields/not-apart" (apart T (.proj 0 0 (.free 7)) (.proj 5 1 (.free 7))) false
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
        check "completion/document/accepts" (d.accepts "Pages.stuck/prose" "prose" (text "Pages.stuck/prose"))
        check "completion/document/accepts-not" (!d.accepts "Pages.sub_then/prose" "prose" (text "Pages.sub_then/prose"))
        check "completion/document/accepts-other-text" (!d.accepts "Pages.stuck/prose" "prose" (text "Pages.half_int/prose"))
        check "completion/document/accepts-unknown" (!d.accepts "Pages.nothing/prose" "prose" "")
        -- nothing is missing from what the extractor writes, whatever its verdict
        let base (src : String) := (((src.splitOn "/").getLastD "").splitOn "|").headD ""
        let uncovered (d : File) := (d.texts.toList.map fun (src, _, text) => (src, text)).filter fun (src, text) => !coversBy d.lines src (base src) text
        checkEq "completion/document/covers" ((uncovered d).map (·.1)) []
        -- a file that leaves out a statement, or a formula of one, is refused, though all that it has passes
        let less (keep : List String × String → Bool) := { d with items := d.items.filter keep }
        let blockOf (src : String) := fun ((ws, said) : List String × String) => ws.head? == some "B" && (said.splitOn " | ").headD "" == src
        let noBlock := less fun l => !blockOf "Pages.stuck/prose" l
        check "completion/document/no-block" (!noBlock.accepts "Pages.stuck/prose" "prose" (text "Pages.stuck/prose"))
        check "completion/document/no-block-rest-passes" <| noBlock.lines.all fun l => l.source != "Pages.stuck/prose" || noBlock.passes noBlock.tables l
        let noText := { noBlock with texts := noBlock.texts.filter (·.1 != "Pages.stuck/prose") }
        check "completion/document/no-text" (!noText.accepts "Pages.stuck/prose" "prose" (text "Pages.stuck/prose"))
        check "completion/document/no-rules" <| (uncovered (less fun l => !blockOf "Pages.Value/rules" l)).any (·.1 == "Pages.Value/rules")
        let formulas := (d.lines.filter fun l => !l.block && l.source == "Pages.stuck/prose").map (·.said)
        check "completion/document/no-formula-many" (formulas.length > 1)
        check "completion/document/no-formula" <| formulas.all fun f =>
          !(less fun (ws, said) => ws.head? != some "F" || said != f).accepts "Pages.stuck/prose" "prose" (text "Pages.stuck/prose")
        -- a text that does not come apart is not taken to show nothing
        check "completion/document/apart" ((shownBy "prose" "Let it be.").isNone && (shownBy "rules" "x").isNone && (shownBy "clauses" "x").isNone)
        -- a figure that says more than the file has: none of it is taken
        let more := { d with texts := d.texts.map fun ((src, kind, text) : String × String × String) =>
          (src, kind, if src == "Pages.Value/rules" then text.replace "\\end{mathpar}" "\\and\n  \\inferrule[More]\n    { }\n    {x}\n\\end{mathpar}" else text) }
        check "completion/document/more" <| more.lines.all fun l => !l.said.startsWith "Pages.Value/rules" || !l.block || l.text.isNone
        let (n, still) := shortened d T
        check "completion/document/shortened-many" (n > 100) s!"{n}"
        checkEq "completion/document/shortened" still []
        let (n, still) := altered d T
        check "completion/document/altered-many" (n > 100) s!"{n}"
        checkEq "completion/document/altered" still []
