/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Imprimatur
import Testkit

/-!
# Unit tests of the extractor
-/

open Testkit Imprimatur Lean

namespace ExtractTest.Unit

/-- TeX escaping and docstrings. -/
def testTeX : TestM Unit := group "tex" do
  checkEq "extract/tex/escape" (TeX.escape "a_b#c%d&e{f}g$h~i^j\\k")
    "a\\_b\\#c\\%d\\&e\\{f\\}g\\$h\\textasciitilde{}i\\textasciicircum{}j\\textbackslash{}k"
  checkEq "extract/tex/unicode-kept" (TeX.escape "∀ α₁ → ℕ") "∀ α₁ → ℕ"
  checkEq "extract/markdown/code" (TeX.markdown "use `x_1` here") "use \\LeanCodeInline{x\\_1} here"
  checkEq "extract/markdown/bold-emph" (TeX.markdown "**b** and *e*") "\\textbf{b} and \\emph{e}"
  checkEq "extract/markdown/maths" (TeX.markdown "the maths $x_1^{2}$") "the maths $x_1^{2}$"
  checkEq "extract/markdown/unbalanced-maths" (TeX.markdown "a $x}$ b") "a \\$x\\}\\$ b"
  checkEq "extract/markdown/percent-in-maths" (TeX.markdown "$50%$") "\\$50\\%\\$"
  checkEq "extract/markdown/unclosed" (TeX.markdown "a `b and *c") "a `b and *c"
  check "extract/tex/balanced" (TeX.balanced "{a\\}b}" && !TeX.balanced "}{" && !TeX.balanced "{")

/-- The names of the bundle's table read back as they were written. -/
def testNames : TestM Unit := group "names" do
  let names : Array Name := #[`Nat.add, `x, .anonymous, Name.mkStr (Name.mkStr .anonymous "a.b") "c",
    Name.mkNum (Name.mkStr .anonymous "_private") 0, Name.mkStr .anonymous "1",
    Name.mkStr (Name.mkNum (Name.mkStr .anonymous "Foo") 12) "", `«term_+_»]
  check "extract/names/round-trip" (names.all fun n => nameOfString (nameToString n) == n)
    (toString (names.filter fun n => nameOfString (nameToString n) != n))
  checkEq "extract/names/plain" (nameToString `Nat.add) "Nat.add"
  checkEq "extract/names/numeric-component" (nameToString (Name.mkNum (Name.mkStr .anonymous "p") 3)) "p.3"
  checkEq "extract/names/escaped-digits" (nameToString (Name.mkStr .anonymous "3")) "«3»"

/-- Tokens of printed Lean. -/
def testTokens : TestM Unit := group "tokens" do
  let toks := Views.tokenize "  ∀ (x : Nat.succ 0), «weird name».y = \"s\\\"t\" ∧ h.1"
  checkEq "extract/tokens/line" toks #[.space 2, .sym "∀", .space 1, .sym "(", .ident "x", .space 1,
    .sym ":", .space 1, .ident "Nat.succ", .space 1, .num "0", .sym ")", .sym ",", .space 1,
    .ident "«weird name»", .sym ".", .ident "y", .space 1, .sym "=", .space 1, .str "\"s\\\"t\"",
    .space 1, .sym "∧", .space 1, .ident "h", .sym ".", .num "1"]
  checkEq "extract/tokens/subscripts-and-primes" (Views.tokenize "h₁' x!")
    #[.ident "h₁'", .space 1, .ident "x!"]
  -- What a variable keeps of its name under `latex_style categories := strict`.
  checkEq "extract/names/decorations" (#[`P, `D₁, `a', `x12', `σ₂₃].map Render.nameDecorations)
    #["", "_{1}", "'", "_{12}'", "_{23}"]
  checkEq "extract/names/strip" (Views.stripName #[`A, `A.B] `A.B.c) `c
  checkEq "extract/names/strip-not-self" (Views.stripName #[`A] `A) `A
  checkEq "extract/names/from-key" (toName "MyPaper.Results.theorem1_main") `MyPaper.Results.theorem1_main
  -- A component that is not an identifier is written `«…»`, as `Name.toString`
  -- writes it; a run of digits is a numeric component.
  checkEq "extract/names/from-key-escaped" (toName "Arxiv.«0805.3777».isMaxRank_three")
    (Name.mkStr (Name.mkStr (Name.mkStr .anonymous "Arxiv") "0805.3777") "isMaxRank_three")
  checkEq "extract/names/from-key-numeric" (toName "_private.A.0.B") (Name.mkStr (Name.mkNum `_private.A 0) "B")
  checkEq "extract/names/from-key-digits-escaped" (toName "ErdosProblems.«1000»") (Name.mkStr `ErdosProblems "1000")

/-- The JSON writer and requests. -/
def testJson : TestM Unit := group "json" do
  let j := Lean.Json.mkObj [("b", 1), ("a", .arr #[.str "x\"y", .bool true]), ("c", Lean.Json.mkObj [])]
  checkEq "extract/json/sorted" (renderJson j) "{\n  \"a\": [\"x\\\"y\", true],\n  \"b\": 1,\n  \"c\": {}\n}"
  checkEq "extract/json/macros" (macrosOf "\\LeanConst{a} \\LeanBound{b} \\LeanConst{c} \\\\")
    #["\\LeanBound", "\\LeanConst"]
  match parseRequests "{\"schema\": \"imprimatur-requests/1\", \"config\": {\"imports\": [\"A.B\"],
      \"strip_namespaces\": [\"A\"]}, \"requests\": {\"z\": {\"views\": [\"lean\"]}, \"a\": {\"views\": []}}}" with
  | .ok (s, rs) =>
    checkEq "extract/requests/imports" s.imports #[`A.B]
    checkEq "extract/requests/sorted" (rs.map (·.key)) #["a", "z"]
  | .error e => fail "extract/requests/imports" e
  checkError "extract/requests/schema" (parseRequests "{\"schema\": \"x\", \"requests\": {}}") "schema"

/-- A dependency's source file names its package (DESIGN §11). -/
def testSource : TestM Unit := group "source" do
  checkEq "extract/source/packaged-path"
    (packagedPath "/h/p/.lake/packages/mathlib/Mathlib/A/B.lean") (some ("mathlib", "Mathlib/A/B.lean"))
  checkEq "extract/source/unpackaged-path" (packagedPath "/h/p/Riemann/Statements.lean") none

/-- The prose layout and its parser on a listed conclusion
(docs/prose-items.md): the text, and the round trip. -/
def testLayout : TestM Unit := group "layout" do
  let pr : Layout.Prose (List Char) (List Char) := .statement
    { vars := [], hyps := [], concl := .conjuncts ["a".toList, "b".toList, "c".toList] true }
  checkEq "extract/layout/items-list" (Layout.proseLayout false pr)
    "\\LeanProse{\\begin{LeanItems}\\item[(1)] $a$, \\item[(2)] $b$ and \\item[(3)] $c$\\end{LeanItems}.}"
  checkEq "extract/layout/items-list-round-trip" (Layout.proseSentence (Layout.proseChars false pr)) (some pr)
  let inline : Layout.Prose (List Char) (List Char) := .statement
    { vars := [], hyps := [], concl := .conjuncts ["a".toList, "b".toList] false }
  checkEq "extract/layout/items-inline" (Layout.proseLayout false inline) "\\LeanProse{(1)~$a$ and (2)~$b$.}"
  -- `latex_style series_comma := on` (#231): a comma before the last of three
  -- or more, in each list a sentence has, and none between two.
  checkEq "extract/layout/series-comma-list" (Layout.proseLayout true pr)
    "\\LeanProse{\\begin{LeanItems}\\item[(1)] $a$, \\item[(2)] $b$, and \\item[(3)] $c$\\end{LeanItems}.}"
  checkEq "extract/layout/series-comma-two" (Layout.proseLayout true inline) (Layout.proseLayout false inline)
  let group (n t : String) : Layout.VarGroup (List Char) := { names := [n.toList], kind := .ofType t.toList }
  let hyp (l : Option String) (f : String) : Layout.Hyp (List Char) := { label := l.map (·.toList), formula := f.toList }
  let sentence (k : Nat) : Layout.Prose (List Char) (List Char) := .statement
    { vars := [group "x" "A", group "y" "B", { names := ["z".toList], kind := .type }].take k,
      hyps := [hyp none "p", hyp (some "h") "q", hyp none "r"].take k,
      concl := .conjuncts (["a".toList, "b".toList, "c".toList].take k) false }
  checkEq "extract/layout/series-comma-three" (Layout.proseLayout true (sentence 3))
    "\\LeanProse{Let $x \\in A$, $y \\in B$, and $z$ be a type. Assume $p$, \\LeanHyp{h} $q$, and $r$. Then (1)~$a$, (2)~$b$, and (3)~$c$.}"
  checkEq "extract/layout/series-comma-off" (Layout.proseLayout false (sentence 3))
    "\\LeanProse{Let $x \\in A$, $y \\in B$ and $z$ be a type. Assume $p$, \\LeanHyp{h} $q$ and $r$. Then (1)~$a$, (2)~$b$ and (3)~$c$.}"
  checkEq "extract/layout/series-comma-two-each" (Layout.proseLayout true (sentence 2)) (Layout.proseLayout false (sentence 2))
  checkEq "extract/layout/series-comma-round-trip"
    ([1, 2, 3].map fun k => [false, true].map fun series =>
      Layout.proseSentence (Layout.proseChars series (sentence k)) == some (sentence k))
    [[true, true], [true, true], [true, true]]

/-- All unit tests. -/
def tests : TestM Unit := do
  testLayout
  testTeX
  testNames
  testTokens
  testJson
  testSource

end ExtractTest.Unit
