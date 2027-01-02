/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Imprimatur
import Testkit

/-!
# Golden bundles and trust tests on the fixture projects

Each fixture under `test/fixtures/` is built with the current toolchain
(`scripts/test-all.sh` does this first). The test imports it at the `private`
level, exports a bundle for a fixed list of keys, and compares it with
`golden/<fixture>.bundle.json`. The toolchain in `producer.lean` is masked as `v4.x`, so
one golden file holds on every toolchain: this is the cross-toolchain
requirement (docs/TESTING.md, Layers), checked directly. Where Lean itself
elaborates a fixture differently on a toolchain, that toolchain has a golden
file of its own, `golden/<toolchain>/<fixture>.bundle.json`. The unmasked bundle is also
written to `out/`, for CI's cross-toolchain job.
-/

open Testkit Imprimatur Lean

namespace ExtractTest.Fixtures

/-- Where the fixtures are, relative to this test package. -/
def fixturesDir : System.FilePath := "../../test/fixtures"

/-- A fixture: its directory, root module, namespaces to strip, and keys. -/
structure Fixture where
  /-- Directory under `test/fixtures`. -/
  dir : String
  /-- Module to import. -/
  module : Name
  /-- Namespaces stripped in views. -/
  strip : Array Name
  /-- Keys to export. -/
  keys : Array String
  /-- Views to ask for. -/
  views : Array String := #["lean", "meta"]
  /-- What the document refers to: hypotheses by name, for prose labels. -/
  document : DocumentInfo := {}
  deriving Inhabited

/-- The fixtures and the keys exported from each. -/
def fixtures : Array Fixture := #[
  { dir := "Basic", module := `Basic, strip := #[`Basic],
    keys := #["Basic.Pair", "Basic.Pair.swap", "Basic.Pair.fst", "Basic.add_comm'", "Basic.Even",
      "Basic.Even.step", "Basic.oracle", "Basic.uses_oracle", "Basic.unfinished", "Basic.my_fun'",
      "Basic.long_statement", "Basic.secret", "Basic.instInhabitedPair", "Basic.em'",
      "topLevel", "no_doc", "Basic.no_such_thing",
      "Basic.Wrap.leaf", "Basic.Wrap"] },
  { dir := "ModuleSys", module := `ModuleSys, strip := #[`ModuleSys],
    keys := #["ModuleSys.pub_thm", "ModuleSys.honest", "ModuleSys.via_all", "ModuleSys.plain_user"] },
  { dir := "Manifests", module := `Manifests, strip := #[`Cat],
    keys := #["Cat.main", "Cat.classical", "Cat.IsEven"] },
  { dir := "Notation", module := `Notation, strip := #[`Notation],
    keys := #["Notation.arith", "Notation.casts", "Notation.logic", "Notation.sets", "Notation.order", "Notation.number",
      "Notation.binders", "Notation.project", "Notation.triple", "Notation.long", "Notation.joins", "Notation.typed",
      "Notation.binderRules", "Notation.witnesses", "Notation.hypsOnly", "Notation.bare",
      "Notation.letIn", "Notation.haveIn", "Notation.existsProof"],
    views := #["math", "prose", "math:named", "math:binders", "prose|items=list"],
    document := { hypRefs := #[("Notation.project", "hd")] } },
  { dir := "MathlibPack", module := `MathlibPack, strip := #[`MathlibPack],
    keys := #["MathlibPack.types", "MathlibPack.functions", "MathlibPack.arithmetic", "MathlibPack.cards",
      "MathlibPack.predicates", "MathlibPack.sets", "MathlibPack.sums", "MathlibPack.limits",
      "MathlibPack.graphs", "MathlibPack.polynomials", "MathlibPack.instances", "MathlibPack.dependent"],
    views := #["math", "prose"] },
  { dir := "Statements", module := `Statements, strip := #[`Statements],
    keys := #["Statements.named", "Statements.bounded", "Statements.withInstance"],
    views := #["math", "prose", "math|unfold=", "prose|unfold=", "math|forall=", "math|forall=|unfold="] },
  { dir := "Semantics", module := `Semantics, strip := #[`Stlc],
    keys := #["Stlc.HasType", "Stlc.Step", "Typing and evaluation", "Stlc.Tm", "Stlc.Ty",
      "Lookup and size", "Types and terms", "Prod", "Stlc.Claim", "Stlc.Run", "Run", "Stlc.Tree",
      "stepProd", "stepTeX", "stepAtoms", "stepGrammar", "stepGrammar_eq",
      "Stlc.size", "Stlc.step_app", "Preservation", "Stlc.size_pos"],
    views := #["rules", "rules|include=beta,app_right", "rules|exclude=beta", "grammar",
      "math|rule=", "math|forall=", "math|def=", "math|names=full", "fixture.rulelist",
      "clauses", "clauses|types=", "clauses|types=size", "clauses|include=lam,app",
      "clauses|exclude=var,unit", "grammar|display", "grammar|display|exclude=len",
      "grammar|exclude=unit"] },
  { dir := "Patterns", module := `Patterns, strip := #[`Patterns],
    keys := #["Patterns.three", "Patterns.nested", "Patterns.side", "Patterns.safeHead",
      "Patterns.konst", "Patterns.ident", "Patterns.several", "Patterns.Tagged", "Patterns.Side"],
    views := #["math|def=", "lean|source"] },
  { dir := "Trust", module := `Trust, strip := #[`Trust],
    keys := #["Trust.double_even", "Trust.double_even_renamed", "Trust.pairMap_fst",
      "Trust.pairMap_fst_renamed",
      "Trust.halve_le", "Trust.direct_sorry", "Trust.uses_direct_sorry", "Trust.deep_sorry",
      "Trust.uses_custom_axiom", "Trust.uses_standard_axioms", "Trust.collatz_stmt",
      "Trust.uses_hyp", "Trust.Hyp"] }]

/-- Mask the toolchain version in a bundle's text. -/
def maskToolchain (bundle : String) : String :=
  "\n".intercalate ((bundle.splitOn "\n").map fun l =>
    if l.trimAscii.toString.startsWith "\"lean\": \"v4." then "    \"lean\": \"v4.x\"," else l)

/-- A fixture's environment, imported at the `private` level. -/
unsafe def fixtureEnv (f : Fixture) : IO Environment := do
  let dir := fixturesDir / f.dir
  let lib := dir / ".lake" / "build" / "lib" / "lean"
  unless ← lib.pathExists do
    throw (IO.userError s!"{dir} is not built; run scripts/test-all.sh, or lake build in it")
  initSearchPath (← findSysroot) [lib]
  try Compat.importPrivate #[f.module] catch e =>
    throw (IO.userError s!"cannot import {f.module} from {dir}: {e}\n\
      Rebuild the fixtures with the current toolchain (scripts/test-all.sh does).")

/-- Export a fixture's bundle in-process. -/
unsafe def exportFixture (f : Fixture) (used : Option (IO.Ref (Array String)) := none)
    (document : DocumentInfo := f.document) : IO ExportResult := do
  let dir := fixturesDir / f.dir
  let env ← fixtureEnv f
  let settings : Settings := { imports := #[f.module], stripNamespaces := f.strip, document }
  let reqs := f.keys.map fun k => { key := k, views := f.views }
  Record.reset
  let (entries, warnings) ← exportEntries env dir settings reqs (used := used)
  return { bundle := ← renderBundle entries none, entries := entries.size, warnings }

/-- A bundle's entry for a key, as JSON. -/
def entry? (bundle : String) (key : String) : Option Json :=
  match Json.parse bundle with
  | .ok j => (j.getObjVal? "entries" >>= (·.getObjVal? key)).toOption
  | .error _ => none

/-- The axioms of an entry. -/
def axioms (bundle key : String) : Array String :=
  match (entry? bundle key).bind (fun e => (e.getObjValAs? (Array String) "axioms").toOption) with
  | some a => a
  | none => #["(missing)"]

/-- The `sorry` flag of an entry. -/
def usesSorry (bundle key : String) : Option Bool :=
  (entry? bundle key).bind (·.getObjValAs? Bool "sorry" |>.toOption)

/-- A field of an entry, as a string. -/
def field (bundle key f : String) : Option String :=
  (entry? bundle key).bind (·.getObjValAs? String f |>.toOption)

/-- Run `lake` in a fixture, failing loudly. The toolchain is inherited (CI
sets `ELAN_TOOLCHAIN`). -/
def lakeIn (dir : System.FilePath) (args : Array String) : IO Unit := do
  let out ← IO.Process.output { cmd := "lake", args, cwd := dir }
  if out.exitCode != 0 then
    throw (IO.userError s!"lake {args} in {dir} failed:\n{out.stdout}{out.stderr}")

/-- The `Trust` fixture's drift case (DESIGN §7.7, §10.3): `Trust.Hyp` is
weakened to `True` by a build option. The statement of `Trust.uses_hyp`
reads the same, so `sigHash` stays; its meaning changed, so `stmtHash` must
change. The fixture is left in its default (strong) state. -/
unsafe def driftTest : TestM Unit := group "drift" do
  let dir := fixturesDir / "Trust"
  let f := (fixtures.find? (·.dir == "Trust")).get!
  let f := { f with keys := #["Trust.uses_hyp"] }
  lakeIn dir #["build", "-q", "-R", "-Kweak=1"]
  let weak ← exportFixture f
  lakeIn dir #["build", "-q", "-R"]
  let strong ← exportFixture f
  let get (b : String) (k : String) := (field b "Trust.uses_hyp" k).getD "?"
  check "extract/trust/weakened-hypothesis-drifts"
    (get weak.bundle "stmtHash" != get strong.bundle "stmtHash")
    s!"stmtHash is {get weak.bundle "stmtHash"} for both variants"
  checkEq "extract/trust/weakened-hypothesis-same-signature"
    (get weak.bundle "sigHash") (get strong.bundle "sigHash")

/-- Comparator challenges (DESIGN §10.5): a challenge's statement is
rendered from its own module, imported on its own. -/
unsafe def challengeTest : TestM Unit := group "challenges" do
  let f := (fixtures.find? (·.dir == "Manifests")).get!
  let main ← exportFixture f
  let challenges : Array (String × Name) :=
    #[("Cat.main", `ComparatorChallenges.Main), ("Cat.classical", `ComparatorChallenges.Main)]
  let s : Settings := { imports := #[f.module], stripNamespaces := f.strip, challenges }
  let reqs : Array Request := #[{ key := "Cat.main@challenge", views := #["lean"] },
    { key := "Cat.classical@challenge", views := #[] }, { key := "Cat.unknown@challenge", views := #[] }]
  let (entries, warnings) ← exportChallenges (fixturesDir / f.dir) s reqs
  let ch ← renderBundle entries none
  checkEq "extract/manifests/challenge-keys" (entries.map (·.1)) #["Cat.main@challenge", "Cat.classical@challenge"]
  checkEq "extract/manifests/unknown-challenge" warnings
    #["Cat.unknown@challenge: no comparator manifest names Cat.unknown"]
  -- The challenge states what the solution proves: the same statement hash.
  checkEq "extract/manifests/challenge-statement-matches"
    (field ch "Cat.main@challenge" "stmtHash") (field main.bundle "Cat.main" "stmtHash")
  checkEq "extract/manifests/challenge-is-sorry" (usesSorry ch "Cat.main@challenge") (some true)
  checkEq "extract/manifests/solution-is-proved" (usesSorry main.bundle "Cat.main") (some false)

/-- The untrusted members of an entry's cone, as `name: reason, …`. -/
def untrustedOf (bundle key : String) : Array String :=
  match (entry? bundle key).bind (·.getObjVal? "cone" |>.toOption) with
  | some c =>
    let names := (c.getObjValAs? (Array String) "untrusted").toOption.getD #[]
    names.map fun n =>
      let rs := ((c.getObjVal? "reasons" >>= (·.getObjValAs? (Array String) n)).toOption).getD #[]
      s!"{n}: {", ".intercalate rs.toList}"
  | none => #["(no cone)"]

/-- The views that index the document (`Views/Index.lean`), on the
`Semantics` fixture: a document of two grammars, a theorem and the three
indexes, with the indexes asked for first. They are rendered last, so they
see every other block. -/
unsafe def indexTest : TestM Unit := group "index" do
  let f := (fixtures.find? (·.dir == "Semantics")).get!
  let dir := fixturesDir / f.dir
  let lib := dir / ".lake" / "build" / "lib" / "lean"
  initSearchPath (← findSysroot) [lib]
  let env ← Compat.importPrivate #[f.module]
  let blk (key view : String) (order : Nat) (label : Option String := none) : DocBlock :=
    { key, env := "leanblock", view, label, order }
  let document : DocumentInfo := { blocks := #[
    blk "Conventions" "conventions" 0, blk "Vocabulary" "vocabulary" 1,
    blk "Stlc.Ty" "grammar" 2 (some "gram:Ty"), blk "Stlc.Tm" "grammar" 3 (some "gram:Tm"),
    blk "Stlc.size_pos" "prose" 4 (some "thm:Stlc.size_pos"),
    blk "Provenance" "provenance" 5, blk "Notation" "vocabulary|scope=project" 6,
    blk "Stlc.IsValue" "rules" 7 (some "fig:values"), blk "Stlc.step_app" "prose" 8,
    blk "Untyped" "vocabulary|scope=project|types=false" 9,
    blk "Stlc.HasType" "rules" 10 (some "fig:typing")] }
  let settings : Settings := { imports := #[f.module], stripNamespaces := f.strip, document }
  let reqs : Array Request := #[
    { key := "Conventions", views := #["conventions"] }, { key := "Vocabulary", views := #["vocabulary"] },
    { key := "Provenance", views := #["provenance"] },
    { key := "Notation", views := #["vocabulary|scope=project"] },
    { key := "Untyped", views := #["vocabulary|scope=project|types=false"] },
    { key := "Stlc.Ty", views := #["grammar"] }, { key := "Stlc.Tm", views := #["grammar"] },
    { key := "Stlc.size_pos", views := #["prose"] },
    { key := "Stlc.IsValue", views := #["rules"] }, { key := "Stlc.step_app", views := #["prose"] },
    { key := "Stlc.HasType", views := #["rules"] }]
  let (entries, warnings) ← exportEntries env dir settings reqs
  checkEq "extract/index/no-warnings" warnings #[]
  let bundle ← renderBundle entries none
  let view (k v : String) : String :=
    ((entry? bundle k).bind fun e => (e.getObjVal? "views" >>= (·.getObjValAs? String v)).toOption).getD ""
  let conv := view "Conventions" "conventions"
  let vocab := view "Vocabulary" "vocabulary"
  let prov := view "Provenance" "provenance"
  -- The grammars' categories, where they are shown, in document order.
  check "extract/index/conventions-shown"
    ((conv.splitOn "\\pageref{gram:Ty}").length > 1 && (conv.splitOn "\\pageref{gram:Tm}").length > 1) conv
  check "extract/index/conventions-order"
    ((conv.splitOn "gram:Ty")[0]!.length < (conv.splitOn "gram:Tm")[0]!.length) conv
  check "extract/index/provenance-theorem"
    ((prov.splitOn "Thm.~\\ref{thm:Stlc.size_pos}").length > 1) prov
  check "extract/index/vocabulary-library-only" ((vocab.splitOn "Stlc").length == 1) vocab
  -- Each constant's first row is the target of the links from its symbols
  -- and records its type, which is also a column (docs/constant-types.md);
  -- the rows' own formulas do not link.
  let own := view "Notation" "vocabulary|scope=project"
  check "extract/index/vocabulary-anchor"
    ((own.splitOn "\\LeanIndexRow{Tm.app}{").length == 2 && (own.splitOn "\\LeanRef").length == 1) own
  check "extract/index/vocabulary-types" ((own.splitOn "& \\LeanCode{").length > 1) own
  -- A notation that is more than its constant applied to variables
  -- (`lookup Γ i = some t`, an equation, listed under `lookup`) shows its
  -- own signature, under the key its links carry (`lookup/hash`), at the
  -- constant's row; and its links carry that key.
  -- A type the notation writes as one word is named by it in a tooltip's
  -- text, with Lean's name in brackets: on a variable, and in a row's type.
  check "extract/index/type-word"
    ((own.splitOn "\\LeanIndexRow{HasType}{Context (Ctx) → Tm → Ty → Prop}").length == 2) own
  check "extract/index/vocabulary-signature"
    ((own.splitOn "\\LeanRuleType{lookup/").length == 2 &&
      (own.splitOn "}{Context (Ctx) → Nat → Ty → Prop}").length == 2 &&
      (own.splitOn "\\LeanIndexRow{lookup}{").length == 2) own
  let typing := view "Stlc.HasType" "rules"
  check "extract/notation/variable-type-word"
    ((typing.splitOn "\\LeanVar{Context (Ctx)}{\\Gamma}").length > 1) typing
  check "extract/index/link-key-of-equation"
    ((typing.splitOn "\\LeanRef{lookup/").length > 1 && (typing.splitOn "\\LeanRef{Eq").length == 1) typing
  let untyped := view "Untyped" "vocabulary|scope=project|types=false"
  check "extract/index/vocabulary-no-types"
    ((untyped.splitOn "\\texttt{Tm.\\allowbreak app}").length == 2 && (untyped.splitOn "\\LeanCode{").length == 1) untyped
  -- `scope=project`: the project's notation, under the project, and not the
  -- category types the table of conventions lists.
  check "extract/index/vocabulary-project"
    ((own.splitOn "\\textit{Semantics}").length == 2 && (own.splitOn "\\textit{Lean}").length == 1 &&
      (own.splitOn "\\texttt{Tm.\\allowbreak app}").length > 1 && (own.splitOn "\\texttt{Ty}").length == 1) own
  -- A metavariable convention hides `IsValue e₂`, but not what it says
  -- (#77): the prose binds the variable in the predicate, and the table of
  -- conventions lists the metavariable, pointing to where values are shown.
  let stepApp := view "Stlc.step_app" "prose"
  check "extract/index/convention-binds"
    ((stepApp.splitOn "\\LeanVar{Tm}{\\val_{2}} \\in \\LeanRef{IsValue}{\\mathit{Val}}").length > 1) stepApp
  check "extract/index/convention-row" ((conv.splitOn "$\\val$ & $\\mathit{Val}$").length > 1) conv
  check "extract/index/convention-shown" ((conv.splitOn "\\pageref{fig:values}").length > 1) conv
  golden "extract/index/golden" ("golden" / "Index.tex")
    (s!"% conventions\n{conv}% vocabulary\n{vocab}% provenance\n{prov}")

/-- `latex_style series_comma` (#231), on the `Categories` fixture: the setting
reaches the prose view from the notation module, its default leaves the
sentence as it was, and the formulas read back either way. -/
unsafe def seriesCommaTest : TestM Unit := group "series-comma" do
  let dir := fixturesDir / "Categories"
  initSearchPath (← findSysroot) [dir / ".lake" / "build" / "lib" / "lean"]
  let prose (m : Name) : IO (String × Array String) := do
    let env ← Compat.importPrivate #[m]
    let settings : Settings := { imports := #[m], stripNamespaces := #[`Cats] }
    let (entries, _) ← exportEntries env dir settings #[{ key := "Cats.three", views := #["prose"] }]
    let e := entry? (← renderBundle entries none) "Cats.three"
    return ((e.bind fun e => (e.getObjVal? "views" >>= (·.getObjValAs? String "prose")).toOption).getD "",
      (e.bind fun e => (e.getObjVal? "validation" >>= (·.getObjValAs? (Array String) "prose")).toOption).getD #["none"])
  let count (s sep : String) : Nat := (s.splitOn sep).length - 1
  let (on, onProblems) ← prose `Categories.Series
  check "extract/categories/series-comma-on" (count on "$, and " == 3 && count on "$ and " == 0) on
  checkEq "extract/categories/series-comma-reads" onProblems #[]
  let (off, _) ← prose `Categories.Overline
  check "extract/categories/series-comma-default" (count off "$, and " == 0 && count off "$ and " == 3) off

/-- `latex_style categories := strict`, on the `Categories` fixture. Its two
notation modules give `Prog` the metavariable $P$, and `Rep` either its own
($\overline{P}$, in `Strict`) or $P$ too (`Clash`). The style is the project's,
so each is imported on its own. -/
unsafe def categoriesTest : TestM Unit := group "categories" do
  let dir := fixturesDir / "Categories"
  let lib := dir / ".lake" / "build" / "lib" / "lean"
  initSearchPath (← findSysroot) [lib]
  let run (m : Name) : IO String := do
    let env ← Compat.importPrivate #[m]
    let settings : Settings := { imports := #[m], stripNamespaces := #[`Cats] }
    let reqs := #["Cats.lower_eq", "Cats.symm"].map fun k => { key := k, views := #["math"] }
    let reqs := reqs.push { key := "Cats.two", views := #["math"] }
    let reqs := reqs.push { key := "Cats.one", views := #["math"] }
    let (entries, _) ← exportEntries env dir settings reqs
    renderBundle entries none
  let math (b k : String) : String :=
    ((entry? b k).bind fun e => (e.getObjVal? "views" >>= (·.getObjValAs? String "math")).toOption).getD ""
  let problems (b k : String) : Array String :=
    ((entry? b k).bind fun e =>
      (e.getObjVal? "validation" >>= (·.getObjValAs? (Array String) "math")).toOption).getD #[]
  let strict ← run `Categories.Strict
  -- `q : Prog` and `r : Rep` are written with their types' metavariables.
  let m := math strict "Cats.lower_eq"
  check "extract/categories/strict-renames"
    (m == "\\LeanMath{\\LeanRef{lower}{\\mathsf{lower}(}\\LeanVar{Prog}{P}) = \\LeanVar{Rep}{\\overline{P}} \\implies \\LeanRef{lower}{\\mathsf{lower}(}\\LeanVar{Prog}{P}) = \\LeanVar{Rep}{\\overline{P}}}") m
  checkEq "extract/categories/strict-clean" (problems strict "Cats.lower_eq") #[]
  -- `a b : Prog` are both $P$: an error, not a warning.
  check "extract/categories/strict-print-alike"
    ((problems strict "Cats.symm").any (·.startsWith "category: variables a and b both print as $P$"))
    (toString (problems strict "Cats.symm"))
  -- A list the project's cons rules write, `\{prog(1); prog(2)\}`, whose
  -- tail is a one-element list written as its element (`List.cons h List.nil
  -- => "#h"`), reads back through that rule, a coercion whose pattern has a
  -- fixed part.
  let m := math strict "Cats.two"
  check "extract/categories/list-rule"
    ((m.splitOn "{\\{}\\LeanRef{Prog.mk}{\\mathsf{prog}(}1); \\LeanRef{Prog.mk}{\\mathsf{prog}(}2)").length > 1) m
  checkEq "extract/categories/list-rule-reads" (problems strict "Cats.two") #[]
  let m := math strict "Cats.one"
  check "extract/categories/singleton-as-element"
    (m == "\\LeanMath{\\LeanMathConst{one} \\mathrel{:=} \\LeanRef{Prog.mk}{\\mathsf{prog}(}1)}") m
  checkEq "extract/categories/singleton-reads" (problems strict "Cats.one") #[]
  let clash ← run `Categories.Clash
  check "extract/categories/unique-letter"
    ((problems clash "Cats.lower_eq").any (·.startsWith "category: the metavariable $P$ stands for Cats.Prog, Cats.Rep"))
    (toString (problems clash "Cats.lower_eq"))
  -- A grammar's lists of a category (`latex_style grammar_lists`): under
  -- strict categories the elements take the category's letter; the second
  -- list is primed; the binder `n` has the first index letter, so the
  -- indexes are `m` and `k`.
  let gram (m : Name) : IO String := do
    let env ← Compat.importPrivate #[m]
    let settings : Settings := { imports := #[m], stripNamespaces := #[`Cats] }
    let (entries, _) ← exportEntries env dir settings #[{ key := "Cats.Bundle", views := #["grammar"] }]
    renderBundle entries none
  let grammar (b : String) : String :=
    ((entry? b "Cats.Bundle").bind fun e => (e.getObjVal? "views" >>= (·.getObjValAs? String "grammar")).toOption).getD ""
  let gproblems (b : String) : Array String :=
    ((entry? b "Cats.Bundle").bind fun e =>
      (e.getObjVal? "validation" >>= (·.getObjValAs? (Array String) "grammar")).toOption).getD #[]
  let strictG ← gram `Categories.Strict
  check "extract/categories/grammar-lists-strict"
    (((grammar strictG).splitOn "\\LeanVar{List Prog}{P_{1}, \\dots, P_{m}} \\LeanRef{Bundle.mk}{\\mid} \\LeanVar{List Rep}{\\overline{P}'_{1}, \\dots, \\overline{P}'_{k}}").length == 2)
    (grammar strictG)
  checkEq "extract/categories/grammar-lists-clean" (gproblems strictG) #[]
  let overline ← gram `Categories.Overline
  check "extract/categories/grammar-lists-overline"
    (((grammar overline).splitOn "\\LeanVar{List Prog}{\\overline{P}} \\LeanRef{Bundle.mk}{\\mid} \\LeanVar{List Rep}{\\overline{\\overline{P}'}}").length == 2)
    (grammar overline)
  let names ← gram `Categories.Clash
  check "extract/categories/grammar-lists-names"
    (((grammar names).splitOn "\\LeanVar{List Prog}{\\mathit{progs}} \\LeanRef{Bundle.mk}{\\mid} \\LeanVar{List Rep}{\\mathit{reps}}").length == 2)
    (grammar names)

/-- A sentence that is not plain is reported, on the `Categories` fixture:
`Dollar` writes `lower` with a dollar in the template, so the `prose` view's
sentence does not come apart into its formulas, and the extractor reports it
as not validated (DESIGN §18.4); `Strict`'s sentence is plain and clean. -/
unsafe def plainTest : TestM Unit := group "plain" do
  let dir := fixturesDir / "Categories"
  let lib := dir / ".lake" / "build" / "lib" / "lean"
  initSearchPath (← findSysroot) [lib]
  let run (m : Name) : IO String := do
    let env ← Compat.importPrivate #[m]
    let settings : Settings := { imports := #[m], stripNamespaces := #[`Cats] }
    let reqs := #[{ key := "Cats.lower_eq", views := #["prose", "math"] }]
    let (entries, _) ← exportEntries env dir settings reqs
    renderBundle entries none
  let problems (b k v : String) : Array String :=
    ((entry? b k).bind fun e =>
      (e.getObjVal? "validation" >>= (·.getObjValAs? (Array String) v)).toOption).getD #[]
  let dollar ← run `Categories.Dollar
  check "extract/plain/dollar-reported"
    ((problems dollar "Cats.lower_eq" "prose").any (·.startsWith "not plain: $\\text{\\$}\\mathsf{lower}(q)\\text{\\$} = r$ holds a dollar"))
    (toString (problems dollar "Cats.lower_eq" "prose"))
  -- The check is the sentence's: a `math` block is one formula, in dollars
  -- of its own, and is read back whole.
  check "extract/plain/dollar-sentence-only"
    (!(problems dollar "Cats.lower_eq" "math").any (·.startsWith "not plain"))
    (toString (problems dollar "Cats.lower_eq" "math"))
  let strict ← run `Categories.Strict
  checkEq "extract/plain/clean" (problems strict "Cats.lower_eq" "prose") #[]

/-- The golden file of a fixture on this toolchain: its own where there is
one (`golden/v4.37.1/`), and otherwise the one every toolchain shares. -/
def goldenPath (dir : String) : IO System.FilePath := do
  let file := s!"{dir}.bundle.json"
  let own : System.FilePath := "golden" / Imprimatur.leanVersion / file
  return if ← own.pathExists then own else "golden" / file

/-- The golden bundle of one fixture, and the checks on it. -/
unsafe def goldenTest (f : Fixture) : TestM Unit := do
  IO.FS.createDirAll "out"
  let used ← IO.mkRef #[]
  -- What the gatherer and the renderer read off the term is compared with
  -- Lean's answers throughout (`Imprimatur.ReadCheck`): none may differ,
  -- and the number left to Lean is the gate's measure
  -- (docs/verified-extraction.md, phases C and D).
  ReadCheck.set true
  let r ← exportFixture f used
  for l in ← ReadCheck.summary do IO.println s!"  {f.dir}: {l}"
  let stats ← ReadCheck.statsRef.get
  check "extract/read/no-disagreement" (stats.toArray.all fun (_, _, _, x) => x == 0)
    s!"{f.dir}: {(stats.toArray.filter fun (_, _, _, x) => x != 0).map (·.1)} decided against Lean"
  ReadCheck.set false
  IO.FS.writeFile ("out" / s!"{f.dir}.bundle.json") r.bundle
  golden s!"extract/golden/{f.dir}" (← goldenPath f.dir) (maskToolchain r.bundle)
  match f.dir with
  | "Basic" =>
    checkEq "extract/keys/unknown-is-warning" r.warnings
      #["Basic.no_such_thing: no declaration or group with this name"]
    checkEq "extract/trust/custom-axiom" (axioms r.bundle "Basic.uses_oracle") #["Basic.oracle"]
    checkEq "extract/trust/classical-axioms" (axioms r.bundle "Basic.em'")
      #["Classical.choice", "Quot.sound", "propext"]
    -- A cycle: the type's axioms include what its constructor's type depends
    -- on, and asking the constructor first (the keys' order) changes nothing.
    checkEq "extract/trust/cycle-axioms" (axioms r.bundle "Basic.Wrap") #["Classical.choice"]
    checkEq "extract/trust/axioms-order" (axioms r.bundle "Basic.Wrap.leaf") #["Classical.choice"]
    checkEq "extract/trust/direct-sorry" (usesSorry r.bundle "Basic.unfinished") (some true)
    checkEq "extract/trust/no-sorry" (usesSorry r.bundle "Basic.add_comm'") (some false)
  | "ModuleSys" =>
    -- Only the private level shows the `sorry` in `pub_thm`'s private helper.
    checkEq "extract/modules/private-sorry-seen" (usesSorry r.bundle "ModuleSys.pub_thm") (some true)
    checkEq "extract/modules/sorry-through-import-all" (usesSorry r.bundle "ModuleSys.via_all") (some true)
    checkEq "extract/modules/honest" (axioms r.bundle "ModuleSys.honest") #[]
  | "MathlibPack" =>
    -- The sorts the packs state agree with Lean's types of their constants,
    -- as the stubs declare them (docs/notation-types.md).
    checkEq "extract/packs/sorts-agree" r.warnings #[]
    -- M4: every rule of the `mathlib` pack has a golden use.
    let usedRules ← used.get
    let unused := Packs.mathlib.filter fun r => !usedRules.contains s!"{r.origin}: {r.template}"
    checkEq "extract/notation/every-mathlib-rule-used" (unused.map (·.template)) #[]
  | "Notation" =>
    -- M4: every rule of the other packs has a golden use; but not the
    -- `informath` packs, generated from a lexicon and screened when the packs
    -- are assembled (`Entry.packRules`), not chosen rule by rule.
    let usedRules ← used.get
    let unused := (Packs.all.toArray.filter (fun p => p.1 != "mathlib" && !p.1.startsWith "informath")
        |>.flatMap (·.2)).filter fun r =>
      !usedRules.contains s!"{r.origin}: {r.template}"
    checkEq "extract/notation/every-pack-rule-used" (unused.map (·.template)) #[]
    -- Prose labels a hypothesis only where the paper refers to it.
    let one ← exportFixture { f with keys := #["Notation.project"], views := #["prose"] }
      (document := { hypRefs := #[("Notation.project", "hd")] })
    let prose := ((entry? one.bundle "Notation.project").bind fun e =>
      (e.getObjVal? "views" >>= (·.getObjValAs? String "prose")).toOption).getD ""
    check "extract/prose/hyp-referred-labelled" ((prose.splitOn "\\LeanHyp{hd}").length > 1) prose
    check "extract/prose/hyp-unreferred-unlabelled" ((prose.splitOn "\\LeanHyp{hr}").length == 1) prose
    -- `break`: the joins break the line before an operator.
    let joins := ((entry? r.bundle "Notation.joins").bind fun e =>
      (e.getObjVal? "views" >>= (·.getObjValAs? String "math")).toOption).getD ""
    check "extract/notation/break-before-operator"
      ((joins.splitOn "\\LeanBreak \\LeanRef{join}{\\sqcup}").length > 1) joins
    -- A symbol a hole's braces cut (`\sum_{#k}`) is wrapped before the brace;
    -- a binder's rule has a signature of its own, so its key carries the
    -- hash, where the rule over the function alone is the constant's.
    let binders := ((entry? r.bundle "Notation.binderRules").bind fun e =>
      (e.getObjVal? "views" >>= (·.getObjValAs? String "math:binders")).toOption).getD ""
    check "extract/notation/link-before-subscript"
      ((binders.splitOn "\\LeanRef{bigsum/6d727d}{\\sum}_{\\LeanVar{Nat}{k}}").length > 1 &&
        (binders.splitOn "\\LeanRef{bigsum}{\\sum} \\LeanVar{Nat → Nat}{f}").length > 1) binders
    -- A variable's name carries its type (docs/variable-types.md).
    check "extract/notation/variable-types"
      ((binders.splitOn "\\LeanVar{Nat → Nat}{f}").length > 1 && (binders.splitOn "\\LeanVar{Prop}{p}").length > 1) binders
    checkEq "extract/notation/no-render-errors"
      (f.keys.filter fun k => ((entry? r.bundle k).bind (·.getObjVal? "errors" |>.toOption)).isSome) #[]
    -- `prose|items=list`: a conjunction's parts in a `LeanItems` list, with
    -- the labels the sentence numbers them by, read back clean; the
    -- sentence itself is as before (docs/prose-items.md).
    let view (k v : String) : String :=
      ((entry? r.bundle k).bind fun e => (e.getObjVal? "views" >>= (·.getObjValAs? String v)).toOption).getD ""
    let problems (k v : String) : Array String :=
      ((entry? r.bundle k).bind fun e =>
        (e.getObjVal? "validation" >>= (·.getObjValAs? (Array String) v)).toOption).getD #[]
    let listed := view "Notation.typed" "prose|items=list"
    check "extract/prose/items-list"
      ((listed.splitOn "Then \\begin{LeanItems}\\item[(1)] $").length == 2 &&
        (listed.splitOn "$ and \\item[(2)] $").length == 2 &&
        (listed.splitOn "$\\end{LeanItems}.}").length == 2 && (listed.splitOn "(1)~").length == 1) listed
    check "extract/prose/items-inline"
      (((view "Notation.typed" "prose").splitOn "Then (1)~$").length == 2) (view "Notation.typed" "prose")
    check "extract/prose/items-list-exists"
      (((view "Notation.witnesses" "prose|items=list").splitOn " such that \\begin{LeanItems}\\item[(1)] $").length == 2)
      (view "Notation.witnesses" "prose|items=list")
    checkEq "extract/prose/items-list-validated"
      (problems "Notation.typed" "prose|items=list" ++ problems "Notation.witnesses" "prose|items=list") #[]
  | "Semantics" =>
    -- Displays (`latex_display`): definitions as `lhs ≜ rhs` rows, types as
    -- grammar rows, with their descriptions as slots.
    let view (k v : String) : String :=
      ((entry? r.bundle k).bind fun e => (e.getObjVal? "views" >>= (·.getObjValAs? String v)).toOption).getD ""
    let clauses := view "Lookup and size" "clauses"
    check "extract/display/clauses"
      -- `lookup` by one equation, `size` by four.
      ((clauses.splitOn "\\LeanClause").length == 6 && (clauses.splitOn "\\deq").length == 6 &&
        (clauses.splitOn "\\leanslot{Stlc.lookup}").length == 2 &&
        (clauses.splitOn "\\leanslot{Stlc.size}").length == 2) clauses
    check "extract/display/clauses-one-definition"
      (((view "Stlc.size" "clauses").splitOn "\\deq").length == 5) (view "Stlc.size" "clauses")
    -- `types=`: every definition's signature row, `f(x) ∈ T` with its
    -- binders' types as the text; `types=size`: only that definition's.
    -- `include=` and `exclude=` select equations by the constants of their
    -- left-hand sides: `size`'s `lam` and `app` cases, or all but `var` and `unit`.
    let incl := view "Lookup and size" "clauses|include=lam,app"
    check "extract/display/clauses-include"
      ((incl.splitOn "\\LeanClause").length == 3 && (incl.splitOn "\\leanslot{Stlc.size}").length == 2 &&
        (incl.splitOn "\\leanslot{Stlc.lookup}").length == 1) incl
    let excl := view "Lookup and size" "clauses|exclude=var,unit"
    check "extract/display/clauses-exclude"
      ((excl.splitOn "\\LeanClause").length == 4 && (excl.splitOn "\\leanslot{Stlc.lookup}").length == 2) excl
    let typed := view "Lookup and size" "clauses|types="
    check "extract/display/clauses-types"
      ((typed.splitOn "\\LeanClause").length == 8 && (typed.splitOn "}{for $").length == 3 &&
        (typed.splitOn "\\in \\mathbb{N}").length >= 2) typed
    let typedOne := view "Lookup and size" "clauses|types=size"
    check "extract/display/clauses-types-named"
      ((typedOne.splitOn "\\LeanClause").length == 7 && (typedOne.splitOn "}{for $").length == 2) typedOne
    let grammar := view "Types and terms" "grammar|display"
    check "extract/display/grammar"
      ((grammar.splitOn "\\LeanCategory{\\LeanVar{Ty}{\\tau} \\in").length == 2 &&
        (grammar.splitOn "\\LeanCategory{\\LeanVar{Tm}{e} \\in").length == 2 &&
        (grammar.splitOn "\\leanslot{Stlc.Tm.app}").length == 2) grammar
    check "extract/display/title-names-declaration"
      (((view "Prod" "grammar|display").splitOn "\\LeanCategory{\\LeanVar{Ty}{\\tau} \\in").length == 2)
      (view "Prod" "grammar|display")
    check "extract/grammar/structure-header-notation"
      (((view "Stlc.Claim" "grammar").splitOn "\\LeanStructure{\\LeanRef{Claim}{\\mathit{Claim}}}").length == 2)
      (view "Stlc.Claim" "grammar")
    -- A field's type names the earlier fields plainly (`Fin len`), not as a
    -- projection of `self`.
    -- A grammar's category letter carries its type (docs/variable-types.md).
    check "extract/grammar/category-tooltip"
      (((view "Stlc.Ty" "grammar").splitOn "\\LeanProduction{\\LeanVar{Ty}{\\tau}}").length == 2)
      (view "Stlc.Ty" "grammar")
    check "extract/grammar/structure-fields-named"
      (let g := view "Stlc.Run" "grammar"
       (g.splitOn "self").length == 1 && (g.splitOn "\\LeanField{step}{").length == 2 &&
         (g.splitOn "\\,\\LeanVar{Nat}{len} \\to").length == 2)
      (view "Stlc.Run" "grammar")
    -- `include=` and `exclude=` on a grammar or display: a field or a
    -- constructor left out, by its last name.
    check "extract/display/exclude-field"
      (let d := view "Run" "grammar|display|exclude=len"
       (d.splitOn "\\LeanEntry{\\mathit{len}").length == 1 && (d.splitOn "\\LeanEntry{\\mathit{step}").length == 2)
      (view "Run" "grammar|display|exclude=len")
    -- Quoting the validator's objects (docs/quoting.md): the rule's
    -- production, the formula's TeX and atoms, as the `clauses` view shows
    -- the definitions made from them; the fixture's theorems check the values.
    check "extract/quote/production"
      (((view "stepProd" "clauses").splitOn "\\text{``\\textbackslash{}longrightarrow''}").length == 2 &&
        ((view "stepProd" "clauses").splitOn "\\text{``Stlc.Tm''}").length == 3)
      (view "stepProd" "clauses")
    check "extract/quote/tex"
      (((view "stepTeX" "clauses").splitOn "LeanVar").length == 3) (view "stepTeX" "clauses")
    check "extract/quote/atoms"
      (((view "stepAtoms" "clauses").splitOn "\\text{``Stlc.Tm''}").length == 3) (view "stepAtoms" "clauses")
    -- A constructor's list of a category is written as its elements with
    -- dots (`latex_style grammar_lists`), read back as one leaf; here the
    -- categories are loose and the names raw, so the binder's name is the base.
    check "extract/grammar/list-of-category"
      (let g := view "Stlc.Tree" "grammar"
       (g.splitOn "\\LeanRef{Tree.node}{[}\\LeanVar{List Tree}{kids_{1}, \\dots, kids_{n}}\\LeanRef{Tree.node}{]}").length == 2)
      (view "Stlc.Tree" "grammar")
    check "extract/grammar/exclude-constructor"
      (let g := view "Stlc.Tm" "grammar|exclude=unit"
       (g.splitOn "Stlc.Tm.unit").length == 1 && (g.splitOn "Stlc.Tm.app").length == 2)
      (view "Stlc.Tm" "grammar|exclude=unit")
    check "extract/display/structure-fields-named"
      (let d := view "Run" "grammar|display"
       (d.splitOn "self").length == 1 && (d.splitOn "\\LeanEntry{\\mathit{step} : ").length == 2 &&
         (d.splitOn "\\,\\LeanVar{Nat}{len} \\to").length == 2)
      (view "Run" "grammar|display")
    -- A structure is a record, `T ≜ { f : A, g : B }`, and no list of alternatives:
    -- commas between its fields, and one brace, after the last that is shown.
    check "extract/display/structure-record"
      (let d := view "Run" "grammar|display"
       (d.splitOn "\\LeanRecord{").length == 2 && (d.splitOn "\\LeanCategory{").length == 1 &&
         (d.splitOn "\\;\\}}{").length == 2 && (d.splitOn ",}{").length == (d.splitOn "\\LeanEntry{").length - 1)
      (view "Run" "grammar|display")
    check "extract/display/structure-record-excluded"
      (let d := view "Run" "grammar|display|exclude=len"
       (d.splitOn "\\;\\}}{").length == 2 && (d.splitOn "\\LeanEntry{").length == 2 && (d.splitOn ",}{").length == 1)
      (view "Run" "grammar|display|exclude=len")
    check "extract/display/inductive-not-record"
      ((grammar.splitOn "\\LeanRecord{").length == 1) grammar
    -- Each display was read back and found clean: a verdict, the empty list.
    checkEq "extract/display/validated"
      (#["Lookup and size", "Types and terms"].filter fun k =>
        !(((entry? r.bundle k).bind (·.getObjVal? "validation" |>.toOption)).map fun v =>
          (v.getObj?.toOption.map fun kvs => kvs.toArray.all fun (_, ps) => ps == Json.arr #[]).getD false).getD false)
      #[]
  | "Patterns" =>
    -- `latex_style variable_types := off`: no variable carries its type.
    check "extract/notation/variable-types-off" ((r.bundle.splitOn "\\LeanVar").length == 1) ""
    -- A constant applied only to implicit arguments is no misread (`id`): the
    -- view was read back, and its verdict is the empty list.
    checkEq "extract/validate/implicit-only-application"
      ((entry? r.bundle "Patterns.ident").bind (·.getObjVal? "validation" |>.toOption) |>.map (·.compress))
      (some "{\"math|def=\":[]}")
    -- Variables nothing uses are all `_`: where they are of several types
    -- (`_ :: _ :: _`), each reads as a hole, and the formula is no misread.
    checkEq "extract/validate/several-unused-variables"
      ((entry? r.bundle "Patterns.several").bind (·.getObjVal? "validation" |>.toOption) |>.map (·.compress))
      (some "{\"math|def=\":[]}")
    -- The lean view heads a class with `class`, not with the kind Lean stores it as.
    let view (k v : String) : String :=
      ((entry? r.bundle k).bind fun e => (e.getObjVal? "views" >>= (·.getObjValAs? String v)).toOption).getD ""
    check "extract/lean/class"
      ((view "Patterns.Tagged" "lean").startsWith "\\LeanCode{%\n\\LeanKeyword{class} ") (view "Patterns.Tagged" "lean")
    check "extract/lean/class-inductive"
      ((view "Patterns.Side" "lean").startsWith "\\LeanCode{%\n\\LeanKeyword{class inductive} ") (view "Patterns.Side" "lean")
    -- The `lean|source` view is the declaration as its file has it: the
    -- body is there, and the documentation comment is not.
    let src := view "Patterns.konst" "lean|source"
    check "extract/lean/source-body"
      (src.startsWith "\\LeanCode{%\n\\LeanKeyword{def} " && (src.splitOn ":=").length > 1) src
    check "extract/lean/source-no-doc" ((src.splitOn "/--").length == 1) src
    check "extract/lean/source-comment"
      ((src.splitOn "\\LeanComment{two functions, \"--\" and all}\\LeanNewline").length == 2) src
  | "Trust" =>
    checkEq "extract/trust/same-hash-renamed-binder"
      (field r.bundle "Trust.double_even" "stmtHash") (field r.bundle "Trust.double_even_renamed" "stmtHash")
    checkEq "extract/trust/same-hash-renamed-universes"
      (field r.bundle "Trust.pairMap_fst" "stmtHash") (field r.bundle "Trust.pairMap_fst_renamed" "stmtHash")
    check "extract/trust/different-sig-renamed"
      (field r.bundle "Trust.double_even" "sigHash" != field r.bundle "Trust.double_even_renamed" "sigHash")
    checkEq "extract/trust/cone-sorry" (untrustedOf r.bundle "Trust.deep_sorry") #["Trust.Level3: sorry"]
    checkEq "extract/trust/cone-partial" (untrustedOf r.bundle "Trust.collatz_stmt") #["Trust.collatz: partial"]
    checkEq "extract/trust/cone-clean" (untrustedOf r.bundle "Trust.double_even") #[]
    checkEq "extract/trust/sorry-in-proof-chain" (usesSorry r.bundle "Trust.uses_direct_sorry") (some true)
    checkEq "extract/trust/sorry-in-statement" (usesSorry r.bundle "Trust.deep_sorry") (some true)
    checkEq "extract/trust/custom-axiom-trust" (axioms r.bundle "Trust.uses_custom_axiom")
      #["Trust.custom_axiom"]
  | _ => pure ()

/-- The signatures of binder notations (docs/notation-types.md), on the
`Notation` fixture's `binders` variant: the index shows a binder's rule
with its body's binder a function of the bound variable, under the key its
links carry. -/
unsafe def signatureTest : TestM Unit := group "signature" do
  let f := (fixtures.find? (·.dir == "Notation")).get!
  let dir := fixturesDir / f.dir
  let lib := dir / ".lake" / "build" / "lib" / "lean"
  initSearchPath (← findSysroot) [lib]
  let env ← Compat.importPrivate #[f.module]
  let document : DocumentInfo := { blocks := #[
    { key := "Index", env := "leanblock", view := "vocabulary|scope=all|packs=true", order := 0 },
    { key := "Notation.binderRules", env := "leanblock", view := "math:binders", order := 1 }] }
  let settings : Settings := { imports := #[f.module], stripNamespaces := f.strip, document }
  let reqs : Array Request := #[
    { key := "Index", views := #["vocabulary|scope=all|packs=true"] },
    { key := "Notation.binderRules", views := #["math:binders"] }]
  let (entries, _) ← exportEntries env dir settings reqs
  let bundle ← renderBundle entries none
  let index := ((entry? bundle "Index").bind fun e =>
    (e.getObjVal? "views" >>= (·.getObjValAs? String "vocabulary|scope=all|packs=true")).toOption).getD ""
  -- The index lists the packs, so a pack rule's symbols link to its row.
  let binders := ((entry? bundle "Notation.binderRules").bind fun e =>
    (e.getObjVal? "views" >>= (·.getObjValAs? String "math:binders")).toOption).getD ""
  check "extract/index/pack-links"
    ((binders.splitOn "\\LeanRef{Eq}{=}").length > 1 && (index.splitOn "\\LeanIndexRow{Eq}{").length == 2) binders
  check "extract/index/binder-signature"
    ((index.splitOn "\\LeanRuleType{bigsum/6d727d}{(Nat → Nat) → Nat}").length == 2) index
  check "extract/index/binder-signature-open"
    ((index.splitOn "\\LeanRuleType{Exists/ce8559}{\\{α : Sort u\\} → (α → Prop) → Prop}").length == 2) index

/-- A rule's signature against a match (docs/notation-types.md, property
1), on the `Notation` fixture's `double n` (`double : Nat → Nat`): a match
at the right types passes, a variable at another type is reported, and so
is a result of another type. -/
unsafe def signatureCheckTest : TestM Unit := group "signature-check" do
  let f := (fixtures.find? (·.dir == "Notation")).get!
  let dir := fixturesDir / f.dir
  let lib := dir / ".lake" / "build" / "lib" / "lean"
  initSearchPath (← findSysroot) [lib]
  let env ← Compat.importPrivate #[f.module]
  let some r := (projectRules env).find? fun r => r.pat.head == `Notation.double && r.variant.isNone
    | check "extract/signature/rule-found" false "no rule for Notation.double"
  let run {α : Type} (x : MetaM α) : IO α := do
    let (a, _) ← (x.run' {} {}).toIO { fileName := "<signature>", fileMap := default } { env }
    return a
  let (ok, wrongVar, wrongResult) ← run do
    let two := mkNatLit 2
    let e ← Lean.Meta.mkAppM `Notation.double #[two]
    let ok ← r.pat.signatureMismatch #[(`n, two)] e
    let wrongVar ← r.pat.signatureMismatch #[(`n, mkConst ``Bool.true)] e
    let wrongResult ← r.pat.signatureMismatch #[(`n, two)] (mkConst ``Bool.true)
    return (ok, wrongVar, wrongResult)
  checkEq "extract/signature/match-holds" ok none
  check "extract/signature/variable-mismatch"
    ((wrongVar.getD "").startsWith "n is true : Bool, where the signature has Nat") (wrongVar.getD "none")
  check "extract/signature/result-mismatch"
    ((wrongResult.getD "").startsWith "the result is of type Bool, where the signature has Nat") (wrongResult.getD "none")

/-- The audit (`Imprimatur.Audit`, docs/verified-extraction.md, phase B)
judges again what the Notation fixture's bundle records, and finds it as
recorded; the bundle survives the file round trip; and a record tampered
with, or a statement that is not the constant's, is reported. -/
unsafe def auditTest : TestM Unit := do
  let some f := fixtures.find? (·.dir == "Notation") | fail "extract/audit" "no Notation fixture"
  let r ← exportFixture f
  let env ← fixtureEnv f
  let b ← match Bundle.parse r.bundle with
    | .ok b => pure b
    | .error e => fail "extract/audit/parse" e; return
  checkEq "extract/audit/round-trip" (Bundle.render b) r.bundle
  check "extract/audit/terms-recorded" (b.terms.size > 100) (toString b.terms.size)
  let rules ← Audit.rulesFor env ({} : Settings).notationPacks
  let rep ← Audit.run env b (rules := rules)
  checkEq "extract/audit/agrees" rep.problems #[]
  check "extract/audit/statements" (rep.statements ≥ 10) (toString rep.statements)
  check "extract/audit/judged" (rep.judged ≥ 20) s!"{rep.judged} of {rep.recorded}"
  -- A formula is recorded as validated exactly when its one well-typed
  -- reading's denotation is recorded, and as agreeing; the fixture's
  -- `logic` theorem has formulas not validated (a gap), recorded as not.
  let records := b.entries.flatMap fun (k, e) => e.statement.formulas.flatMap fun (v, fs) =>
    fs.map fun f => (k, v, f)
  check "extract/audit/validated-iff-agrees"
    (records.all fun (_, _, f) => (f.verdict == "validated") == (f.denotation.isSome && f.agrees))
  check "extract/audit/not-validated-recorded"
    (records.any fun (_, _, f) => f.verdict == "not validated" && f.denotation.isSome && !f.agrees)
  -- Tampered: the first agreeing record says it does not agree.
  let flipOne (fs : Array Formula) (done : Bool) : Array Formula × Bool := Id.run do
    let mut done := done
    let mut out := #[]
    for f in fs do
      if !done && f.agrees then
        out := out.push { f with agrees := false }
        done := true
      else out := out.push f
    return (out, done)
  let flip (e : Entry (Image TeX) Verdict) (done : Bool) : Entry (Image TeX) Verdict × Bool := Id.run do
    let mut done := done
    let mut views := #[]
    for (v, fs) in e.statement.formulas do
      let (fs', d) := flipOne fs done
      done := d
      views := views.push (v, fs')
    return ({ e with statement := { e.statement with formulas := views } }, done)
  let (entries, _) := b.entries.foldl (fun (acc, done) (k, e) =>
    let (e', done') := flip e done
    (acc.push (k, e'), done')) (#[], false)
  let rep' ← Audit.run env { b with entries } (rules := rules)
  check "extract/audit/tampered-record" (rep'.problems.size ≥ 1 &&
    rep'.problems.all fun p => (p.splitOn "definitionally equal").length > 1 || (p.splitOn "recorded as validated").length > 1)
    (toString rep'.problems)
  -- Tampered: an entry's statement is another entry's.
  let stmts := b.entries.filterMap fun (_, e) => e.statement.stmt
  let swapped := b.entries.map fun (k, e) =>
    if e.statement.stmt == stmts[0]? then (k, { e with statement := { e.statement with stmt := stmts[1]? } })
    else (k, e)
  let rep'' ← Audit.run env { b with entries := swapped } (rules := rules)
  check "extract/audit/tampered-statement" (rep''.problems.size ≥ 1 &&
    rep''.problems.all fun p => (p.splitOn "the statement recorded is not the type").length > 1) (toString rep''.problems)
  -- Tampered: a formula's recorded normalisation is another formula's term.
  let parts := b.entries.flatMap fun (_, e) => e.statement.formulas.flatMap fun (_, fs) => fs.map (·.part)
  let retargeted := b.entries.map fun (k, e) =>
    (k, { e with statement := { e.statement with formulas := e.statement.formulas.map fun (v, fs) =>
      (v, fs.map fun f => if some f.part == parts[0]? then { f with normalised := parts.back?.getD 0 } else f) } })
  let rep₃ ← Audit.run env { b with entries := retargeted } (rules := rules)
  check "extract/audit/tampered-normalised" (rep₃.problems.size ≥ 1 &&
    rep₃.problems.any fun p => (p.splitOn "as the notation reads it").length > 1) (toString rep₃.problems)
  -- A bundle without terms is not auditable, and says so.
  let rep₀ ← Audit.run env { b with terms := #[] } (rules := rules)
  check "extract/audit/no-terms" (rep₀.problems.size == 1 && (rep₀.problems[0]!.startsWith "the bundle records no terms"))

/-- The bundle's environment (`Imprimatur.Environment`,
docs/verified-extraction.md, phase J): exported with the transcript, it
survives the file round trip and reads back with no Lean at hand, each
key's declaration among its constants; the audit, which writes it again
from the development, finds it as written; and a constant given another's
type, a rule's template changed, and a key said to state another's
declaration are each reported. The transcript asked again (`Audit.transcript`)
agrees; a judgement's answer changed, a judgement left out and a view's
text changed are each reported. The verdicts computed again
(`Audit.verdicts`) agree; a `sorry` denied or claimed, and an axiom added
to a verdict's list, are each reported. The kernel accepts the
development's constants again (`Audit.recheck`), and refuses them with a
forged theorem among them. -/
unsafe def environmentTest : TestM Unit := do
  let some f := fixtures.find? (·.dir == "Semantics") | fail "extract/environment" "no Semantics fixture"
  let dir := fixturesDir / f.dir
  let env ← fixtureEnv f
  let settings : Settings := { imports := #[f.module], stripNamespaces := f.strip, document := f.document }
  let reqs := f.keys.map fun k => { key := k, views := f.views }
  Record.reset
  Judgements.set true
  Looked.reset
  let (entries, _) ← exportEntries env dir settings reqs
  let (envJson, ws) ← exportEnvironment env settings (entries.map (·.1))
  let text ← renderBundle entries none envJson
  Judgements.set false
  checkEq "extract/environment/written" ws #[]
  let b ← match Bundle.parse text with
    | .ok b => pure b
    | .error e => fail "extract/environment/parse" e; return
  checkEq "extract/environment/round-trip" (Bundle.render b) text
  let some d := b.environment | fail "extract/environment/present" "the bundle holds no environment"
  match Environment.read b.terms d.json with
  | .error e => fail "extract/environment/reads" e
  | .ok r =>
    -- Every key states something, and a declaration it names is a constant
    -- the environment holds.
    check "extract/environment/reads" (b.entries.all fun (k, _) =>
      match r.stated[k]? with
      | some (.decl n _) => (r.constants[n]?.bind (·.info)).isSome
      | some _ => true
      | none => false) s!"{r.stated.size} statements, {r.constants.size} constants"
  let problemsOf (j : Json) : IO (Array String) := do
    return ((← Audit.runEnvironment env { b with environment := some { json := j } }).map (·.problems)).getD
      #["no environment"]
  checkEq "extract/environment/audit-agrees" (← problemsOf d.json) #[]
  -- Tampered: the first two constants with distinct types exchange them.
  let consts := ((d.json.getObjVal? "constants").toOption.bind (·.getArr?.toOption)).getD #[]
  let typeOf (c : Json) : Option Json := (c.getObjVal? "type").toOption
  let some i := consts.findIdx? (typeOf · |>.isSome) | fail "extract/environment/tampered-constant" "no constant"
  let some k := consts.findIdx? fun c => (typeOf c).isSome && (typeOf c).map (·.compress) != (typeOf consts[i]!).map (·.compress)
    | fail "extract/environment/tampered-constant" "no second constant"
  let swapped := (consts.set! i (consts[i]!.setObjVal! "type" ((typeOf consts[k]!).getD .null))).set! k
    (consts[k]!.setObjVal! "type" ((typeOf consts[i]!).getD .null))
  let ps ← problemsOf (d.json.setObjVal! "constants" (.arr swapped))
  check "extract/environment/tampered-constant"
    (ps.size == 2 && ps.all fun p => p.startsWith "the constant ") (toString ps)
  -- Tampered: a rule's template.
  let rules := ((d.json.getObjVal? "rules").toOption.bind (·.getArr?.toOption)).getD #[]
  let ps ← problemsOf (d.json.setObjVal! "rules" (.arr (rules.set! 0 (rules[0]!.setObjVal! "template" (.str "#a")))))
  check "extract/environment/tampered-rule"
    (ps.size == 1 && ps.all fun p => p.startsWith "the notation: the rule ") (toString ps)
  -- Tampered: a key is said to state what another states.
  let stated := match (d.json.getObjVal? "statements").toOption.bind (·.getObj?.toOption) with
    | some kvs => kvs.toArray
    | none => #[]
  let decls := stated.filter fun (_, v) => (v.getObjVal? "decl").toOption.isSome
  match decls[0]?, decls[1]? with
  | some (k₀, v₀), some (k₁, v₁) =>
    let ps ← problemsOf (d.json.setObjVal! "statements"
      (Json.mkObj (stated.toList.map fun (k, v) => if k == k₀ then (k, v₁) else if k == k₁ then (k, v₀) else (k, v))))
    check "extract/environment/tampered-statement"
      (ps.size == 2 && ps.all fun p => (p.splitOn "the bundle says it states").length > 1) (toString ps)
  | _, _ => fail "extract/environment/tampered-statement" "fewer than two keys name declarations"
  -- The verdicts, computed again (the audit's check 4).
  let rv ← Audit.verdicts env b d.json
  check "extract/environment/verdicts-agree" (rv.problems.isEmpty && rv.verdicts == b.entries.size)
    s!"{rv.verdicts} verdicts, {rv.problems}"
  -- Tampered: the first entry's verdict says the opposite of `sorry`; and
  -- an axiom is added to the first that lists any.
  let flipped := b.entries.modify 0 fun (k, e) => (k, { e with verdict := { e.verdict with usesSorry := !e.verdict.usesSorry } })
  let rv ← Audit.verdicts env { b with entries := flipped } d.json
  check "extract/environment/tampered-sorry"
    (rv.problems.size == 1 && rv.problems.all fun p => (p.splitOn "the bundle's verdict is not the development's").length > 1)
    (toString rv.problems)
  let i := (b.entries.findIdx? fun (_, e) => !e.verdict.axioms.isEmpty).getD 0
  let fewer := b.entries.modify i fun (k, e) => (k, { e with verdict := { e.verdict with axioms := e.verdict.axioms.push "Forged.axiom" } })
  let rv ← Audit.verdicts env { b with entries := fewer } d.json
  check "extract/environment/tampered-axioms" (rv.problems.size == 1) (toString rv.problems)
  -- The kernel, again (the audit's check 5): the development's constants
  -- pass; with a theorem of `False` proved by `True.intro` among them, the
  -- kernel refuses.
  let trusted := ({} : Settings).trustedPrefixes
  let rk ← Audit.recheck env trusted
  if Compat.kernelReplayReliable then
    check "extract/environment/recheck-agrees" (rk.problems.isEmpty && rk.constants > 0)
      s!"{rk.constants} constants, {rk.problems}"
    let (consts, base, modules) := Audit.developmentConstants env trusted
    let forged : ConstantInfo := .thmInfo
      { name := `Forged.absurd, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }
    let rk ← Audit.recheckConstants (consts.insert forged.name forged) base modules
    check "extract/environment/recheck-forged"
      (rk.problems.size == 1 && rk.problems.all (·.startsWith "the kernel refuses the development")) (toString rk.problems)
  else
    -- Before Lean v4.30 the audit sends nothing and says so, as a problem.
    check "extract/environment/recheck-agrees"
      (rk.constants == 0 && rk.problems.size == 1 && rk.problems.all (·.startsWith "the kernel was not asked again"))
      s!"{rk.constants} constants, {rk.problems}"
  -- The transcript, asked again (the audit's check 3): the views the replay
  -- computes are run with Lean answering, and each answer is the transcript's.
  let rr ← Audit.transcript env b d.json
  check "extract/environment/transcript-agrees" (rr.problems.isEmpty && rr.views > 0 && rr.asked > 0)
    s!"{rr.views} views, {rr.asked} asked, {rr.problems}"
  -- Tampered: a recorded sort of a type is another.
  match b.judgements.findIdx? (·.kind == "sortkey") with
  | none => fail "extract/environment/tampered-judgement" "no sortkey judgement recorded"
  | some i =>
    let g := b.judgements[i]!
    let rr ← Audit.transcript env { b with judgements := b.judgements.set! i { g with answer := .str "Forged" } } d.json
    check "extract/environment/tampered-judgement"
      (rr.problems.size == 1 && rr.problems.all (·.startsWith "Lean answers otherwise than the transcript: sortkey"))
      (toString rr.problems)
  -- Tampered: a recorded judgement is left out, so Lean is asked what the
  -- transcript does not hold.
  let rr ← Audit.transcript env { b with judgements := b.judgements.filter (·.kind != "sortkey") } d.json
  check "extract/environment/missing-judgement"
    (!rr.problems.isEmpty && rr.problems.all (·.startsWith "Lean was asked a question the transcript does not hold"))
    (toString (rr.problems.extract 0 2))
  -- Tampered: the text of a view the replay computes.
  let isMath (v : String) : Bool := (parseViewSpec v).base == "math"
  let bump (vt : String × String) : String × String := bif isMath vt.1 then (vt.1, vt.2 ++ "!") else vt
  let forged := b.entries.map fun (k, e) =>
    (k, { e with statement := { e.statement with views := e.statement.views.map bump } })
  let rr ← Audit.transcript env { b with entries := forged } d.json
  let maths := (b.entries.flatMap fun (_, e) => e.statement.views.filter (isMath ·.1)).size
  check "extract/environment/tampered-text"
    (maths > 0 && rr.problems.size == maths && rr.problems.all fun p => (p.splitOn "the view prints otherwise").length > 1)
    s!"{maths} math views, {rr.problems.size} problems"

/-- The fixture tests, in parts. Each imports a Lean environment, and
environments accumulate in a process, so the driver (`ExtractTests.lean`)
runs each part in a process of its own (`--part NAME`). -/
unsafe def parts : Array (String × TestM Unit) :=
  #[("drift", driftTest), ("index", indexTest), ("signature", signatureTest),
    ("signature-check", signatureCheckTest),
    ("categories", categoriesTest), ("series-comma", seriesCommaTest), ("plain", plainTest),
    ("challenges", challengeTest), ("audit", auditTest), ("environment", environmentTest)] ++ fixtures.map fun f => (f.dir, goldenTest f)

/-- Every fixture test, in this process. -/
unsafe def tests : TestM Unit := group "fixtures" do
  for (_, t) in parts do t

end ExtractTest.Fixtures
