# Testing imprimatur

*For contributors. This file describes the test layers, says how to run
them, and keeps the traceability matrix.*

## Test architecture

### Layers

| Layer | What it covers | How it runs | Speed |
|---|---|---|---|
| **Unit** | pure functions: the TeX scanner and parser, balanced-brace extraction, checksum normalisation, slot extraction and merging, escaping, the `Doc` emitter (precedence, widths, flattening), canonical serialisation for hashing, TOML config, JSON reading and writing of the bundle | `lake test` in each package | seconds |
| **Property** | invariants over generated inputs (Properties, below) | same, using a small seeded generator | seconds |
| **Golden: extractor** | every view of every declaration in the fixture projects (Fixtures, below) | `lake test` in `extract/`, once per toolchain | about a minute per toolchain |
| **Golden: splicer** | pairs of TeX files before and after `apply`, `check` reports, `strip` output | `lake test` in `splice/` | seconds |
| **Trust (negative)** | each trust failure ([CONTRIBUTING.md](../CONTRIBUTING.md), principle 5) on purpose-built fixtures | runs with the extractor golden tests | about a minute |
| **End-to-end** | the `imprimatur build` command line on the example projects in all three modes, then `latexmk` with pdflatex and lualatex: no LaTeX errors, `check`'s warnings and errors match golden text, and `pdftotext` output matches golden text | `scripts/e2e.sh`, in CI | a few minutes |
| **Completion check** | what the completion check says of a fixture, and of its statements altered ([completion.md](completion.md)); its theorems' axioms | `scripts/test-all.sh --only completion` | under a minute |
| **Cross-toolchain** | the same fixture gives byte-identical bundles, apart from the `producer` field, and identical `stmtHash` values, on every supported toolchain, but for the fixtures a toolchain has golden files of its own for | CI matrix job comparing bundles | a few minutes |

### Fixtures

The fixtures are small Lean projects under `test/fixtures/`, with **no
Mathlib**, so CI can build them on every toolchain in seconds. Each targets
part of the design:

| Fixture | Contents | Covers |
|---|---|---|
| `Basic` | theorems with implicit, instance and explicit binders; definitions; a structure; a docstring on every kind | the `lean`, `meta`, `math` and `prose` views; keys; entries |
| `Semantics` | a small STLC with an inductive typing relation and a small-step relation; value predicates; well-formedness side conditions; docstring labels `/-- T-App: … -/` | the `rules` and `grammar` views, rule labels, premise conventions, `include`/`exclude`, slots |
| `Notation` | constants used in every kind of notation rule: infix, nested pattern, `hide`, `variant`, `flatten`, `width`, `prec` | the notation language (D§7.5) |
| `Patterns` | definitions by cases, nested cases that reuse a name, a case on a disjoint union, a dependent `if`, list literals | `latex_style pattern_matching` and `lists`, binder names in cases and equations (D§7.5) |
| `MathlibPack` | stubs with the names and explicit arities of the Mathlib constants the `mathlib` pack writes, and a statement using each rule, so the pack has a golden use with no Mathlib | the `mathlib` pack (D§7.5), its read-back with the sorts the pack states (D§18.3) |
| `Statements` | a theorem whose statement is a named proposition (`Named`, and `Bounded n` with an argument), proved by `sorry`; a theorem with three instance binders: a class with a notation rule, a two-field class without one, and a one-field class in `Prop` without one | the `unfold` modifier (D§9.1) and instance binders as hypotheses (D§7.6) |
| `Trust` | `sorry` directly in a proof, and three levels deep in the cone; a custom `axiom`; `partial` and `unsafe` definitions; a theorem whose hypothesis definition exists in two versions (`Weak := True`, `Strong := …`), switched by a build option | D§7.7, and the drift tests of D§10.3 |
| `ModuleSys` | files with `module` headers, private proofs, and `import` with and without `all` | the `private`-level import (D§4, constraint 7) on the toolchains that have the module system |
| `Categories` | two notation modules over one small language: `Strict`, with `latex_style categories := strict`, and `Clash`, which gives two types one letter | strict metavariables and their errors (D§7.5, D§18.3, condition 5) |
| `Completion` | a theorem, rule or definition for each verdict of the completion check: conversions, a hidden type, numerals of no type, an instance assumed, cases | [completion.md](completion.md) |
| `Manifests` | a comparator-style `ChallengeX.lean` plus a JSON manifest; a mini blueprint `.tex` using `\lean{}` and `\leanok` | D§10.5, D§9.3 |

The TeX fixtures live under `test/tex/`. Each is a small document exercising
one splicer behaviour:
- blocks inside macro arguments, nested `\input`, and `\include`;
- commented-out blocks, and `verbatim` blocks containing fake markers;
- CRLF line endings;
- Unicode;
- hand-edited blocks, and edited slots;
- slots declared by position, as an earlier tool used them.

### Properties

The splicer is where a bug corrupts authors' files, so it gets the most
property tests. A small seeded generator (Tooling, below) produces TeX documents with
random prose, braces, comments, `verbatim`, blocks and slots, and random
bundles.

| Property | Statement |
|---|---|
| **Locality** | `apply` never changes a byte outside a block's generated region and its `sum=` and `dflt=` options. This is checked by masking the blocks and comparing. |
| **Idempotence** | `apply(apply(d, b), b) = apply(d, b)`. |
| **Fixed point** | `check(apply(d, b), b)` reports nothing stale. |
| **Slot preservation** | for every slot id present both before and after, the slot's text after `apply` equals its text before. |
| **Edit detection** | for any single-character edit inside a generated region, outside slots, `check` reports a hand edit; inside a slot, it doesn't. |
| **Normalisation** | converting a document to CRLF, or adding trailing whitespace, doesn't change any checksum's verdict. |
| **Strip** | after `strip`, the output contains no imprimatur markers, and contains every generated region verbatim. |
| **Scanner robustness** | on any input, including truncated files, unbalanced braces and markers inside `verbatim`, `scan` either succeeds or reports an error with a position. It never crashes, and never writes a file. |
| **Hash invariance** | in the extractor, renaming bound variables or universe parameters doesn't change `stmtHash`; changing a hypothesis does. |

### Differential tests

While the splicer is rewritten as a verified core (docs/verified-splicer.md),
each rewritten function is run beside the code it replaces, kept verbatim in
`splice/test/SpliceTest/Reference.lean`, and the two must agree: on
generated input (`splice/diff/text`), and on every `.tex` file of the test
cases and the examples (`splice/diff/text-corpus`). A
function's reference copy goes when its phase is complete. The scanner is
compared on whole scan results, for typeset and untypeset files, with and
without switches (`splice/diff/scan*`), and timed against the reference on
the built semantics example repeated to 0.8 and 1.6 MB: at most five times slower, and
no worse than linear (`splice/diff/scan-speed-*`, `splice/diff/scan-linear`).
The timing gate caught a block reader that measured the rest of the file
for every block, which made scanning quadratic.

### Tooling

- **Our own small test harness** in a test-only package: `check`,
  `checkEq`, golden comparison with `UPDATE_GOLDEN`, and a seeded generator
  that reproduces failures from a printed seed.
  - The test harness of an earlier tool is the model.
  - Not **Plausible** (the Lean property-testing library): decided at M0, so
    that test packages need nothing that might not support every toolchain
    in the range.
- **Golden files** are stored next to their tests. Updating them requires
  `UPDATE_GOLDEN=1` and shows up as a reviewable diff.
- **`scripts/test-all.sh`** runs every layer that CI runs, so a contributor
  can reproduce CI locally with a single command.

### Continuous integration (GitHub Actions)

| Job | Matrix | Contents |
|---|---|---|
| `splice` | one toolchain | build with warnings as errors; unit, property and golden tests |
| `extract` | v4.28.0-rc1, v4.31.0, v4.34.1 (the three motivating projects), v4.35.0 (the pinned one) and v4.37.1 (the newest supported) | build the fixtures; unit, golden and trust tests |
| `cross-toolchain` | needs `extract` | compare bundles and `stmtHash` values across the matrix |
| `completion` | one toolchain | build the completion check with its theorems; its tests, and `lint/axioms` |
| `e2e` | one toolchain, with TeX Live (`pdflatex` and `lualatex`) | `scripts/e2e.sh` on `examples/` in all three modes |
| `lint` | — | markdown links, JSON schema validation of golden bundles, the traceability matrix has no orphan entries |

**Everything is in this repository.** Every test runs from this repository
alone, so anyone can contribute without access to the papers imprimatur is
used for. The fixtures and examples stand in for them, with no Mathlib. Projects that use imprimatur check their own papers
with it, in their own repositories.

## Running the tests

| What | Command | Where |
|---|---|---|
| everything CI runs | `scripts/test-all.sh` | repository root |
| the test harness's own tests | `lake test` | `testkit/` |
| extractor tests (build the fixtures first) | `lake test` | `extract/test/` |
| one part of the extractor's fixture tests (`drift`, `index`, `categories`, `challenges`, or a fixture such as `Semantics`) | `lake test -- --part NAME` | `extract/test/` |
| end-to-end examples (needs TeX Live) | `scripts/e2e.sh` | repository root |
| splicer tests | `lake test` | `splice/test/` |
| the completion check's tests (build the extractor and the fixture first) | `lake test` | `completion/test/` |
| the extractor on another toolchain | `scripts/test-all.sh --toolchain v4.31.0` | repository root |
| lint (links, schema, the root package, the version, this matrix) | `scripts/lint.sh` | repository root |

The extractor's fixture tests each import a Lean environment, and in one
process those add up to more memory than a laptop has. So `lake test` in
`extract/test/` runs each part of them in a process of its own, and adds up
the results; peak memory is about 3.5 GB.

Each test package is a separate Lake package that requires the package it
tests and `testkit/`. The shipped packages therefore never depend on test
code ([CONTRIBUTING.md](../CONTRIBUTING.md), principle 6). A test package has no `lean-toolchain` of its own; `elan`
finds the one in the package it tests.

**Environment variables.**

- `UPDATE_GOLDEN=1` rewrites golden files instead of comparing them. Review
  the resulting diff line by line before committing it.
- `IMPRIMATUR_CASES=n` sets the number of cases per property (default 100;
  M1's gate is 10,000).
- `IMPRIMATUR_SEED=s` fixes the base seed. A failing property prints the
  seed and case count that reproduce it.
- `IMPRIMATUR_MAX_SIZE=n` bounds the size of generated values (default 30).

**Builds** use `lake build --wfail` in CI and in `scripts/test-all.sh`. The
lakefiles don't make warnings errors, so that a user on a newer toolchain
isn't broken by a new deprecation warning.

## Test names

Every check has a name of the form `package/area/what`, for example
`splice/prop/idempotence`. The matrix below refers to tests by these names,
and `scripts/check-traceability.py` checks that every name in it appears as a
string literal in a test source. Checks done by scripts are named
`lint/…` (in `scripts/`) or `e2e/…` (in `scripts/e2e.sh`).

**Golden bundles of the extractor.** `extract/test/golden/<fixture>.bundle.json`
holds the bundle of each fixture under `test/fixtures/`, with the toolchain in
`producer.lean` masked as `v4.x`. The same golden files hold on every
toolchain in the CI matrix, unless Lean elaborates a fixture differently on
one: that toolchain then has its own file for the fixture,
`extract/test/golden/<toolchain>/<fixture>.bundle.json`. To add one, copy the
shared file there, run the tests on that toolchain with `UPDATE_GOLDEN=1`,
and review the difference between the two. v4.37.1 has four: `Classical.choice`
is a new axiom of five results, through core's proofs, and two hashes change.

**Golden tests of the splicer.** Each directory under `test/tex/` is a case:
a document, its configuration and bundles, and a `steps` file of commands.
The test runs the steps and compares a transcript with
`splice/test/golden/<case>.txt` (see `splice/test/SpliceTest/Golden.lean`).

## Traceability matrix

Lean has no coverage tool, so this matrix stands in for coverage ([CONTRIBUTING.md](../CONTRIBUTING.md), principle 1).
There is one row per requirement, and every numbered section of
[DESIGN.md](../DESIGN.md) has at least one row. **Tests** lists test names,
or `—` if there are none yet. **When** is the milestone that brings the tests
(DESIGN §17), or `n/a` for sections that describe no behaviour.

`scripts/check-traceability.py` (run by `scripts/lint.sh` and the `lint` CI
job) fails if a section of DESIGN.md has no row, a row names a section that
doesn't exist, or a row names a test that doesn't exist.
`scripts/check-std-macros.py` (run the same way) fails if `tex/imprimatur.sty`
defines a macro that `splice/Splice/StdMacros.lean`, the splicer's list of the
macros generated content may use without the paper defining them (D§10.3),
does not list; `scripts/gen-std-macros.py` regenerates the list.

| Section | Requirement | Tests | When |
|---|---|---|---|
| D§1 | goals and non-goals | — | n/a |
| D§2 | motivating projects | — | n/a |
| D§3 | prior art | — | n/a |
| D§4 | (1) the extractor builds and runs on every supported toolchain | `extract/version/lean`, `extract/golden/Basic` | M0 |
| D§4 | (2) the splicer imports nothing from Lean but `Lean.Data.Json` | `lint/splice-imports` | M1 |
| D§4 | (3) a notation rule naming a missing constant fails at build time (checked when the `Notation` fixture builds; the messages are tested by hand) | `extract/golden/Notation` | M4 |
| D§4 | (4) every declaration has a default rendering (the `lean` view) | `extract/golden/Basic` | M2 |
| D§4 | (5) external mode changes nothing in the host project | `e2e/external`, `e2e/semantics`, `e2e/uktax`, `e2e/riemann` and `e2e/informath` (Mathlib hosts; run with `E2E_MATHLIB=1`) | M3 |
| D§4 | (6) shipped packages have no Lake dependencies but imprimatur's own bundle package, required by path, which has none | `lint/no-deps`, `lint/root-package` | M0 (lint) |
| D§4 | (7) environments are imported at `private` level | `extract/modules/private-sorry-seen`, `extract/modules/sorry-through-import-all`, `extract/golden/ModuleSys` | M2 |
| D§5 | extractor and splicer communicate only through the bundle | `splice/version/schema`, `extract/version/schema` | M1 |
| D§5 | `imprimatur build` runs scan, export, apply; `check` passes after it | `e2e/minimal`, `e2e/sidecar` | M2 |
| D§5 | `--timing` logs the splicer's and the extractor's phases, entries, views and formulas, and the summary names the slowest | `splice/timing/summary-phases`, `splice/timing/summary-slowest-formula`, `e2e/external` | M6 |
| D§5 | `--log` records each formula's verdict with its readings, what they denote and the term it was rendered from, and the summary counts the verdicts | `splice/log/parse-fields`, `splice/log/summary`, `e2e/semantics` | M6 |
| D§6.1 | `imprimatur.toml` is parsed; unknown keys and bad values are reported | `splice/toml/parses`, `splice/toml/duplicate-key`, `splice/toml/error-line`, `splice/toml/long-array`, `splice/toml/deep-array`, `splice/toml/blank-and-nested`, `splice/config/schema-not-one`, `splice/config/parses`, `splice/config/unknown-key`, `splice/config/alias-needs-view`, `splice/config/url-needs-template`, `splice/golden/config-errors` | M1 |
| D§6.2 | the notation module is elaborated and its names resolved, in-project and as a file in external mode | `extract/golden/Notation`, `e2e/minimal`, `e2e/external` | M4 |
| D§6.3 | sidecar and in-project modes | `e2e/minimal`, `e2e/sidecar` | M2 |
| D§6.3 | external mode, with `imprimatur toolchain install`; with an empty cache, `--no-install` fails naming the install and builds nothing, and without it the first run builds the extractor; an extractor built from other sources is rebuilt, or warned of under `--no-install` (#86) | `e2e/external`, `e2e/no-install`, `e2e/stale-extractor`; the Pages workflow, which runs README's block on a cold cache | M3 |
| D§7.1 | `Doc` emitter: escaping, parenthesisation, line breaking | `extract/doc/escape-specials`, `extract/doc/width-symbols`, `extract/doc/width-wrappers`, `extract/doc/width-spacing`, `extract/doc/width-scripts`, `extract/doc/width-given`, `extract/doc/no-parens-left-assoc`, `extract/doc/parens-right`, `extract/doc/parens-tighter`, `extract/doc/no-parens-looser`, `extract/doc/width-counts-parens`, `extract/doc/fits-unbroken`, `extract/doc/breaks-outermost`, `extract/doc/breaks-deeper-when-needed`, `extract/doc/break-after-control-space` | M4 |
| D§7.2 | notation matches `Expr`; a `let` or `have` is unfolded first; unmatched subterms are rendered as functions, or delaborated, and delaborated text is reported as not validated | `extract/golden/Notation`, `extract/notation/no-render-errors` | M4 |
| D§7.3 | `lean` view, with semantic token macros | `extract/tokens/line`, `extract/tokens/subscripts-and-primes`, `extract/names/strip`, `extract/golden/Basic` | M2 |
| D§7.3 | the `lean` view heads a class with `class` or `class inductive`, not with the kind Lean stores it as | `extract/lean/class`, `extract/lean/class-inductive` | M2 |
| D§7.3 | the `lean|source` view is the declaration as its file has it, with its body and its line comments, and without its documentation comment | `extract/lean/source-body`, `extract/lean/source-no-doc`, `extract/lean/source-comment` | M2 |
| D§7.3 | `\usepackage[colour]{imprimatur}` colours the `lean` view's tokens, and typesets with both engines | `e2e/external` | M2 |
| D§6.3 | external mode: the host's modules come before the extractor's own on the search path, so a host `Main` (its executable) is the one a paper cites; a host directory that holds the shared modules (`Imprimatur/`, no `Imprimatur.olean`: the splicer's package) goes after the extractor's own, so it does not shadow the extractor's library | `e2e/external` (`main`); the paper about imprimatur, whose Lean requires the splicer's package | M3 |
| D§7.3 | `meta` view; the splicer fills its source location per profile | `extract/markdown/code`, `extract/markdown/maths`, `extract/markdown/unbalanced-maths`, `extract/golden/Basic`, `splice/golden/meta-source` | M2 |
| D§7.3 | `prose` labels only hypotheses the paper refers to (`\leanhypref`) | `extract/prose/hyp-referred-labelled`, `extract/prose/hyp-unreferred-unlabelled`, `splice/golden/hyprefs` | M5 |
| D§7.3 | `prose|items=list` sets a conjunction's parts as a list, labelled as the sentence numbers them, laid out and read back by the one layout and parser (docs/prose-items.md) | `extract/layout/items-list`, `extract/layout/items-list-round-trip`, `extract/layout/items-inline`, `extract/prose/items-list`, `extract/prose/items-list-exists`, `extract/prose/items-list-validated`, `extract/golden/Notation` | M4 |
| D§18.4 | a paper quotes the validator's objects (docs/quoting.md): a rule's production, a namespace's, the built-in forms, a conclusion's TeX and atoms, and builds a formula's grammar as the validator does | `extract/quote/production`, `extract/quote/tex`, `extract/quote/atoms`, the Semantics fixture's `stepProd_eq` and `stepGrammar_eq` | M4 |
| D§7.3 | `math` and `prose` views | `extract/golden/Notation`, `e2e/minimal`, `e2e/fixture-views` | M4 |
| D§7.3 | the views that index the document (`conventions`, `vocabulary`, `provenance`) see every other block, list the library's notation, or the project's with `scope`, and give results their kind and page | `extract/index/no-warnings`, `extract/index/conventions-shown`, `extract/index/conventions-order`, `extract/index/provenance-theorem`, `extract/index/vocabulary-library-only`, `extract/index/vocabulary-project`, `extract/index/golden` | M6 |
| D§7.3 | the index of notation gives each constant's type (`types=false` leaves it out) and marks its first row `\LeanIndexRow`, the target of the `\LeanRef` wrappers around a notation's symbols in every formula, which the index's own formulas lack; `latex_style links := off` writes the symbols alone (docs/constant-types.md) | `extract/index/vocabulary-anchor`, `extract/index/vocabulary-types`, `extract/index/vocabulary-no-types`, `extract/index/convention-binds`, `extract/categories/strict-renames`, `extract/golden/Notation`, `e2e/semantics` | M6 |
| D§7.3 | a variable's name is wrapped in `\LeanVar{type}{name}` wherever the renderer writes one, at the name's width, and the tokenizer drops the wrapper with its balanced type argument; `latex_style variable_types := off` writes the names alone (docs/variable-types.md) | `extract/validate/tokens-var`, `extract/notation/variable-types`, `extract/notation/variable-types-off`, `extract/grammar/category-tooltip`, `extract/notation/variable-type-word`, `extract/index/type-word`, `extract/golden/Notation`, `extract/golden/Patterns` | M6 |
| D§18.3 | a rule's sorts are read off its signature, elaborated once from its pattern, and a pack rule's from Lean's type of its constant where the pack leaves them unknown, with a stated sort Lean's type contradicts a warning; a binder's rule has a signature of its own, shown in the index with its body's binder a function of the bound variable, under its links' key (docs/notation-types.md) | `extract/golden/Notation`, `extract/golden/MathlibPack`, `extract/index/binder-signature`, `extract/index/binder-signature-open`, `extract/index/pack-links`, `extract/packs/sorts-agree`, `extract/notation/link-before-subscript` | M6 |
| D§18.3 | with `IMPRIMATUR_CHECK_SIGNATURES` set, each rule that fires is checked against its signature (a variable or the result at another type than the signature's is reported) and against its sorts (a filler or the result of a sort the parser would not read there is reported), as warnings of the export (docs/notation-types.md, properties 1 and 2) | `extract/signature/match-holds`, `extract/signature/variable-mismatch`, `extract/signature/result-mismatch` | M6 |
| D§7.3 | `grammar` and `grammar|display` leave out a constructor or a field with `exclude=`, or keep only the `include=`d, by the last name | `extract/display/exclude-field`, `extract/grammar/exclude-constructor` | M6 |
| D§7.3 | a grammar writes a constructor's list of a category as its elements with dots, under `latex_style grammar_lists` (`dots`, `overline`, `names`), with a fresh index letter and a primed second list, read back clean | `extract/grammar/list-of-category`, `extract/categories/grammar-lists-strict`, `extract/categories/grammar-lists-clean`, `extract/categories/grammar-lists-overline`, `extract/categories/grammar-lists-names` | M6 |
| D§7.3 | `latex_style series_comma`: a comma before the last of three or more variables, hypotheses or conjuncts, and none between two; off, the text is as before; the one parser reads both back | `extract/layout/series-comma-list`, `extract/layout/series-comma-two`, `extract/layout/series-comma-three`, `extract/layout/series-comma-off`, `extract/layout/series-comma-two-each`, `extract/layout/series-comma-round-trip`, `extract/categories/series-comma-on`, `extract/categories/series-comma-default`, `extract/categories/series-comma-reads` | M6 |
| D§7.3 | `clauses` and `grammar|display`: definitions as `lhs ≜ rhs` rows and types as grammar rows, for a declaration or a `latex_display`, with descriptions as slots and every formula read back | `extract/display/clauses`, `extract/display/clauses-one-definition`, `extract/display/clauses-types`, `extract/display/clauses-types-named`, `extract/display/clauses-include`, `extract/display/clauses-exclude`, `extract/display/grammar`, `extract/display/title-names-declaration`, `extract/display/structure-fields-named`, `extract/grammar/structure-fields-named`, `extract/display/validated` | M6 |
| D§7.5 | `latex_style categories := strict`: a variable of a category's type is written with its letter and its own subscripts and primes; variables that then print alike, and a letter for two types, are errors | `extract/names/decorations`, `extract/categories/strict-renames`, `extract/categories/strict-clean`, `extract/categories/strict-print-alike`, `extract/categories/unique-letter` | M6 |
| D§18.4 | exactly one reading of a formula is well typed, and it denotes the formula (`Imprimatur.Denote`): definitionally equal with reducible definitions and instances unfolded, the instances the text leaves open given Lean's default instances; a reading that does not is a misread | `extract/validate/reading-left`, `extract/validate/misread-caught`, `extract/denote/a+b-agrees`, `extract/denote/2+2-is-4`, `extract/denote/a*1-not-a`, `extract/denote/cast-differs` | M6 |
| D§18.4 | a formula whose text, with the notation's casts hidden, denotes another term, or determines the formula only through holes the text leaves open, is rendered again with the casts shown as `(x : τ)` and the `∃` and `λ` binders' types, then the numerals' casts; a text with no well-typed reading is retried likewise; the `ascription` form reads a shown cast back; the least explicit text that denotes the formula is printed; one that does at no level keeps its first text and is a misread; a λ over a pattern or a case analysis that unifies with nothing is not validated, not misread | `extract/denote/ascription-typed`, `extract/denote/ascription-agrees`, `extract/golden/Notation` (`Notation.casts`, `Notation.logic`), `extract/golden/MathlibPack`, `extract/golden/Patterns` (`safeHead`), e2e `uktax` | M6 |
| D§18.4 | gathering is a function of the term (`Imprimatur.Gather`): a binder's type is a proposition by its syntax where the head's type says (a `Sort`, a `∀`, a constant or variable applied, `@id Prop True`), undecided where a definition would need unfolding, and never against Lean, on every fixture; the goldens are unchanged | `extract/gather/prop/type`, `extract/gather/prop/eq`, `extract/gather/prop/forall-prop`, `extract/gather/prop/forall-type`, `extract/gather/prop/decidable`, `extract/gather/prop/nonempty`, `extract/gather/prop/sort-param`, `extract/gather/prop/prop-itself`, `extract/gather/prop/bvar-prop`, `extract/gather/prop/bvar-type`, `extract/gather/prop/bvar-pred`, `extract/gather/prop/bvar-term`, `extract/gather/prop/id-prop`, `extract/gather/prop/id-type`, `extract/gather/prop/let`, `extract/gather/prop/undecided-def`, `extract/read/no-disagreement`, the golden bundles | M6 |
| D§18.4 | the renderer reads a subterm's sort, a chain's homogeneity, a cast's target type and a projection's type off the term, and matches a literal pattern syntactically (`Imprimatur.Typing`): on every fixture each reading is decided from the term and none against Lean, and the goldens are unchanged | `extract/read/no-disagreement`, the golden bundles | M6 |
| D§18.4 | the renderer reads a variable's name and type from its own scope (`Render.Ctx.scope`, `withBinder`, `withTelescope`, `withRenames`, the matcher's `Opener`): on every fixture the reads come from the scope, none decided against Lean, and the goldens are unchanged | `extract/read/no-disagreement`, the golden bundles | M6 |
| D§18.4 | the renderer is written over a host (`Render.Host`, `RenderIn m`), what it asks of Lean a class of operations with Lean's instance in the extractor, the synonym equations data of its context (`Imprimatur.Synonyms`): the extractor renders what it did, the goldens and the examples' papers unchanged, and a custom view written in `RenderM` compiles; the views are written over the same host, with the development's metadata (docstrings, equation lemmas, signatures, Lean's text of a type) as the host's and a view's error the host's `fail`, and an equation lemma's binders are named over the term's own binders | the golden bundles, `e2e`, the Semantics fixture's `fixture.rulelist` view | M6 |
| D§18.4 | a reading's skeleton (`Imprimatur.Skeleton`): the denotation refines one of the reading's candidates and not another reading's; a hole is refined by anything, a constant by itself; a coercion around the term (Lean's registry, or one declared) and a value wrapped as a function from a proof refine; a numeral's holes are filled; on every fixture each denotation refines a skeleton, and the audit confirms the refinement | `extract/skeleton/candidates`, `extract/skeleton/add-refines`, `extract/skeleton/mul-does-not`, `extract/skeleton/hole`, `extract/skeleton/const`, `extract/skeleton/coercion`, `extract/skeleton/proof-function`, `extract/skeleton/numeral`, `extract/read/no-disagreement`, `extract/audit/agrees` | M6 |
| D§18.4 | the replay: a bundle exported with the judgements recorded is rendered again over the host that answers only from the transcript, and every covered view's text, verdicts and formula records come out the same, on every example | `e2e` | M6 |
| D§18.4 | the audit: what the bundle records of Lean's verdicts, judged again in the development, agrees with the bundle (the Notation fixture, every example); a record whose verdict is changed, a statement that is not its constant's type, a normalisation that is another term's, and a bundle without terms are reported; a formula is recorded as validated exactly when its denotation is recorded as agreeing | `extract/audit/agrees`, `extract/audit/tampered-record`, `extract/audit/tampered-statement`, `extract/audit/tampered-normalised`, `extract/audit/no-terms`, `extract/audit/validated-iff-agrees`, `extract/audit/not-validated-recorded`, e2e (every example's audit step) | M6 |
| D§18.4 | a fit a sibling may decide is put off: a bound variable takes the type at which its other uses fit through hidden constructors, and an operator's holes are tied as its default instance has them | `extract/denote/postponed-some-agrees`, `extract/denote/default-group-agrees` | M6 |
| D§18.4 | a `prose` sentence or a `rules` figure is read back only when plain (no dollar in a formula, no newline in a rule, …); the extractor decides plainness before it writes, with the shared module's `Prose.plain` and `Rule.plain` (proved to decide `Plain`), and reports a failure as not validated at the sentence, not at a `math` block of the same key | `extract/plain/dollar-reported`, `extract/plain/dollar-sentence-only`, `extract/plain/clean` | M6 |
| D§18.4 | a constant applied only to implicit arguments reads back as itself, not as a misread | `extract/validate/implicit-only-application` | M6 |
| D§18.4 | what a hole reads closes the brackets it opens, so the parser looks for its end only there: it finds the same readings as without, for a third of the work or less; a bracket that some template leaves open, as an interval's, is not relied on; no reading is lost, proved (`SpliceModel.Brackets`) | `extract/validate/brackets-read`, `extract/validate/brackets-work`, `extract/validate/brackets-interval`, `lint/verified` | M6 |
| D§18.4 | a formula with several unused pattern variables of different types, each written `_`, reads back, and is no misread | `extract/validate/several-unused-variables` | M6 |
| D§18.4 | the tokenizer drops the `\LeanRef` wrappers, keeping their content, so a linked formula reads as it is written without the links; a wrapper left open runs to the end | `extract/validate/tokens-ref`, `extract/validate/tokens-ref-unclosed` | M6 |
| D§7.3 | `rules` and `grammar` views | `extract/golden/Semantics`, `e2e/fixture-views`, `e2e/semantics` | M5 |
| D§7.3 | custom views through `@[latex_view]`, with the document inventory; a built-in view's name is refused | `extract/golden/Semantics` (`fixture.rulelist`) | M5 |
| D§7.4 | rule label precedence; `latex_rules` templates, anchors, `sep`, `doc_labels`; groups across inductives | `extract/golden/Semantics` | M5 |
| D§7.5 | notation rules: patterns, templates, `prec`, `width`, `hide`, `variant`, `flatten`, typed patterns, lookup order, metavariables | `extract/golden/Notation`, `extract/doc/template-prime`, `extract/doc/template-longest`, `extract/doc/template-unknown`, `extract/doc/metavar-subscript`, `extract/doc/metavar-digits`, `extract/doc/metavar-prime`, `extract/doc/metavar-long`, `extract/doc/metavar-renamed`, `splice/golden/notation-config` | M4 |
| D§7.5 | packs: every rule has a golden use, and the output typesets with both engines | `extract/notation/every-pack-rule-used`, `extract/notation/every-mathlib-rule-used`, `e2e/fixture-views` | M4 |
| D§7.5 | the bundle records the macros each rendering uses | `extract/golden/Notation` | M4 |
| D§7.5 | binder patterns, partial applications, `flatten` with `sep`, `assoc`, `latex_style`, `latex_entry`, Greek letters, several notation files | `extract/golden/Notation` (`math:binders`), `extract/golden/Semantics` | M5 |
| D§7.5 | `break`: a long rendering breaks the line before a rule's operator | `extract/notation/break-before-operator` | M6 |
| D§18.2 | the splicer's laws and Theorem 1, proved for a model of the splicer (`splice/SpliceModel`, built with the splicer); the paper presenting them is built and checked in its own repository | `lint/verified` | M5 |
| D§18.4 | translation validation: tokens, productions of rules, readings counted up to a cap, sorts and type variables, coercions, chains, the built-in forms | `extract/validate/tokens`, `extract/validate/tokens-code`, `extract/validate/production`, `extract/validate/production-atomic`, `extract/validate/production-coercion`, `extract/validate/ambiguous`, `extract/validate/no-reading-without-parens`, `extract/validate/one-reading-with-parens`, `extract/validate/assoc-left`, `extract/validate/assoc-none`, `extract/validate/sorts`, `extract/validate/coercion-one-reading`, `extract/validate/flatten`, `extract/validate/builtin-implies`, `extract/validate/builtin-forall`, `extract/validate/tyvar-ill-sorted`, `extract/validate/tyvar-unknown`, `extract/validate/tyvar-binds`, `extract/validate/sort-arrow`, `extract/validate/sort-arrow-differs`, `extract/validate/sort-args-differ`, `extract/validate/sort-args-open`, `extract/validate/coercion-sorts`, `extract/validate/coercion-sorts-needed`, `extract/validate/application-curried`, `extract/validate/synonym`, `extract/validate/unmodelled` | M5 |
| D§18.4 | chains of hidden coercions: the renderer hides a coercion only where the reader's chain rule allows it, so the reader reads what it prints; the counterexample of docs/coercion-chains.md prints apart | `extract/chain/pun-printed-apart`, `extract/prop/chain-rule-reads-renderings` | M6 |
| D§7.6 | a premise a metavariable convention hides is still said: the prose view binds the variable in the predicate, and the table of conventions lists the convention with where the predicate is shown | `extract/index/convention-binds`, `extract/index/convention-row`, `extract/index/convention-shown`, `extract/index/golden` | M6 |
| D§18.4 | an application has the function's codomain for its sort, and a function of a named type or of unknown sort still applies | `extract/validate/application-typed`, `extract/validate/application-named`, `extract/validate/application-unknown`, `extract/validate/application-ill-typed` | M6 |
| D§18.4 | list literals, and types such as `[n]` not read as lists; `Sort*`; a constant applied is one reading | `extract/validate/list-literal`, `extract/validate/list-or-type`, `extract/validate/type-not-list`, `extract/validate/sort-star-type`, `extract/validate/sort-star-not-value`, `extract/validate/app-constant` | M5 |
| D§18.3 | space is no token, typed or commanded (#43): texts that differ only there read alike, two rules that differ only there are a warning and their formulas ambiguous; a number is one token whatever space is in it, a script without braces takes one digit, and a digit written against a numeral does not read back | `extract/validate/tokens-spacing`, `extract/validate/tokens-number`, `extract/validate/tokens-number-script`, `extract/validate/spacing-alike`, `extract/validate/spacing-ambiguous`, `extract/validate/spacing-ignored`, `extract/validate/number-joins`, `extract/validate/number-apart`, `extract/validate/number-one-reading`, `extract/validate/application-curried-unknown` | M6 |
| D§18.3 | side condition 1, distinct readings: two rules that print alike at compatible sorts, neither a synonym nor a coercion, are a warning of the export before any formula is rendered (#99, docs/notation-types.md property 4); rules at sorts that are not compatible, and a synonym, are not | `extract/lint/alike-rules`, `extract/lint/alike-rules-sorts-apart`, `extract/lint/alike-rules-synonym`, `extract/lint/alike-rules-same-pattern` | M6 |
| D§18.3 | the laws of the sort algebra proved of `STerm` (`SpliceModel.Sorts`, docs/notation-types.md property 3): the cut is below the sort and no deeper than asked, a sort within its depth is its own cut, and compatibility is monotone under the order; the proofs rest on the standard axioms | `lint/axioms`, `extract/prop/sort-trunc`, `extract/prop/sort-compat-monotone` | M6 |
| D§18.4 | the extractor is adequate to the splicer's model: the `math`, `prose` and `rules` views of a declaration, and the `rules` view of a group (a view by its parsed base, with its options, in the view's context: its variant, `names=full`), run over the pure host that answers from the transcript from any state, answer the model's rendering of the development read off the transcript in the notation read off the rules (`model/`, `Model.Adequacy`: `math_adequate`, `prose_adequate`, `rules_adequate`); the proofs rest on the standard axioms | `model`, `lint/axioms` | M6 |
| D§18.4 | a bundle the transcript replays is true of the world the transcript presents, and a paper that checks clean against it is true of that world and Pollack-consistent: each entry's views, run again over the pure host in the view's context, answer the bundle's text and log no problem where the bundle records none (`Bundle.Replays`), for the `math`, `prose`, `rules`, `clauses` and `grammar` views of a declaration, the `rules` view of a group and the `clauses` and `grammar` views of a display, the other views as the exporter wrote them (`model/`, `Model.Document`: `bundle_true`, `paper_true_of_replays`); the proofs rest on the standard axioms | `model`, `lint/axioms` | M6 |
| D§18.4 | the extractor's decision on a formula read back is sound for the validator the transcript gives: a part printed under validation whose decision finds no problem is accepted by that validator as its text (a text that prints as nothing, or with two free variables printing alike, is a problem the decision names) (`model/`, `Model.Verdict`: `accepts_of_decide`); the proofs rest on the standard axioms | `model`, `lint/axioms` | M6 |
| D§18.4 | a view that reports no problem is one the transcript's validator accepts: the `math`, `prose`, `rules`, `clauses` or `grammar|display` view of a declaration (the `clauses` and `grammar|display` views of a display too), run over the pure host from any state and answering with no problem logged, has every part the model's development says it shows accepted by the validator read off the transcript as the text the model's notation prints, and the sentence or rules plain (`model/`, `Model.Clean`, `Model.Accepted`: `accepts_of_clean`, `math_accepts`, `prose_accepts`, `rules_accepts`, `clauses_accepts`, `grammar_accepts`; the `clauses` view is its parts, each printed, and `Layout.clausesLayout`, as the `math` view is, and says nothing of a signature row or a type's metavariable; the `grammar|display` view is its parts, each printed, and `Layout.displayGrammarLayout`, and says nothing of a row it sets as text; the parts' texts with tokens, no two free variables printing alike); the renderer's rendering and reading back run framed (`Host.framed`), the identity on every example's replay; the proofs rest on the standard axioms | `model`, `lint/axioms`, `e2e` | M6 |
| D§18.4 | the formula's grammar reads as the notation's: a formula the validator accepts in the grammar of the notation's productions present in it and its atoms (`Validate.formulaGrammar`) reads only as its part in the notation's grammar with the atoms (`splice/SpliceModel/GrammarPruning.lean`: `Reads.prune`, `prunes_formulaGrammar`, `Validator.accepts_readsOnly_unpruned`; `model/`, `Model.Verdict`: `readsOnly_unpruned`, for a notation whose productions are `Prunable`: none a variable's name, a coercion one hole); the proofs rest on the standard axioms | `splice` (SpliceModel), `model`, `lint/axioms` | M6 |
| D§18.4 | the completion check ([completion.md](completion.md)): the TeX is read by the checker, by the published notation; a text that is not the bundle's, or that says more than the file has, is refused; a file that leaves out a statement of the text, or a formula of one, is refused, though all that it has passes (`File.Fixes`); a formula with any one sign left out does not pass; a line that the extractor does not write, an item that cannot be read and a table that the theorems do not allow are refused; each verdict has a statement in the fixture that gets it; a field is unfolded only of its own structure, and two fields of a variable are apart only as two of one structure; a statement altered in one constant passes only where the page's order of rows says what was altered; the theorems rest on the standard axioms | `completion/file/bad-line`, `completion/file/bad-item`, `completion/file/reads`, `completion/file/faults`, `completion/fields/unfolds`, `completion/fields/other-structure`, `completion/fields/apart`, `completion/fields/apart-variable`, `completion/fields/not-apart`, `completion/document/exported`, `completion/document/verdicts`, `completion/document/altered`, `completion/document/altered-many`, `completion/document/shortened`, `completion/document/shortened-many`, `completion/document/bundle`, `completion/document/bundle-other`, `completion/document/more`, `completion/document/accepts`, `completion/document/accepts-not`, `completion/document/accepts-other-text`, `completion/document/accepts-unknown`, `model`, `lint/axioms`, `lint/verified`, `lint/no-deps` | M6 |
| D§18.3 | side condition 5: a variable that prints as another type's category letter is reported | `extract/golden/Semantics` (`Stlc.size_pos`) | M5 |
| D§18.4 | the bundle records each view read back, its problems or an empty list, and no entry for a view not read back; `check` warns at typeset blocks only, for the view they show | `extract/golden/Notation`, `extract/golden/Semantics`, `splice/golden/validation` | M5 |
| D§18.4 | a template that drops a pattern variable is a warning | the `#guard_msgs` test in `extract/test/ExtractTest/Validate.lean` | M5 |
| D§7.5 | `latex_style pattern_matching` and `lists`; case patterns and λ binders renamed when in scope; unused binders `_`; proof λs hidden; constructors shown in patterns; equation binders named by category or parameter, authors' names kept; a λ that destructures its argument written with the pattern as its binder, under either style | `extract/golden/Patterns`, `extract/golden/Semantics`, `extract/golden/Notation`, `e2e/semantics` | M5 |
| D§7.6 | premise conventions | `extract/golden/Semantics`, `e2e/fixture-views` | M5 |
| D§7.6 | an instance binder is a hypothesis when a notation rule writes its class, or its class is in `Prop` with one field, which is then the hypothesis; it is left out otherwise, in the statement views and under `forall` | `extract/golden/Statements`, `e2e/riemann` | M5 |
| D§7.7 | axioms and `sorry` | `extract/trust/direct-sorry`, `extract/trust/custom-axiom`, `extract/trust/classical-axioms`, `extract/trust/sorry-in-proof-chain`, `extract/trust/sorry-in-statement`, `extract/trust/custom-axiom-trust`, `extract/modules/private-sorry-seen` | M2 |
| D§7.7 | dependency cone up to `trusted_prefixes`, with reasons | `extract/trust/cone-sorry`, `extract/trust/cone-partial`, `extract/trust/cone-clean`, `splice/golden/cone` | M3 |
| D§7.7 | the axioms of an inductive type include those its constructors' types depend on (a cycle), and a cone's nodes and the axioms are the same whichever entry asks first | `extract/trust/cycle-axioms`, `extract/trust/axioms-order`, `extract/golden/Basic` | M6 |
| D§7.7 | `stmtHash`: insensitive to binder and universe names, sensitive to meaning, stable across toolchains | `extract/prop/hash-binder-names`, `extract/prop/hash-universe-names`, `extract/prop/hash-sees-constants`, `extract/prop/hash-ignores-mdata`, `extract/hash/sorry-tag-ignored`, `extract/hash/binder-kind-matters`, `extract/trust/same-hash-renamed-binder`, `extract/trust/same-hash-renamed-universes`, `extract/trust/weakened-hypothesis-drifts`, `extract/golden/Trust` | M3 |
| D§7.7 | `sigHash` change alone is a warning | `extract/trust/weakened-hypothesis-same-signature`, `extract/trust/different-sig-renamed`, `splice/golden/drift` | M3 |
| D§7.8 | `[trust].checker`: off unless set, only `con-leche`; the bundle's `checker` verdict is read and survives parse and render; `check` reports `unchecked` on a declined, rejected or missing verdict, once, and not with `--no-checker` | `splice/config/checker-off`, `splice/config/checker`, `splice/config/checker-unknown`, `splice/bundle/checker`, `splice/bundle/checker-accepted`, `splice/bundle/checker-round-trip`, `splice/bundle/checker-verdict`, `splice/golden/checker` | M6 |
| D§7.8 | `build` runs `leanexport` and `con-leche` alongside the extractor and records the acceptance; `check` reads the kept verdict when the development is unchanged; `--no-checker` leaves the bundle without one | `e2e/checker` | M6 |
| D§8 | bundles are deterministic: sorted keys, no timestamps; the same on every toolchain, but for the golden files a toolchain has of its own | `extract/json/sorted`, `extract/golden/Basic`, `extract/golden/ModuleSys`, `extract/golden/Trust` | M2 |
| D§8 | bundles contain no absolute paths, user names, URLs or commit hashes | `extract/golden/Basic`, `splice/bundle/absolute-path` | M2 |
| D§8 | bundles are read and checked against the rules of `schema/bundle.schema.json`; golden bundles validate against the schema | `splice/bundle/parses`, `splice/bundle/schema-version`, `splice/bundle/absolute-path`, `splice/bundle/missing-views`, `splice/golden/bundle-errors`, `lint/bundle-schema` | M1 |
| D§8 | a view that fails to render is recorded in `errors`, and is an error only if requested | `extract/golden/Basic`, `splice/golden/failures` | M2 |
| D§18.4 | the bundle's environment (docs/verified-extraction.md, phase J): exported with the transcript, it survives the file round trip and reads back with no Lean at hand, each key's declaration among its constants; the audit writes it again from the development and finds it as written; a constant given another's type, a rule's template changed and a key said to state another's declaration are reported; the transcript asked again (the audit's check 3: each view the replay computes run with Lean answering) agrees, and a judgement's answer changed, a judgement left out and a view's text changed are reported; the verdicts computed again (check 4) agree, and a verdict's `sorry` flipped and an axiom added to its list are reported; the kernel accepts the development's constants again (check 5) and refuses them with a forged theorem among them | `extract/environment/written`, `extract/environment/round-trip`, `extract/environment/reads`, `extract/environment/audit-agrees`, `extract/environment/tampered-constant`, `extract/environment/tampered-rule`, `extract/environment/tampered-statement`, `extract/environment/transcript-agrees`, `extract/environment/tampered-judgement`, `extract/environment/missing-judgement`, `extract/environment/tampered-text`, `extract/environment/verdicts-agree`, `extract/environment/tampered-sorry`, `extract/environment/tampered-axioms`, `extract/environment/recheck-agrees`, `extract/environment/recheck-forged` | M6 |
| D§8 | the bundle is a Lean type, of which the file is the JSON: an extractor's bundle survives parse and render byte for byte; both packages require the module from the bundle package | `splice/bundle/round-trip`, `extract/audit/round-trip` | M6 |
| D§8 | the table of terms: a term interned into it and decoded again is the term it was (closed terms, a `let`, literals, a projection, universe parameters; a term over a scope, as its binders; a hole, with its type); names read back as written | `extract/record/round-trip/app`, `extract/record/round-trip/lambda`, `extract/record/round-trip/pi-implicit`, `extract/record/round-trip/let`, `extract/record/round-trip/have`, `extract/record/round-trip/string`, `extract/record/round-trip/proj`, `extract/record/round-trip/const-levels`, `extract/record/scope`, `extract/record/hole`, `extract/names/round-trip`, `extract/names/plain`, `extract/names/numeric-component`, `extract/names/escaped-digits` | M6 |
| D§9.1 | `leanblock`, `\leaninline`, `\leanref`, `\leancheck`, `\leanindex` are recognised | `splice/scan/forms`, `splice/scan/options`, `splice/scan/check-keys`, `splice/golden/basic` | M1 |
| D§9.1 | block options: `include`/`exclude` and the theorem modifiers (`show`/`hide` are not implemented) | `extract/golden/Semantics`, `splice/golden/basic` | M5 |
| D§9.1 | `unfold`: a named proposition is shown unfolded under its binders, in `math` and `prose` and with `forall`; a head a rule writes (`≠`) is kept | `extract/golden/Statements`, `e2e/riemann` | M5 |
| D§9.1 | `claim`: the `sorry` of a claim is a warning on its block and its `\leancheck`, an error on an item without the option; a sorried cone is still an error; a proved claim warns of nothing | `splice/golden/claim` | M6 |
| D§9.2 | alias options `label`, `repeat_suffix`, `template`, `comment`; a key's spaces and non-ASCII characters in a label | `splice/golden/aliases`, `splice/config/label-key` | M5 |
| D§10.1 | definitions of imprimatur's macros are not uses | `splice/golden/definitions` | M5 |
| D§10.1 | conditionals: blocks in branches that are off (`\iffalse`, `\newif` switches) are maintained but not typeset; the document inventory | `splice/golden/conditionals`, `splice/golden/aliases` | M5 |
| D§9.2 | aliases map existing environments onto `leanblock` | `splice/config/alias-slots`, `splice/golden/basic`, `splice/golden/positional-slots` | M1 |
| D§9.3 | blueprint `\lean{…}` read as check-only references; `\leanok` cross-checked | `splice/golden/blueprint` | M3 |
| D§9.3 | `--blueprint-compat` writes `\lean{…}` | — | M6 |
| D§9.4 | a document compiles with `imprimatur.sty` (pdflatex and lualatex) and shows the spliced content | `e2e/minimal`, `e2e/sidecar` | M2 |
| D§9.4 | with hyperref, a notation's symbols, `\LeanConst` and `\LeanMathConst` link to the constant's row in the index of notation, known from the aux file; `\usepackage[tooltips]{imprimatur}` adds the type as a tooltip (pdfcomment) | `e2e/semantics` | M6 |
| D§9.5 | slots keep their text by id; slot edits are not hand edits | `e2e/semantics`, `splice/slots/merge`, `splice/checksum/ignores-slot-text`, `splice/prop/slot-preservation`, `splice/prop/edit-detection`, `splice/golden/slots`, `splice/golden/unicode` | M1 |
| D§9.5 | orphaned slots are dropped with their text printed; `--rename-slot` | `splice/slots/orphans`, `splice/slots/rename`, `splice/golden/slots` | M1 |
| D§9.5 | slots still holding the defaults recorded in `dflt=` take new defaults; edited ones keep their text, and a changed default is reported once | `splice/golden/slot-defaults`, `splice/golden/slots`, `splice/prop/slot-preservation` | M6 |
| D§9.5 | slots declared by position; `migrate-slots` | `splice/slots/found`, `splice/slots/outer`, `splice/golden/positional-slots`, `splice/golden/migrate-slots` | M1 |
| D§10.1 | `scan` follows `\input`, `\include`, `\subfile`, skips comments, `\verb` and `verbatim`; malformed markup is an error with a position | `splice/scan/inputs`, `splice/scan/comment-skipped`, `splice/scan/verb-skipped`, `splice/scan/verbatim-skipped`, `splice/scan/unclosed-block`, `splice/prop/scanner-robustness`, `splice/prop/scanner-truncated`, `splice/golden/basic`, `splice/golden/comments-verbatim`, `splice/golden/macro-args`, `splice/golden/parse-errors`, `splice/golden/outside` | M1 |
| D§10.2 | `apply` refuses output that doesn't scan back to what it built, or that applying again would change | `splice/golden/unstable-output` | M6 |
| D§10.2 | `apply` is idempotent, changes nothing outside regions, `sum=` and `dflt=`, and touches only changed files | `splice/prop/idempotence`, `splice/prop/locality`, `splice/prop/fixed-point`, `splice/golden/basic` | M1 |
| D§10.2 | checksums normalise line endings and trailing whitespace | `splice/prop/normalisation`, `splice/normalize/crlf-and-trailing`, `splice/golden/crlf` | M1 |
| D§10.2 | hand edits are refused without `--force`; nothing is written when there is an error | `splice/prop/edit-detection`, `splice/golden/hand-edit` | M1 |
| D§10.2 | missing keys are errors; `--keep-stale` | `splice/golden/failures` | M1 |
| D§10.2 | writes keep line endings and encoding | `splice/golden/crlf`, `splice/golden/unicode` | M1 |
| D§10.3 | `check` reports stale blocks, with `--diff` | `splice/diff/lines`, `splice/golden/slots`, `splice/golden/positional-slots` | M1 |
| D§10.3 | `check` reports broken references | `splice/golden/failures` | M1 |
| D§10.3 | `check` reports untrusted results (splicer side; the extractor fills in the data in M2) | `splice/golden/failures` | M1 |
| D§10.3 | `check` reports drift; `accept` records the new hash | `splice/golden/drift` | M3 |
| D§10.3 | `check` warns of a typeset block in a view of the project's own, and of a macro of generated content that the document defines again, unless the configuration lists it; a commented-out definition is none | `splice/macros/uncommented`, `splice/golden/vouch` | M6 |
| D§10.3 | `check` warns of undefined macros and orphaned slots | `splice/macros/defined`, `splice/macros/loaded`, `splice/golden/macros`, `splice/golden/slots`, `lint/std-macros` | M6 |
| D§10.3 | `check` exit codes: non-zero on anything but warnings | `splice/golden/failures`, `splice/golden/config-errors`, `splice/golden/slots` | M1 |
| D§10.4 | `strip` removes markers and keeps generated content | `splice/slots/unwrap`, `splice/prop/strip`, `splice/golden/strip` | M1 |
| D§10.5 | comparator manifests, including `@challenge` entries | `splice/golden/manifests`, `extract/manifests/challenge-keys`, `extract/manifests/challenge-statement-matches`, `extract/manifests/unknown-challenge`, `extract/golden/Manifests` | M3 |
| D§11 | profiles `relative` (default), `url`, `none` for `\leanref` and the `meta` view | `splice/tex-escape`, `splice/config/url-needs-template`, `splice/golden/refs`, `splice/golden/meta-source` | M1 |
| D§11 | `src=` on blocks, inline items and `\leancheck` under `url`, and `srcbase=` on a block whose rows link (`\LeanSourceRef`, the index views): written with the commit, never stale in `check`, removed under the other profiles; typeset as links by `imprimatur.sty` (#122) | `splice/golden/source-links`, `extract/index/golden`, `e2e/source-links` | M6 |
| D§11 | a dependency's declarations link into their own repository: the bundle names the package, the template comes from the Lean project's manifest (GitHub) or the profile's `packages` table, and `srcbase=` carries a base per package the rows name | `extract/source/packaged-path`, `extract/source/unpackaged-path`, `splice/links/manifest-github`, `splice/links/manifest-configured`, `splice/links/manifest-unlinked`, `splice/links/template-package`, `splice/links/template-unknown-package`, `splice/links/template-project`, `splice/links/srcbase-packages` | M6 |
| D§18.4 | `validate = "error"` makes an unfaithful rendering an error; a template that shows a variable twice reads as one child, or `?` when the two differ | `splice/config/validate-error`, `splice/config/validate-bad`, `extract/validate/repeated-var`, `extract/validate/repeated-var-mismatch`, `e2e/semantics`, `e2e/riemann` | M6 |
| D§11 | `check --anonymous` | — | M6 |
| D§12 | `show` prints one key's renderings and problems, fails on a missing key, and writes nothing | `e2e/show` | M6 |
| D§12 | `audit` judges the last bundle's records again and exits 0 when all agree, writing nothing but the requests | e2e (every example's audit step) | M6 |
| D§12 | every command in the table exists and prints usage | — | M6 |
| D§13 | the supported toolchain range is declared once and enforced: versions parse and order as `lean-toolchain` writes them, the range is inclusive at both ends, `toolchain install` refuses a toolchain outside it before it copies or builds, naming the range and `IMPRIMATUR_ANY_TOOLCHAIN=1`, and `--version` names the range; the extractor is built with a toolchain in the range on every toolchain of the CI matrix | `splice/toolchain/parse`, `splice/toolchain/parse-plain`, `splice/toolchain/parse-prefixed`, `splice/toolchain/parse-nightly`, `splice/toolchain/to-string`, `splice/toolchain/order-rc-before-release`, `splice/toolchain/order-rc-numbers`, `splice/toolchain/order-numbers`, `splice/toolchain/supported-text`, `splice/toolchain/supported-ends`, `splice/toolchain/supported-inside`, `splice/toolchain/unsupported-below`, `splice/toolchain/unsupported-above`, `splice/toolchain/refused`, `splice/toolchain/refused-nightly`, `splice/toolchain/accepted`, `splice/toolchain/install-refused`, `splice/toolchain/install-refused-names-override`, `extract/version/supported`, `extract/version/supported-text`, `e2e/unsupported-toolchain` | M6 |
| D§13 | every place the code states its version names one version, and a release tag must match it | `lint/version` | M6 (lint) |
| D§13 | a change's changelog entry is a file of its own in `changes/`, a list item and what is indented under it, and `CHANGELOG.md` has one `Unreleased` section for a release to fold them into | `lint/changelog` | M6 (lint) |
| D§13 | the same fixture gives the same bundle on every toolchain, apart from `producer` and the golden files a toolchain has of its own | `extract/golden/Basic`, `extract/golden/ModuleSys`, `extract/golden/Trust` | M2 |
| D§13 | the same declaration has the same `stmtHash` on every toolchain that elaborates it to the same term | `extract/golden/Trust`, `extract/golden/Basic`, `extract/golden/Manifests` | M3 |
| D§13 | the splicer accepts the current and previous bundle schema | `splice/version/schema`, `splice/bundle/schema-version` | M1 |
| D§14 | testing (this file) | — | n/a |
| D§14 | the run time of every e2e build, and of papers/con-leche, folded to one line per paper, logged nightly and charted (docs/ci-timing.md) | `e2e/con-leche` | M6 |
| D§15 | repository layout; the root package is the extractor read from `extract/`, with no `[[require]]` | `lint/root-package` | M6 |
| D§16 | adoption in the motivating projects; each is checked in its own repository, so that imprimatur's tests need nothing outside this one | — | n/a |
| D§17 | roadmap | — | n/a |
| D§18.1 | what a document claims | — | n/a |
| D§18.3 | correctness: faithful rendering (Theorem 2) | — | n/a |
| D§18.5 | the trusted base | — | n/a |
| D§19 | open questions | — | n/a |
| D§A | claims still to check | — | n/a |

The test harness has its own checks (`testkit/harness/counts`,
`testkit/gen/splitmix-pinned` and so on), which aren't listed here because
they test the tests.
