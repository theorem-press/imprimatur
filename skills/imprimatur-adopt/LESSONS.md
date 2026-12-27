# Lessons from running imprimatur-adopt

The skill reads this file first. Newest runs first. Each lesson is an
instruction: what to do, when, and why. Lessons that changed SKILL.md say so.

## Lessons

0. **Index the whole repository before concluding anything is absent.**
   (SKILL.md Phases 1 and 1b since the correction of run 1.) A repository
   can hold several developments of one paper. Index every Lean source
   (not only the directory named after the paper), then grep the index for
   the paper's key terms and for its labels and title words, and list every
   directory where they occur. Look for a declaration that states each main
   theorem, by its shape (`Consistent T → Consistent T'`), across the whole
   index. *Why:* run 1 searched only `OAI/SetTheory/PartitionPrinciple/`
   and reported Theorem 1.1 "not formalised" and the paper's machinery
   "absent". A sibling, `OAI/SetTheory/PartitionConsistency/`, follows the
   paper's proof, and `main_consistency` states Theorem 1.1 exactly; its
   docstring even cites the paper's label `thm:main-consistency`. A
   repository-wide index (3.5 million lines here) is cheap to build and grep.
1. **Triage before matching statement by statement.** (Phase 1b in SKILL.md
   since run 1.) Before matching every statement, spend a few minutes on three
   signals: does the Lean cite the paper (theorem numbers or titles in
   docstrings or names)? Does the main theorem match? Do the paper's key
   terms (the objects its proof is built from) occur in the Lean's names? If
   the main theorem differs and the key terms are absent, the Lean is an
   independent formalisation: classify the main results only, report that,
   and match the rest only if the user asks. *Why:* in run 1, four agents
   spent about 400k tokens to find no exact match among 35 statements, which
   these signals predicted in minutes (0 docstrings, 0 hits for "monoid",
   "diagram", "probe", and a known gap in the main theorem).
2. **The same property of a different object is "different", not "exact".**
   (SKILL.md Phase 2 since run 1.) A Lean theorem that proves the paper's
   property of the Lean's own construction (its model N, its row set) does not
   prove the paper's statement about the paper's object (W, A). *Why:*
   subagents classified Props 3.7 and 3.8 as exact on these grounds.
3. **Check the direction of quantifiers over generics and models.** "For some
   generic below each condition" is weaker than "for every generic"; "for
   transitive models" is weaker than "for every countable model". *Why:*
   Prop 3.9 was reported exact but holds only for some generic.
4. **Look for results the headline proof discards.** A destructuring pattern
   such as `_reflection` in the main proof, or a conjunct proved inside and
   not stated, shows what the Lean proves beyond its headline theorem: report
   it as something the Lean authors could export. *Why:* run 1 found two of
   Theorem 1.2's missing conclusions this way.
5. **Set a generated statement off from the prose,** with an alias that wraps
   it (`wrap = "quote"`, `\leanblockalias{leanstatement}{quote}`), and give
   such blocks an empty title (`{key}{}`): the title is passed to the wrapping
   environment as an optional argument, and `quote` prints it. (SKILL.md
   Phase 4 since run 1.)
6. **Reuse the repository's notation.** If the repository already has an
   imprimatur notation module (for a catalogue or another paper), start from
   it and switch it to the paper's macros. *Why:* run 1 had a working module
   for the main theorem in `imprimatur/PartitionTeX.lean`.
7. **Subagents report confidently; verify before acting.** Read the Lean
   statement of every match a subagent calls exact, stronger or weaker
   before converting it. *Why:* three of run 1's "exact" verdicts were wrong.

8. **In a template, put a space after a control word before a hole:**
   `\pounds #y`, never `\pounds#y`. The emitter concatenates the hole's text
   on, so `\pounds#y` becomes `\poundsy`, which TeX and the read-back parser
   both take as one macro: every formula using it fails to read back
   (`not validated`) and `check` warns of an undefined macro. *Why:* run 2's
   first build had 19 unvalidated formulas from this one cause.
9. **Give a postfix rule a precedence** (`#x^{+}` with `prec := 1000
   assoc := none`), so that a prefix rule applied to it is parenthesised:
   `£(x⁺)` and `(£x)⁺` read alike otherwise, and `check` says `ambiguous`.
10. **Do not override a core operator to add `break`**: a project rule
    `(a : Int) - b => "#a - #b"` does not displace the pack's rule from the
    read-back grammar, so every subtraction reads two ways. Write the same
    symbol as different text, `#a \mathbin{-} #b`, which typesets identically
    and reads only by the project rule.
11. **A structure instance needs a rule per shape** (`{ employment := e,
    interest := i } : Person`): the fields left at their defaults are part of
    the elaborated pattern, so one rule covers one set of non-default
    fields. The most specific pattern wins where shapes overlap. A record
    with no rule falls back to `\LeanMathConst{Person.mk}` with every field.
12. **A projection of a computation can be written as one function of its
    argument**: `(personCalc p2025 Reading.hmrc x {}).liability =>
    "\mathit{IT}(#x)"`, with a general-reading variant `\mathit{IT}^{#r}(#x)`;
    the nested pattern wins over the bare projection rule, and typed read-back
    tells `IT(x : Person)` from `IT(h : Household)` written alike.
13. **Edit slot texts brace-aware.** A gloss may contain `\LeanCodeInline{…}`,
    so a regex `\{[^}]*\}` cuts it short and leaves a stray brace: the block
    then counts as hand-edited and `build` refuses it until `--force KEY`,
    which keeps the other slots. Scan to the matching brace instead.
14. **Wide displays: the math view breaks only at rules marked `break`** (the
    pack's relations and connectives, not `+`), and the prose view never
    breaks inside a formula; TeX's own breaks in inline math need
    `\emergencystretch` (3em) to be taken. A definition whose sum of three
    band terms does not fit needs shorter notation (a slice `‖t‖_lo^hi` for
    `overlap 0 t lo hi`) rather than a font change; a theorem whose single
    operand is wider than a line is best shown in the `lean` view.
15. **Lean docstrings reach the index of notation as glosses**, cut at the
    first sentence, which for legal text ends at "s." of "s. 35"; with
    Unicode TeX may not know (`⌈ ⌉ −`, now mapped in `tex/imprimatur.sty`).
    Edit the slots, and check `pdflatex`'s log with `grep -a`: the log is
    binary to `ugrep` once it holds such characters, and a silent `grep`
    hides every error.
16. **Parallel shell calls share one working directory**: a `cd` in one
    moves the others mid-command. Use absolute paths in every call.
17. **Publish the PDF with the public profile, and link to where the Lean
    lives.** A paper whose statements come from Lean should ship with every
    statement linked to its declaration (`imprimatur build --profile public
    --commit SHA`, then typeset, then `imprimatur build` again so that the
    committed source holds no URL). When the host is a copy of another
    repository's development, point `url_template` at that repository and
    give `--commit` the commit it was copied at: the links then resolve
    today, before the copy is pushed anywhere, and land on the declaration
    as its authors published it. Check a sample: the line each `src=` names
    must hold the declaration (`git show SHA:path` in the source clone), and
    a `curl` of two URLs must return 200.
18. **Two developments in one document need disjoint TeX.** Reading back
    does not tell constants apart by their types: a formula over a `Person`
    reads correctly through the model's `T` and a typed layer's `T` alike,
    and is ambiguous. Worse, reading back keeps two readings at most, so a
    third rule sharing a text (`+`, `£`, `x⁺`) makes the *model's* formulas
    fail as "a reading was dropped". Give the second development its own
    face (`\mathsf{T}`) and spell every shared symbol differently in TeX
    (`\tpounds`, a macro for `\textup{\pounds}`, for `\pounds`, `\lVert` for `\|`, `\mathsf{+}` for
    `+`, "otherwise" for "else"): same glyphs, one reading each. Leave the
    core `+`, `-`, `·`, `≤` to the core rules, which read at any type.
19. **Heterogeneous instances do not read back under the core rules.** A
    project's `HDiv Pence Pence Int` or `HMul Int Pounds Pounds` renders
    through the core `/` and `·`, but the reading is typed homogeneously and
    reported "not well typed". Give such an operation its own rule
    (`\frac{a}{b}` for a ratio), or, better, a named definition
    (`percent a pct`) with a template that says what it does.
20. **Dot notation on an `abbrev` needs the structure's namespace.** With
    `abbrev Pence := Amount .pence`, `x.ticks` looks for `Amount.ticks`, not
    `Pence.ticks`; and `namespace Params` inside `UkTax.Typed` makes
    `UkTax.Typed.Params.pa`, which `p.pa` does not find. Define accessors in
    the structure's own namespace, with names that do not clash with its
    fields (`rateBasic`, not `basicRate`).
21. **Transporting a theorem to a wrapper type: unwrap by `simp` lemmas, not
    by definitional unfolding.** `exact Amount.ext (orig …)` works when the
    wrapper unfolds by projections alone, but hits "maximum recursion depth"
    or a heartbeat timeout where an `if` or a large computation
    (`personCalc`) sits inside, since `isDefEq` tries to evaluate it. One
    `@[simp] val_f : (f x).val = f₀ x.val := rfl` per wrapper and a tactic
    `transport h := apply Amount.ext; simp only [val_*]; exact h` is uniform
    and evaluates nothing.
22. **Docstrings reach the index cut at the first full stop**, so a first
    sentence that opens "s. 35(1): …" or "ITEPA 2003 s. 681C: …" leaves the
    gloss "s" or "ITEPA 2003 s". Write the statute at the end of the sentence
    with "section", or set the slot by hand. A rebuild keeps the kept slot
    text, so fixing the docstring afterwards does not refresh the gloss
    without `--force` on the block, which also discards every hand edit.

23. **After every build, grep the blocks for `\LeanMathConst`.** A type
    constructor with no rule (`Prod`, `Option`) prints as a bare constant in
    a `grammar|display` of a structure, and `validate = "error"` does not
    say so: grammar and clauses displays are computed over the transcript and
    never read back. Give each constructor a rule (`Prod α β => "#α \times
    #β" prec := 35`, `Option α => "#α^{?}"`), as `List α => "#α^{*}"`
    already has one. *Why:* run 3's `State` display shipped `Prod` and
    `Option` in its field types with `check` clean.
24. **Every type the prose names needs a block that defines it.** An
    `abbrev` (`Trail := List Event`) has no grammar; a `clauses` display of
    it gives the row `t ∈ Trail ≜ Event*`, once the type has a
    `latex_category` (without one the row has no metavariable). Check by
    listing the `latex_notation T => \mathit{T}` rules and finding each
    `T`'s block. *Why:* run 3's section "Trails" described the trail in
    prose and defined every other type but it.
25. **Renaming a Lean declaration renames its slot: use `--rename-slot
    OLD=NEW` on the next build.** `build` warns and names the option; a
    build without it drops the author's slot text and takes the docstring
    default. *Why:* run 3 renamed a field `done` to `ended`, saw the
    warning after the fact, and kept the text only because the docstring
    happened to match.
26. **A slot's text may appear twice: in the display and in the index of
    notation's gloss** (`\leanslot{KEY}{…}` and `\leanslot{KEY/0}{…}`).
    Replace by the exact `\leanslot{KEY}{…}` and assert one match; a
    replace-all changes the gloss too. (Lesson 13 says how to find the
    closing brace.)
27. **A display description wider than half the line wraps flush right,**
    often leaving one word on its own line. Shorten the slot in the `.tex`
    (it survives rebuilds), not the docstring, and keep the fuller sentence
    in the index gloss. Render the page (`pdftoppm -r 70 -png -f N -l N`)
    and look: the log says nothing about it.
28. **A state flag has three faces, and they come from three places:** the
    field's name in Lean, the template of its update rule (`S[done]`) and
    the template of its premise rule ("S has not ended"). Grep the notation
    module for every rule on the state (`State.`) and read the templates
    side by side; use one word for all three (field `ended`, `S[ended]`,
    "has ended"), and name the predicate once (`quiescent` in the Lean's
    hypotheses as in its definition, not `settled`). *Why:* run 3's rules
    wrote `S[done]` beside "has not ended" until the user asked.
29. **A generated block can be moved as a unit.** Cut from `\begin{…}[sum=…]`
    to `\end{…}` with the prose that introduces it and paste it elsewhere;
    `check` stays clean, since blocks are keyed, not positioned. A new block
    is written empty and `build` fills it.
30. **No `cd` in a batch of parallel shell calls** (lesson 16, stronger). It
    was known and still cost an edit: the `cd` of one call moved the
    others, and a Python edit failed with "no such file", noticed only
    because the awk after it printed nothing. Absolute paths in every
    command, and no `cd` at all.
31. **A declaration map kept by the authors is a candidate list, not a
    verdict.** (SKILL.md Phase 1b since run 4.) Start from it: it saves most
    of Phase 2's search. Then read every listed declaration: in run 4 the map
    listed a weaker declaration for one lemma (some bound, not the bound n),
    listed proof steps and definitions beside the statement, and called two
    results "ordinary" that had Lean counterparts in modules outside the build.
32. **Check that every candidate's module is built.** A counterpart in a
    module no target imports has no `.olean`, so imprimatur cannot use it
    until the authors add it to the build. Report it; do not build it
    silently into their project.
33. **`\leanblockalias` always takes two arguments:** `{name}{}` when the
    alias has no wrap. With one, the next line is taken as the wrap and
    LaTeX stops at "Missing \begin{document}". (SKILL.md Phase 4 says so
    since run 4.)
34. **Try to generate every exact or stronger result before settling for
    `\leancheck`.** Run 4 first generated only the two headline theorems,
    judging the rest "internal machinery". Asked to try harder, it generated
    13 more in about an hour with some 35 rules, most of them the paper's own
    words ("w is a witness of I", "I is absorbing") or symbols (I_term,
    P_I(B) ⊨ Pre_I φ). A result stays with `\leancheck` only for a reason
    that can be named: its objects have no notation in the paper, its label
    is cited for part of it, it holds only by composing theorems, or a rule
    cannot match its terms (lesson 41). `\leancheck` takes several keys when
    one lemma is proved by several declarations.
35. **"There is a procedure D such that …"**: keep the head by hand
    ("… such that the following holds.") and generate the rest, with the Lean
    definition rendered as `D`. The Lean names the procedure, so the
    statement is stronger than the paper's existential, never weaker.
36. **Show a partial result's Lean evidence in the paper's words, not as
    Lean code.** Run 4 first used the `lean` view for these blocks, reasoning
    that their objects had no notation. That held for one lemma only; the
    other two used objects the paper already names (Growth(C), ⊨_fin,
    "witness", "absorbing"), and ten rules made them read as the paper does,
    validated, a page shorter. Write the rules in words where the paper uses
    words. Never give a Lean notion the paper's name for a stronger notion:
    `PrefixGood` is not the paper's "good prefix", and that difference was
    the gap being reported. Where the objects really have no notation, write
    sentences and tie each to its theorem with `\leancheck`.
37. **Read the authors' build script before promising the paper builds.**
    Run 4's builder copied only the `.tex` into a scratch directory, hashed a
    fixed list of inputs and failed on any overfull box or missing glyph.
    Typeset with their engine (Tectonic, which is XeTeX: `imprimatur.sty`
    works) and grep the log for exactly the markers it rejects.
38. **Wait for `imprimatur toolchain install` to finish before `show` or
    `build`.** Started in parallel, `show` found no extractor and built its
    own: three minutes, twice the work.
39. **Phrases in inline math do not break.** A prose-view formula like
    `\text{some witness of } #I \text{ has a safe cyclic continuation}` is
    one unbreakable box. Split it into words joined by `\allowbreak\ `
    (the space after the break, so TeX drops it at a line start; inside
    `\text{ …}` it indents the next line), and set `\emergencystretch` in
    the block's wrapping environment only: set globally, it re-broke one of
    the authors' paragraphs. Read-back accepts both.
40. **A block's own `label` option does not reach its alias's template.**
    `[label=eq:x]` on a block is ignored by `apply` (the template's
    `{label}` is filled from the alias's `label` pattern only), so a
    generated display that must keep the paper's equation label needs an
    alias per label, with `\label{eq:x}` written in its template. A display
    after the paper's own lead-in sentence also needs
    `\vspace{-\baselineskip}` at the head of the template (half that for a
    display of two lines): the block ends the paragraph, and the equation
    then opens an empty line.
41. **A variable applied to arguments cannot be a pattern** ("a pattern must
    have a constant at its head"). A family of languages `P : V → Word →
    Prop` applied as `P x w` cannot be written w ∈ P_x, so a result whose
    conclusion is such an application keeps its text with `\leancheck`.
    Rules that drop a variable from their template are warned about; keep
    every variable, as a subscript if the paper leaves it implicit.
42. **Generated prose inside a theorem environment needs a loose wrapper.**
    A long name such as TerminalWitnessCheck(I) leaves no break that fits;
    wrap the inline alias in an environment that sets `\sloppy` and ends
    with `\par`, so the setting is in force when the paragraph is broken.
43. **A rule that writes a definition by its meaning is a claim to review.**
    Read-back validates the notation's syntax, not that `∃ a, b, z, r. u = a
    z, …` is what `Normal` means. List such rules in the report for the
    authors to check against the definitions.

## Runs

### Run 4, 2026-12-15: *Deciding subtype entailment for bottom, top and binary product*

- **Paper:** 34 pages, 30 results (25 mapped to Lean by the authors, 5
  "ordinary"), 2,601 lines of hand-written TeX built with Tectonic.
- **Lean:** `lean/Subtail`, core Lean v4.33.1, 133 files, 3,174
  declarations indexed; builds in 2.5 minutes. External mode.
- **Outcome:** 2 generated (Theorems 1.1 and 1.2, stronger: the Lean names
  the procedure); 18 tied by `\leancheck` (13 exact, 5 stronger); 3 partial
  with the Lean statement shown (6.1, 10.2, 13.3); 2 different (14.1, 14.4:
  Lean's totalized labelled trees, not the paper's partial trees); of the 5
  ordinary results, 3 absent and 2 with counterparts outside the build.
  `check` clean; 214 labels unchanged; 34 to 36 pages; the authors' own
  LaTeX checks pass.
- **Cost:** about an hour. Phase 2: three parallel subagents, about 370k
  tokens, three minutes; their verdicts held except three I downgraded to
  partial or different. Each `imprimatur build` took 2 s once the extractor
  was cached.
- **What was hard:** lessons 31–39; nothing in the Lean itself. Revised
  on the user's question: the partial results' evidence moved from the
  `lean` view to prose (lesson 36), 36 pages to 35. Revised again on
  "try harder": 15 of 30 results generated, not 2 (lessons 34, 40–43); 36
  pages.
- **Skill changes:** Phase 1b starts from an authors' map; Phase 4 gives
  `\leanblockalias` its two arguments.
### Run 3, 2026-12-14: *The ABDA audit trail, checked in Lean* (editing a note that already uses imprimatur)

- **Paper:** a 16-page note in `bayesian-workflow-agent/trail`, 52 blocks
  (grammar and clauses displays, six `rules` figures, 10 theorems, 9 facts
  by `decide`, an index of notation and of provenance), external mode on a
  dependency-free host, Lean v4.35.0. Written by an earlier session; this
  one built and edited it.
- **Work:** build from a fresh checkout (host 9 s; the extractor rebuilt
  in 2.5 min because the imprimatur checkout had changed; `check` clean);
  a new `grammar|display` of the `State` structure and a `clauses` display
  of the `Trail` abbreviation; a block moved above the phases; a Lean
  field renamed (`done` to `ended`) and hypotheses renamed (`settled` to
  `quiescent`) so the rules use one word per notion; eleven slot
  descriptions shortened so no display wraps a lone word.
- **Outcome:** `check` clean throughout, 16 pages, no overfull line.
- **What was hard:** lessons 23–30. Nothing in Lean; everything was at the
  seam between the Lean's names, the notation's templates and the paper's
  slots.
- **Skill changes:** the closing paragraph of SKILL.md, which said that a
  paper already using imprimatur needs no skill, now points to the
  editing checklist below the phases; lessons 23–30 added here.

### Run 2, 2026-11-28: *What the UK income tax model proves* (a new note, not an adoption)

- **Paper:** written from scratch for `examples/uktax` of imprimatur, 15
  pages, 41 theorems and 11 definitions generated, 8 `\leancheck`
  sentences; the model is Lexifina's `lean-proofs/official-checks/uk-model`
  (lexifina/global-law, commit 6e265add), 2,900 lines, core Lean v4.35.0,
  copied as the example's host (external mode).
- **Outcome:** every theorem of `Theorems.lean` about the tax stated:
  35 in the `prose` view, 11 as `math` displays, 2 in the `lean` view (their
  operands wider than a line); 155 formulas, all validated, `check` clean,
  `validate = "error"`; PDF with no overfull line.
- **Cost:** about two hours. The host built in 30 s; each `imprimatur build`
  took 3 s once the extractor was cached. The time went to notation (five
  rounds) and to TeX width problems (four rounds), not to Lean.
- **What was hard:** lessons 8–16. Phases 1–2 did not apply (no paper to
  match); Phase 3's advice carried over as it stands.
- **Skill changes:** none to SKILL.md; lessons 8–22 added here. 17 after
  the user asked for the links the other examples' PDFs carry; 18–22 after
  they asked for a typed layer (`UkTax/Typed.lean`, 58 theorems transported
  from the model's, the closed form re-defined in unit-carrying types and
  proved equal) and for it to be stated in the note. The typed section cost
  about two hours, most of it on reading back (lessons 18–19): the typed
  and untyped developments share a subject, so every shared text was two
  readings.

### Run 1, 2026-10-21: *The Partition Principle does not imply Choice*

- **Paper:** 44 pages, 35 statements (6 theorems, 23 lemmas, 4 propositions,
  2 remarks), 3,366 lines of TeX.
- **Lean:** `lean/OAI/SetTheory/PartitionPrinciple/`, 943 files, 12,408
  declarations, no docstrings; toolchain v4.34.1, external mode.
- **Outcome:** 0 exact or stronger, 3 weaker, 6 partial, 10 different, 16
  absent. The Lean is an independent formalisation, by another route, of a
  weaker form of Theorem 1.2 (it needs an inaccessible; it omits two
  conclusions, proved inside and not stated). One change to the paper: the
  generated Lean statement after Theorem 1.2, with its gaps named. `check`
  clean; 44 pages and all 190 labels unchanged.
- **Cost:** Phase 2 dominated: four parallel subagents, about 400k tokens,
  three minutes each. Phases 3–6 took a few minutes, reusing the
  repository's notation.
- **What was hard:** knowing early that per-statement matching would find
  nothing (lesson 1); subagents over-claiming exact matches (lessons 2, 3,
  7); a title printed by `quote` (lesson 5).
- **Skill changes:** Phase 1b (triage) added; Phase 2's classes say what is
  not exact; Phase 4 wraps generated statements that follow a weaker
  statement in `quote` with an empty title.
- **Correction (same day).** The run's headline was wrong. It indexed one
  directory only, and missed `OAI/SetTheory/PartitionConsistency/`, which
  formalises the paper's own proof and states Theorem 1.1 exactly
  (`OAI.PartitionConsistency.main_consistency`). Found while generating a
  self-contained statement of the main theorem. The copy now ties Theorem
  1.1 to it with `\leancheck`; the classes for Sections 2–8 must be redone
  against that development. Lesson 0 added; Phases 1 and 1b changed.
