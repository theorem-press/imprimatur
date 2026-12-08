# A constant's type where the reader meets it

*Design for #157, written 2026-12-07 and implemented the same day, with the
differences recorded at the end. The viewer experiment behind it is
[spike S3](spikes/S3-pdf-tooltips.md); what was built is documented in
[blocks.md](blocks.md#links-to-the-index-of-notation).*

## The request

A reader of the PDF sees `IsValue v` or `e ⟶ e'` and wants the type of
`IsValue` or of `Step`, as an editor shows it on hover. The request was for
tooltips. PDF has no hover for text, and the one annotation that viewers show
as a tooltip is shown by Evince, Okular and Acrobat and not by Edge or Chrome
(spike S3). So the hover is an extra, and the affordance has to be built on
what every viewer honours: links, and a table.

What the reader is after is the type at the point where they meet the
constant, with one gesture to get it and one to come back. A link to a row of
the index of notation, and a type column in that row, gives that in every
viewer, in print as a page number, and on screen as a click and the back
button. A tooltip gives it in no gesture where it works.

## What is there already

Three pieces of imprimatur carry most of the work.

- **The index of notation.** The `vocabulary` view (`Views/Index.lean`)
  tabulates every notation rule the document used: the notation as written,
  the constant, and a gloss slot defaulting to the docstring's first
  sentence. With `scope=all` it is the paper's index of notation;
  `examples/semantics` ends with one. The extractor has every constant's
  signature in hand when it writes the row.
- **Source links.** Under the `url` profile each row's constant is
  `\LeanSourceRef{path}{line}{text}`, and the block carries `srcbase=`;
  `imprimatur.sty` makes the link when `hyperref` is loaded and prints the
  text alone when it is not (DESIGN §11). #139 asks for the same on library
  constants. The pattern to copy is this one: the extractor writes a semantic
  macro, the style decides what it becomes.
- **Semantic token macros.** The `lean` view wraps every constant in
  `\LeanConst{…}` (`Views/Lean.lean`, `renderIdent`), bound variables in
  `\LeanBound`, and so on, after agda.sty. The style gives them colour under
  the `colour` option and nothing otherwise. The `math` and `prose` views have
  no such wrapper: a constant with notation is rendered by its rule's
  template (`#e \longrightarrow #e'`), which is a formula fragment with no
  token that names `Step`; a constant without notation is
  `\LeanMathConst{Step}`.

That last point is the crux. In the `lean` view the link is a one-line
change to the style. In the `math` and `prose` views, which is what a paper
mostly shows, there is nothing to attach a link to without changing what the
extractor writes.

## The proposal

Three steps, each useful alone, in this order.

### 1. A type column in the index of notation

The `vocabulary` view gains a column: the constant's type as Lean prints it,
in `\LeanCodeInline`, as the `lean` view prints a signature. For
`examples/semantics` a row becomes

```tex
$e \longrightarrow e'$ & \LeanSourceRef{Stlc/Lang.lean}{143}{\texttt{Step}} & \LeanCodeInline{Tm → Tm → Prop} & \leanslot{Stlc.Step/0}{Small-step reduction, call by value}\\
```

Pieces: the type's TeX from `ConstantInfo.type` through the `lean` view's
printer, with the project's stripped namespaces (`Views.stripName`) and the
same line width limit as `lean` blocks; the column behind an option
`types=true` at first, then the default once the examples' expected output
is regenerated; `docs/views.md` and `examples/semantics` updated. The column
is long for Mathlib's constants (`riemannZeta : ℂ → ℂ` is short;
`DirichletCharacter.LFunction` is not), so the table's third column wraps as
the gloss does, and the gloss column narrows.

This step changes no block but the index, and the reader gets the type in
the paper, printed or on screen.

### 2. Every occurrence links to its row

Each row gets a target, `\hypertarget{lean:Stlc.Step}` through a style macro
`\LeanIndexRow{Stlc.Step}{…}`, and each occurrence of a constant becomes a
link to it. The link is made by the style, so a document without `hyperref`
prints the text alone, as `\LeanSourceRef` does.

*The `lean` view.* `\LeanConst{Step}` already names the constant. The style
redefines it to link when a target exists:
`\LeanConst{#1}` → `\LeanLinkConst{#1}{#1}` with the target
checked by `\@ifundefined` so a constant outside the index is unlinked. No
change to the extractor. The displayed name is the stripped one; the target
has to be the full name, so the extractor writes `\LeanConst[Stlc.Step]{Step}`
when they differ, an optional argument the current style ignores.

*The `math` and `prose` views.* A rule's output is wrapped by the extractor in
a macro naming the rule's head constant:

```tex
\LeanRef{Stlc.Step}{e \longrightarrow e'}
```

The style's default definition is `\newcommand\LeanRef[2]{#2}`: the tex
means what it meant. With `hyperref` loaded and a target defined, it is
`\hyperlink{lean:#1}{#2}`, the link coloured as the document colours links,
or boxless and black so a formula does not turn blue; `hyperref`'s
`hidelinks` is the document's choice. A constant without notation,
`\LeanMathConst{Step}`, takes the same optional argument as `\LeanConst`.

The wrapper and the readback. The `math` view's text is read back and
checked (DESIGN §18, the translation-validation step), so the tokenizer in
`ReadBack.lean` has to see through `\LeanRef{name}{…}` to the fragment it
wraps: drop the macro and its first argument and tokenize the second,
exactly as it drops `\LeanBreak`. The brace-matching for that exists
(`toClose`, used for `\LeanMathCode`). This is a change to the tokenizer,
which is in the trusted base, so it is small and gets a unit test in
`ExtractTest/Unit.lean` beside the `macrosOf` one; the parser theorems in
`SpliceModel` are about tokens and are untouched. The `prose` view's formulas
go through the same readback.

The wrapper and the parser's grammar. A notation whose template is the bare
argument (`#e`, a coercion) renders no token of its own and gets no wrapper;
a wrapper around nothing would link an invisible thing. `applyRule` knows
which rule fired, so the wrapper goes on there, where `indexEvents` is
already pushed.

The splicer's macro check. `\LeanRef` and `\LeanIndexRow` join the list in
`splice/Splice/StdMacros.lean`, as every style macro does.

### 3. Tooltips behind a package option

`\usepackage[tooltips]{imprimatur}` loads `pdfcomment` and makes `\LeanRef`
and `\LeanConst` wrap their text in `\pdftooltip{…}{type}` as well as the
link, with the type text looked up by name. Off by default: the option is
for authors who know their readers use Acrobat or a poppler viewer, and for
authors to check their own paper. `pdfcomment` is only required under the
option, so the default build adds no dependency.

The type text is not written at each occurrence. The index row defines it
once, `\LeanIndexRow{Stlc.Step}{Tm → Tm → Prop}{…}`, and the style writes it
to the `.aux` file as `\label` writes a page number, so the next run has it
at every occurrence. One extra LaTeX run, as for cross-references; the
`imprimatur build` pipeline runs `latexmk`, which does that already.

Camera-ready: form widgets may fail a venue's PDF/A or accessibility check.
The option being off by default, the camera-ready build is unaffected unless
the author turns it on; `docs/trust.md` or the option's documentation says
so.

## The cost: the tex gets harder to read

The spliced tex is the authors' document, and they read it when they edit
around the blocks and in diffs. It is already dense: `\LeanProse{Let $a, b
\in \mathit{Name}$ …}` with `\leanslot` and `sum=` options. Step 2 adds a
wrapper per constant with notation. The theorem "Values are final" from
`examples/semantics` goes from

```tex
\LeanProse{Let $\val \in \mathit{Val}$ and $e \in \mathit{Term}$. Then $\neg (\val \longrightarrow e)$.}
```

to

```tex
\LeanProse{Let $\LeanRef{Stlc.IsValue}{\val \in \mathit{Val}}$ and $e \in \LeanRef{Stlc.Tm}{\mathit{Term}}$. Then $\neg (\LeanRef{Stlc.Step}{\val \longrightarrow e})$.}
```

A third of the characters are now markup, the nesting hides where a formula
ends, and a statement with six or eight constants is hard to read in the
source. Four ways to keep it down; the recommendation is
the first three together.

1. **Short names where they are unambiguous.** The wrapper names the
   constant as the paper names it, with the stripped namespaces, and the
   target in the index resolves it: `\LeanRef{Step}{…}`. Ambiguity
   (`Ctx.swap` and `Tm.swap`) keeps the qualifier, as the index does.
2. **Nothing where the formula has one constant.** Not this; a formula is
   never only one constant in a way the reader could predict. Instead:
   **nothing on the `prose` view's variables and hypotheses**, which name no
   constant, and **nothing on bare templates** (coercions), which is the rule
   above.
3. **A short macro name.** `\LeanRef` is eight characters; `\L` is not a
   candidate (a document may own it), but the style can offer the wrapper
   under a configurable name through `imprimatur.toml`, written by the
   extractor; the default stays descriptive, since a one-letter macro in a
   diff is not more readable, only shorter.
4. **Opt in per block, or per document.** A document option
   `links = false` in `imprimatur.toml` has the extractor write the tex it
   writes today, and `[links]` on a block turns them on for one. A paper
   that wants the index alone (step 1) pays nothing in its source. This is
   the switch that answers the cost directly: the author chooses.

Two things make the cost smaller than it looks. The spliced tex is
generated and regenerated: the authors edit the Lean and the slots, not the
formula, so the markup is read in diffs rather than written. And the `lean`
view already has `\LeanConst{…}` on every constant and nobody has found it
unreadable, because the macro names say what they are.

What is not acceptable is a wrapper that changes the meaning of the tex
without the style: the default definitions of `\LeanRef` and `\LeanIndexRow`
print their last argument, and a document on an older style file gets
"Undefined control sequence", which is why the splicer's macro check and the
style's version line (`\ProvidesPackage`) have to move together.

## Trust

The type text is Lean's own pretty-printing, as the `lean` view is: it is
not read back and not covered by the validation theorems. That is the right
status for an index entry or a tooltip, which show the source's words and
not the paper's notation. The wrapper `\LeanRef` is dropped by the tokenizer
before the readback, so step 2 adds one case to the tokenizer and nothing to
the parser. `docs/trust.md` gets a line for each.

## Not in this design

- **HTML.** Hover is native there, and doc-gen4, Alectryon and Verso use it.
  An HTML rendering of the paper's blocks would be another output of the
  bundle and a project of its own.
- **Library constants' source links** (#139) share the index-row machinery
  and can land with step 1 or 2.
- **Showing the type inline** (`IsValue : Tm → Prop` in the statement) is
  the `lean` view, which exists.

## Order of work

1. Step 1 behind `types=true`; regenerate `examples/semantics` with it on;
   docs.
2. The tokenizer case and its test; `\LeanRef` in the extractor and the
   style and the splicer's list; `links = false` in the configuration;
   regenerate the examples with links on; e2e.
3. The `tooltips` option, with the `.aux` lookup; spike S3's page rebuilt
   from an example to confirm the option's output in Evince.

Each step is a pull request on its own; the first changes no theorem, the
second a trusted function by one case, the third the style alone.

## What was built, and where it differs

All three steps, in one pull request, each a commit. The differences from
the proposal above, each for a reason found in the code:

- **The wrapper goes on a notation's symbols, not around the whole
  formula.** pdfTeX forbids a link inside a link, and a wrapper around a
  rule's output would nest for `IsValue v ⟶ e`; a link around a formula
  that breaks across lines fails too. So `\LeanRef{constant}{…}` wraps each
  literal part of a template that stands alone (balanced, outside another
  part's braces) and carries a letter or a control word; a notation of
  punctuation alone has every part wrapped. Arguments and punctuation are
  outside it, which also keeps the TeX shorter: `$\neg (\val
  \LeanRef{Step}{\longrightarrow} e)$`. A part that cannot go into a
  macro's argument is left alone: one with an alignment (`&`, `\\`), an
  environment, or one of a `\left`…`\right` pair; so is spacing (`\;`),
  and a control space keeps its space. A part that a hole's braces cut,
  `\mathsf{flagged}_{` of `\mathsf{flagged}_{#A}(#g, #ts, #s)`, is not
  balanced, and at first the link went on the one part of that rule that
  was, its closing parenthesis; now the text before a subscript's or a
  superscript's brace is wrapped when it stands alone:
  `\LeanRef{flagged}{\mathsf{flagged}}_{`. A control word's own argument
  (`\frac{#a}{#b}`) is not cut from it: `\LeanRef{..}{\frac}{a}{b}` would
  leave `\frac` without its arguments.
- **A notation that is more than its constant applied to variables shows
  its own signature.** The paper's `flagged_S(G, ts, σ)` stands for
  `Flags.any (readBackWith S G ts σ).2`, and the type of `Flags.any`,
  `Flags → Bool`, said nothing about the notation's holes; a reader took it
  for the notation's type. The index now records the pattern's type as a
  function of its variables, `SortAlgebra → Grammar → Array String → String
  → Bool`, computed by elaborating the pattern with its variables as
  metavariables (`Pat.signature?`), when every type is determined and the
  pattern binds no variable (`∃ x, p` is better told by `Exists`'s type
  than by `Prop → Prop`; `List.cons a l` has `?α` left open). Such a
  notation's links carry the key `constant/hash` (`\LeanRef{Flags.any/3f9a1c}{…}`,
  the hash of the template), under which the row writes
  `\LeanRuleType{key}{signature}` to the aux file; the style links the key
  to the constant's row and shows the signature as the tooltip, or the
  constant's type when none was recorded. The type column of the row shows
  the signature too. A rule headed by the library's constant but listed
  under the project's (`Γ(x) = τ`, an equation) is keyed by the constant it
  is listed under, so that its links find the row.
- **Names are the paper's, not Lean's full names**, escaped as the `lean`
  view escapes them, so that `\LeanRef`, `\LeanIndexRow` and `\LeanConst`
  agree without an optional argument. Two constants that strip to one name
  share a target; hyperref warns of the duplicate.
- **Under the tooltips option, one annotation.** Acrobat gives a link
  annotation the mouse whichever annotation is on top, so a link inside or
  around a tooltip widget shows no tooltip there (S3's addendum). With
  `tooltips`, a constant's symbols are pdfcomment's tooltip widget with a
  GoTo action to the row added, and no link; without the option, the link
  as before.
- **No wrapper for a form that is no constant** (the arrow), nor for a
  notation pack's rule unless an index of the document lists the packs
  (`packs=true`): the index lists packs only on request, and a link to no
  row is noise in the source. With the packs listed, `Re(s)` links and
  shows `ℂ → ℝ`.
- **The switch is `latex_style links := off`** in the notation module, where
  the renderer's other conventions are, rather than a key of
  `imprimatur.toml`.
- **The index's type column is on by default** (`types=false` leaves it
  out), since every expected output was regenerated anyway.
- **The table's columns are a command of the style.** Four columns did not
  fit the paper about imprimatur, whose constants have long names: the
  table with the types is the `LeanVocabulary` environment, whose columns
  are `\LeanVocabularyColumns`, and in the table a constant's name breaks
  after its dots, in its own column and in a type, so a document renews
  the command with those columns `p` columns. (A command is not expanded
  in a `longtable` preamble; the environment expands it first.)
- **The tokenizer strips the wrappers in a pass of its own** (`stripRefs`,
  total, in the shared `ReadBack` module), before the tokens are made; the
  model's theorems take the tokens as given and are untouched.
- **The tooltip's type text travels through the aux file** from
  `\LeanIndexRow`, as proposed; pdfcomment's `\pdftooltip` keeps a symbol's
  spacing in maths, so no overlay was needed. Under lualatex it needs the
  `luatex85` package, which a minimal TeX Live lacks.

