# A conclusion as a list

A design note: a theorem whose conclusion is a conjunction, which the
`prose` view numbers inline, can be set as an enumerated list, at the
paper's option.

## The request

Theorem 5.1 of the imprimatur paper, "Building settles", concludes three
things, and the prose view writes them in one sentence:

> Let $b \in \mathit{Bundle}$ and $d \in \mathit{Doc}$. Assume $\mathsf{wf}(b)$.
> Then (1) $\lfloor \mathsf{splice}_b(d) \rfloor = \lfloor d \rfloor$,
> (2) $\mathsf{check}_b(\mathsf{splice}_b(d)) = \mathsf{check}_b(d)$ and
> (3) $\mathsf{splice}_b(\mathsf{splice}_b(d)) = \mathsf{splice}_b(d)$.

The paper then refers to "Parts (2) and (3)". A paper may prefer the
three parts one under another, as `\begin{enumerate}` sets them, with
the same numbers, so the references hold. The option is the paper's:
the sentence stays the default.

## What is there already

The prose view is a layout over tokens (`bundle/ImprimaturBundle/Layout.lean`, shared by
the extractor and the splicer): `gatherProse` finds the sentence's parts
(`Layout.Prose`: variable groups, hypotheses, a `Concl`), `proseToks`
lays them out as a list of `Tok`, and `printToks` writes the characters.
A conjunction is `Concl.conjuncts fs`, which `numbered 1 fs` lays out as
`.item "1", .formula f₁, .kw .comma, .item "2", .formula f₂, .kw .andK,
…`, and `.item ds` prints as `(ds)~`. The splicer's check lexes the
text back (`lex`: a formula at a dollar, an item at a parenthesis, a
label at `\LeanHyp{`, else a keyword) and parses it (`parseProse`), and
`SpliceModel/Prose.lean` proves the round trip, `proseSentence
(proseChars pr) = some pr`, for plain sentences; `Anatomy.ReadsProse`
in `SpliceModel/Views.lean` says what a parsed sentence means, and
Theorem 1 rests on both. The parser ignores an item's digits (`.item _`),
so the numbers are the layout's, not the meaning's.

A block's options reach the view as `spec.opts` (`Entry.lean`); the
`math` view takes `rule`, `forall`, `names`, the `prose` view takes none
yet. `imprimatur.sty` defines `\LeanProse[1]{#1}` and the `Lean…`
environments; `enumitem` is not loaded.

## The proposal

### 1. The option

`prose|items=list` sets a conjunction's parts as a list; `items=inline`
(the default) numbers them in the sentence. A block says it as a view
option, so a paper's alias in `imprimatur.toml` can fix it for a kind of
block (`leantheoremlist = { view = "prose|items=list", wrap = "theorem"
}`), and a single block can say `view=prose|items=list` in its optional
argument where the alias does not. A `latex_style prose_items := list`
for a paper-wide default is a one-line addition once the option exists,
and is left for a paper that asks.

### 2. The layout

The list is in the tokens, not in a second printer, so one lexer and one
parser serve both forms and the round-trip proof extends by cases:

- `Concl.conjuncts` gains a flag, `conjuncts (fs : List (List Char))
  (listed : Bool)`; `gatherConcl` sets it from the option.
- Two keywords: `.kw .itemsOpen`, printing `\begin{LeanItems}`, and
  `.kw .itemsClose`, printing `\end{LeanItems}`. Neither is a prefix of
  another keyword, so `kws` keeps its order.
- One token: `.listItem ds`, printing `\item[(ds)] `. The label is
  explicit, so the numbers are the layout's as before, the same whether
  listed or inline, and nothing depends on LaTeX's counters.
- `conclToks (.conjuncts fs true)` is `.kw .itemsOpen :: andToks
  (listed 1 fs) ++ [.kw .itemsClose]`, where `listed` is `numbered` with
  `.listItem` for `.item`. The separators stay `, ` and ` and `, so the
  list reads "(1) …, (2) … and (3) …." one part to a line, which is how
  a list of claims is set; the full stop follows `\end{LeanItems}` in
  `.kw .endK` as now.

So Theorem 5.1 becomes

```latex
\LeanProse{Let $b \in \mathit{Bundle}$ and $d \in \mathit{Doc}$. Assume $\mathsf{wf}(b)$. Then \begin{LeanItems}\item[(1)] $…$, \item[(2)] $…$ and \item[(3)] $…$\end{LeanItems}.}
```

### 3. The lexer and the parser

`lexGo` reads `\item[(` to `)] ` as `.listItem ds` before it tries the
keywords (as it reads `\LeanHyp{` as a label), and the two environments
as keywords. `parseConcl` accepts `.kw .itemsOpen :: .listItem _ ::
.formula f :: ts` and reads the items with `parseItems` as now, allowing
`.listItem` where it allows `.item`, then requires `.kw .itemsClose`;
it returns `.conjuncts fs true`. The round trip holds by the same
induction, with `TokWF (.listItem ds)` as for `.item`: digits, not
empty, no `)`. `ReadsConcl.conjuncts` relates the two flags' sentences
alike, so a listed sentence means what its inline sentence means, and
Theorem 1 is unchanged in statement.

### 4. The style file

```latex
\newenvironment{LeanItems}{\begin{list}{}{\setlength\leftmargin{2.5em}\setlength\labelwidth{2em}\setlength\labelsep{.5em}\setlength\itemsep{.2ex}\setlength\topsep{.3ex}\setlength\parsep{0pt}}}{\end{list}}
```

A plain `list` with the labels the layout writes, so `enumitem` is not
needed and a paper may `\renewenvironment{LeanItems}` to its own list,
as it may `LeanDisplayBox`. `\LeanItems` joins the standard-macro list
(`splice/Splice/StdMacros.lean`) for the lint.

## The cost

Nothing for a paper that does not ask: the default tokens and text are
unchanged, so every golden stays. For a paper that asks, the sentence's
TeX gains two environment markers and `\item[(n)] ` per part.

## Trust

The claim of the prose view, that the sentence means the statement, is
the round trip and `ReadsProse`; both extend by one case each. The
numbers are checked as before: a listed sentence whose numbers were
edited by hand reads back with the parts in their places, as the inline
one does, since the parser never reads the digits.

## Not in this design

- A list for hypotheses (`Assume (h₁) …, (h₂) …`): the labels there are
  names, not numbers, and no paper has asked.
- Nested lists, for a conjunct that is itself a conjunction:
  `conjuncts` is flat, as `conjuncts` of the renderer is today.
- `enumitem`'s options, such as `label=` or `resume`: the labels are
  written by the layout.

## Order of work

1. `bundle/ImprimaturBundle/Layout.lean`: the flag, the keywords, the
   token, the layout, the lexer and the parser; `extract/Imprimatur/Views/Math.lean`:
   `gatherConcl` takes the option; `Entry.lean` passes `spec.opts` to
   `proseView`.
2. `splice/SpliceModel/Prose.lean` and `Views.lean`: the round trip and
   `ReadsConcl` by cases; `imprimatur accept` where Theorem 1's hash
   moves.
3. `tex/imprimatur.sty`: `LeanItems`; `StdMacros.lean`; docs/views.md,
   docs/blocks.md's options; CHANGELOG; the TESTING matrix.
4. Tests: a unit test of the round trip on a listed sentence
   (`ExtractTest/Doc.lean`); a `prose|items=list` view on the Semantics
   fixture's theorem with a conjunction, golden and validated; a splice
   golden with the environment; one example block (`examples/semantics`)
   so the e2e typesets it.
5. The paper: `leantheoremlist` in `imprimatur.toml`, Theorem 5.1 under
   it, the "Printing prose" figures regenerated.

## What was built, and where it differs

Built on 2026-12-09, as designed, with these particulars:

- `Concl.conjuncts fs listed`; `itemTok`, `numbered listed i fs`;
  `Kw.itemsOpen`/`itemsClose`; `Tok.listItem`, printed `\item[(ds)] `
  and lexed at `listItemOpen`; `parseItems` returns the conjuncts, and
  `itemsInline`/`itemsListed` wrap them, the listed one requiring
  `\end{LeanItems}`. The model's `parseItems_rest` is one lemma for both
  forms, up to any keyword that is not a separator (`parseItems_stop`);
  `ReadsConcl.conjuncts` relates any two flags.
- `LeanItems` is not a `list` environment but a run of hanging lines in
  the sentence's paragraph, so the full stop after `\end{LeanItems}`
  follows the last item rather than standing alone on a line.
- The splicer forwards `items` to the view with the other block options
  (`Apply.itemView`), so `[view=prose, items=list]` is enough; no
  `latex_style` default was added.
- `gatherConcl` and `gatherProse` take `listed`; `proseView` takes the
  view's options.
- Tests: `extract/layout/*` (the text and the round trip, in
  `ExtractTest/Unit.lean`), `extract/prose/items-*` on the Notation
  fixture's `typed` and `witnesses` (the list inside *there is*), its
  golden, and `Minimal.double_facts` in examples/minimal for the e2e.
