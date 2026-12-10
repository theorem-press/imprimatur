# A variable's type where the reader meets it

*Design for #168, written 2026-12-08 and built the same day, with the
differences recorded at the end. It follows
[constant-types.md](constant-types.md) (#157), which put a constant's type
in the index of notation, a link on its notation and a tooltip behind a
package option, and [notation-types.md](notation-types.md) (#160).*

## The request

A reader of the PDF hovers `Re(s) = 1/2` and sees the type of `Re`. The
`s` beside it shows nothing, though the renderer knew its type, `ℂ`, when
it wrote it, and the reader has that type only where the statement binds
it (*Let $s \in \mathbb{C}$*), which may be a page away. The request is
the same affordance for variables: the type on hover, where the variable
is met.

The feature must be optional. A document whose authors want their spliced
TeX clean, with no annotation on a variable, gets that with one setting.

## What is there already

- **The renderer knows every variable's type.** A free variable is a local
  of the statement, and `inferType` gives its type; the renderer already
  logs each atom it writes with its sort, for the readback. A bound
  variable (`∀ x`, `λ`, a folded `∃ a, b.`) is rendered under its local
  declaration, so its binder's domain is at hand too, and so is a rules
  figure's metavariable, a constructor's binder.
- **The tooltip mechanism.** `imprimatur.sty` makes a tooltip of a
  constant's notation under `\usepackage[tooltips]{imprimatur}`, with
  pdfcomment's `\pdftooltip`, and sets the symbols alone otherwise.
- **The tokenizer strips a wrapper.** `stripRefs` (`bundle/ImprimaturBundle/ReadBack.lean`,
  shared with the splicer and proved over) drops `\LeanRef{key}{…}` before
  the readback, skipping the key's braces balanced, so the parser never
  sees the wrapper.

## The proposal

### 1. The wrapper carries the type inline

A constant's type is global: the index writes it once to the aux file and
every occurrence looks it up by key. A variable's type is local to its
statement, and no row of the index stands for it. So the wrapper carries
the type itself:

```
\LeanVar{ℂ}{s}
```

The first argument is the type as Lean prints it, escaped for TeX, as the
index's type column is written; the second is the name as the renderer
writes it, subscripts and primes included (`\LeanVar{Tm}{M_{1}'}`), since
they are part of the name. No link: there is nothing to jump to.

### 2. Where the renderer writes a variable

Each place the renderer emits a variable's name wraps it, and none
wraps an applied argument:

- a free variable of the statement (the `.fvar` branch of `render`),
  including one written with a category's letter under
  `latex_style categories`;
- a binder's variable (`∀ x`, `λ x`, `∃ x`), and each variable of a folded
  binder list;
- a pattern binder's variables (`λ (a, b). e`);
- the metavariables of a `rules` figure, which are the constructor's
  binders, and the premises' variables.

The `prose` view's binding sentence (*Let $s \in \mathbb{C}$*) wraps `s`
like any occurrence. The `lean` view does not change: its `\LeanBound`
names stand beside their types already.

### 3. The style and the splicer

```latex
\newcommand\LeanVar[2]{\ifimprimatur@tooltips\pdftooltip{#2}{#1}\else#2\fi}
```

in `imprimatur.sty`, in the form that closes its conditional before the
text is set, as `\LeanRef` does; `LeanVar` in the splicer's list of
standard macros. Without the `tooltips` option a wrapped variable costs
the PDF nothing.

### 4. The tokenizer

`stripRefs` gains the prefix `\LeanVar{` beside `\LeanRef{`: past the
balanced first argument, then the body, as now. The type argument can
hold braces (`{α : Type u} → α`), which the balanced skip already allows.
The function is in the trusted base and in the proved module, so the
change is one case, with its test, and the paper's Theorem 1 drift hash
moves once.

### 5. Optional, two ways

- **`latex_style variable_types := off`** (default `on`): the renderer
  writes variables alone. For a document that wants constants linked but
  the variables unannotated.
- **`latex_style links := off`**, which exists, turns off every wrapper,
  constants' and variables' both: the clean TeX the request asks for, with
  one setting.

Both are settings of the notation module, where the renderer's other
conventions are (`names`, `applied_variables`, `categories`), and
`Render.Ctx` carries them as it carries `links`.

## The cost: the TeX gets heavier

constant-types.md recorded the readability cost of `\LeanRef`:

```
\neg (V \LeanRef{Step}{\longrightarrow} M)
```

With variables wrapped:

```
\neg (\LeanVar{Tm}{V} \LeanRef{Step}{\longrightarrow} \LeanVar{Tm}{M})
```

A statement over `Γ : List (Atom × Ty)` repeats that type at every `Γ`.
Two mitigations, the first taken, the second left:

- The type is the one Lean prints with the document's namespaces
  stripped, as the index prints it, which keeps `Tm`, not `Stlc.Tm`.
- **A table per block** (`\LeanVarDef{block}{Γ}{List (Atom × Ty)}` once,
  `\LeanVar{Γ}{Γ}` at each occurrence, looked up by block and name) would
  halve the text, at the price of scoping names to blocks (a `Γ` of one
  theorem and of the next are different variables) and of a second aux
  round trip. Not in this design; worth doing if the paper's TeX shows
  the inline form hurts.

The tooltip text is Lean's type, not the paper's notation: `s : ℂ` reads
well, `Γ : List (Atom × Ty)` is not what the paper calls a context. The
same is true of a constant's tooltip, and the choice is the same: the
tooltip shows the source's words.

## Trust

The type text is Lean's pretty-printing, not read back and not covered by
the validation theorems, as a constant's is (constant-types.md). The
wrapper is dropped by the tokenizer before the readback: one case added
to a trusted function, nothing to the parser. `docs/trust.md` gets the
line.

## Not in this design

- **The per-block table** above.
- **Tooltips in the `lean` view**, where types are already in the text.
- **A hover showing the paper's notation for the type** rather than
  Lean's, which would need the type rendered by the notation rules and
  read back.

## Order of work

1. The style's macro, the splicer's list, the tokenizer's case with its
   test; the renderer's sites behind `variable_types`; the switch
   documented in docs/notation.md's `latex_style` table and the links
   section of docs/blocks.md.
2. Goldens and the examples' expected outputs regenerated; e2e; the
   riemann and uktax PDFs rebuilt under the public profile; the paper's
   drift hash accepted.

One pull request from main.

## What was built, and where it differs

As proposed, in one pull request from main. The differences, each for a
reason found in the code:

- **The wrapper keeps the name's width.** The renderer's line breaking
  estimates widths from the TeX, and the type text would count. A wrapped
  name is a `Doc.text` at the width of the bare name (`Render.varDoc`,
  `wrapVar`), so no line breaks move: every golden and expected output
  differs from before by the wrappers alone.
- **One tokenizer case, and the same length.** `\LeanVar{` is as long as
  `\LeanRef{`, so `stripRefs` tests for either prefix and drops nine
  characters; the balanced skip of the first argument was already there.
  The model's proofs are untouched; `lint/axioms` is clean.
- **The prose view wraps its binders too.** *Let $s \in \mathbb{C}$* and
  *there is n such that* carry the wrapper on `s` and `n`; the prose
  layout's plainness asks only that a name hold no `$` and no `, `, which a
  type text does not.
- **A field named in another field's type is wrapped** (`Fin len → Tm` in
  a structure's grammar), since it is a variable there; the field's own
  name beside its type is not.
- **The `Patterns` fixture turns it off**, so the goldens show both forms,
  and `latex_style variable_types := off` has a test.
- **The paper's word, with Lean's name.** A type the notation writes as
  one word (`Ctx` as `\mathit{Context}`) is named by that word in a
  tooltip's text, with Lean's name in brackets: `Γ : Context (Ctx)`, and
  `Context (Ctx) → Term (Tm) → Type (Ty) → Prop` for `HasType`'s row. A
  type whose notation is real mathematics (`\mathbb{C}`) keeps Lean's
  text, since a tooltip is a plain string (`Render.withWords`).
- **A grammar's category letter is wrapped too** (a follow-up the first
  build missed): the `τ` and `e` on the left of `::=` in a `grammar` view,
  and the `M ∈ Term` of a `grammar|display` header, stand for their types,
  so `\LeanVar{Ty}{\tau}` shows `Ty` on hover.
