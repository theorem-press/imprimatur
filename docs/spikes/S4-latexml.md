# Spike S4: imprimatur's TeX under LaTeXML, for arXiv's HTML

*Result: **a binding converts the paper cleanly, but the hover on a symbol
in a formula is blocked twice: LaTeXML drops a `title` on a math token,
and Chrome and Edge honour no link or hover inside MathML at all.** Links
on formula symbols show in Firefox only; tooltips show on the `lean` view's
constants only. Run on 2026-12-08 with LaTeXML 0.8.6 and tried in Chrome,
Edge and Firefox. The binding ships as `tex/imprimatur.sty.ltxml`.*

## Question

arXiv converts submissions to HTML with LaTeXML. A paper made with
imprimatur carries semantic macros in its spliced TeX, `\LeanRef{key}{…}`,
`\LeanVar{type}{name}`, `\LeanConst{…}`, the `LeanVocabulary` table, that
map one-to-one onto HTML: a link with a `title`, a `span` with a `title`,
a table. In HTML the hover is native and instant, which the PDF's form
widgets are not (S3). What does arXiv's converter make of such a paper as
it stands, and what is the least that gets it links and tooltips there?

## What is known

- **arXiv's converter is LaTeXML**, NIST's TeX emulator in Perl, run by
  arXiv since 2022 (ar5iv, KWARC) and now on the article pages; about 97%
  of submissions get some HTML, about 75% a clean conversion (the arXiv
  team's 2026 report).
- **Packages are bindings.** LaTeXML ships a Perl binding per package it
  knows, `hyperref.sty.ltxml` among them. For a package without one it
  reads the real `.sty` as TeX: plain `\newcommand`, `\csname`,
  `\ifcsname`, `\hyperlink` and `\hypertarget` are within its emulation;
  expl3 and pdfcomment are not.
- **What imprimatur.sty uses** (550 lines): `\newcommand` throughout;
  expl3 in two places (the breakable names of the index, a replacement
  over a token list); pdfcomment under the `tooltips` option only;
  `\protected@write` to the aux file for `\LeanTypeDef`, which the links
  read on the next run; `\AtBeginDocument` with `\@ifpackageloaded`;
  longtable with an expanded preamble; newunicodechar for the Lean view.
- **Bindings from a submission.** LaTeXML loads a binding found on its
  search path, which includes the document's directory, and a document's
  own `doc.latexml`. Whether arXiv's pipeline honours a `.sty.ltxml`
  shipped in the submission is not documented; arXiv's advice to authors
  is to use supported packages or have a binding contributed upstream. So
  the first target is a `.sty` that LaTeXML's emulation can digest on its
  own; a binding is the second, better, output.

## Plan

1. `latexmlc` on `examples/semantics/paper.tex` with the style on the
   path, as submitted: count the warnings, see which macros fall through,
   and whether `\LeanRef` becomes a link and `\LeanVar` anything at all.
2. The least change to `imprimatur.sty` under `\iflatexml` (the `latexml`
   package's test) that makes the conversion clean: skip expl3 and
   pdfcomment, keep the links, give `\LeanVar` and `\LeanRef` a `title`.
3. A binding `tex/imprimatur.sty.ltxml` that does the same by
   construction: `\LeanRef` to `ltx:ref` with a `title`, `\LeanVar` to a
   `ltx:text` with a `title`, the tables kept.
4. The HTML looked at in a browser: links, hovers, the index.

## Results

1. **As submitted, nothing of ours survives.** Without `--includestyles`
   LaTeXML loads only the bindings it knows, so every imprimatur macro is
   undefined (105 errors). With it, LaTeXML reads `imprimatur.sty` as TeX
   and gives up at the expl3 blocks and at pdfcomment (300 errors, then
   "too many errors"). So step 2 of the plan, a LaTeXML-safe `.sty`, is
   not the way: the environments are xparse and expl3 through and through.
2. **A binding does it.** `tex/imprimatur.sty.ltxml` defines every macro
   of the style for LaTeXML: `leanblock` and `\leanblockalias` (the
   `wrap=` and `label=` options honoured, the rest ignored), the inline
   items, the `lean` view's tokens as text, `\LeanMath` as an array, the
   grammar and display rows as array and tabular rows, the index as a
   `longtable`, and the wrappers. With it the semantics example converts
   with no errors: 343 links to the index's 29 anchors, 36 tooltips in
   text. The index's types, which the PDF keeps in the aux file, the
   binding keeps in `jobname.leantypes` and reads on the next run, so a
   conversion is two runs, as a LaTeX build is.
3. **A tooltip is text's, not mathematics'.** In a formula the wrapper is
   an `ltx:XMWrap`, and MathML carries `href` and `class` on each token
   (so `→` in a rule links to `Ty.arrow`), but LaTeXML's schema allows no
   `title` on a math token and its document builder drops what the schema
   does not allow, although its MathML writer is written to emit one
   (`Post/MathML.pm`, the token attributes). Wrapping the symbols as text
   holding a formula of their own leaks raw XMath into the page (435
   "nested-math" warnings): not a way round. So in HTML today: links on
   every symbol and variable types on hover in prose, but no hover on a
   symbol inside a formula. The fix is one line in LaTeXML's schema, with
   the writer already in place; worth an upstream issue, and arXiv runs
   upstream.
4. **mathpartir has no binding** in 0.8.6, so the rules figures needed a
   stub of ours (`mathpar` as a display, `\inferrule` as a fraction) that
   is not shipped: a proper one belongs upstream too.
5. **Bindings at arXiv.** Whether a `.sty.ltxml` in a submission is picked
   up is undocumented; arXiv's advice is a binding contributed upstream.
   The binding is small and self-contained, so that is the route: offer
   `imprimatur.sty.ltxml` and a `mathpartir.sty.ltxml` to LaTeXML, with
   the `title` on tokens.

6. **In the browser** (Chrome, Edge and Firefox on Windows): Chrome and
   Edge show no links in formulas and no hover anywhere; Firefox shows the
   formula symbols as links, by the `href` on a MathML token that it
   honours and is deprecating (MathML Core keeps links for an `a` element
   that Chrome does not implement either), and no hover. The 36 tooltips
   in text are on the `lean` view's constants, where `Atom` says `Type`;
   a statement's variables are mathematics, so the prose has none.

What a reader gets meanwhile, from the HTML a local `latexmlc` makes: the
paper, with its index of notation and the `lean` view's names linked to
it; in Firefox, the formula symbols linked too. The hover that motivated
the spike needs both LaTeXML and the browsers to move: a `title` on math
tokens upstream, and links inside MathML in Chrome. Until then the PDF's
widgets, slow as they are, are the only hover a reader gets.

## Not in this spike

- A browser-level check of the page: the markup was inspected, not
  rendered.
- Styling: the tokens carry `ltx_lean_ref` and `ltx_lean_var` classes for
  a stylesheet to use.
- A CI job converting an example with LaTeXML, which would need `latexml`
  installed in the workflow.
