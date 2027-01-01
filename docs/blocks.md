# Blocks and the splicer

*For authors of papers that use imprimatur. This page describes the TeX markup
and what the splicer does with it; [views.md](views.md) describes the
generated content. [DESIGN.md](../DESIGN.md) §9–§10
gives the reasoning behind it.*

## Setting up

Put `imprimatur.toml` next to the main `.tex` file:

```toml
schema = 1
main = "paper.tex"
lean_project = "lean"            # the package that requires imprimatur
mode = "in-project"              # or "sidecar", or "external"
imports = ["Minimal"]            # the modules declarations come from
strip_namespaces = ["Minimal"]

[aliases]
leantheorem = { view = "lean", wrap = "theorem" }
```

Then add `\usepackage{imprimatur}` to the paper (`tex/imprimatur.sty`), and
for each alias `\leanblockalias{leantheorem}{theorem}`. Run
`imprimatur build` after changing the Lean or the paper, and
`imprimatur check` in CI.

The Lean project is reached in one of three ways:

- **In-project.** The project's own lakefile requires
  `imprimatur` (the repository is that package at its root).
- **Sidecar.** A small package next to the project requires both the project
  and `imprimatur`, so the project itself doesn't change.

- **External.** Nothing requires imprimatur. `imprimatur build` reads the
  project, which must already be built, without changing it; the first run
  builds an extractor for the project's toolchain, once per version, into
  `IMPRIMATUR_CACHE` or `~/.cache/imprimatur` (`imprimatur toolchain install
  VERSION` does it ahead of time; `--no-install` fails instead). One built
  from other sources than the running imprimatur is rebuilt the same way
  (`--no-install` warns instead). A toolchain outside the supported range
  (v4.28.0-rc1 to v4.37.1) is refused, with the range named;
  `IMPRIMATUR_ANY_TOOLCHAIN=1` tries it anyway.

`examples/minimal`, `examples/sidecar` and `examples/external` show all
three. `examples/semantics` is a short paper on a typed λ-calculus with
name-carrying terms, in external mode, that shows the two ways of tying a
paper to Lean side by side: a generated grammar (with the authors'
descriptions kept as slots), swapping and α-equivalence in the style of
Pitts's nominal techniques, generated typing and reduction rules, and
generated results up to preservation and progress, each section with
worked examples (theorems about particular terms, stated as sentences),
next to hand-written statements checked with `\leancheck`. Each example's `paper.tex` is
the input, with its blocks empty; `expected/paper.tex` is the paper
imprimatur makes from it, and both compile in an editor (their
`.latexmkrc` puts `tex/` on the path).

## Markup

| Form | Example | What the splicer does |
|---|---|---|
| block | `\begin{leanblock}[view=math]{Key}{Title}` … `\end{leanblock}` | regenerates the content between the header and `\end` |
| inline | `\leaninline{Key}{}` | regenerates the second argument |
| reference | `\leanref{Key}{}` | fills the second argument with the source location, per profile |
| check | `\leancheck{Key1, Key2}` | generates nothing; `check` reports missing keys and untrusted results |
| source link | `[src=https://…]` on any of the above but `\leanref`; `[srcbase=https://…]` on a block whose rows link | written under the `url` profile (below); typeset as hyperlinks when the document loads hyperref |
| hypothesis reference | `\leanhypref{Key}{h}` | prints `(h)`, and makes the prose view of `Key` label its hypothesis `h` |
| index | `\leanindex` | recognised; not yet generated (#25) |
| slot | `\leanslot{id}{text}` | inside generated content: text that belongs to the authors |

**Write new inline items and references with an empty second argument**, as
in `\leaninline{Key}{}`. The splicer fills it in. The second argument is
always present, so the macros take a fixed number of arguments in TeX.

**Aliases.** Environments listed under `[aliases]` in `imprimatur.toml` work
like `leanblock`, with a fixed view. They take the same `{Key}{Title}`
arguments, so a paper can keep its existing environment names:

```toml
[aliases]
leantheorem = { view = "math", wrap = "theorem" }
leangrammar = { view = "grammar", slots = { macros = ["\\entry"], arg = 2, id = "arg1" } }
```

An alias can also shape what is written into its blocks:

```toml
leanlemma  = { view = "prose", wrap = "lemma", label = "lem:{key}", repeat_suffix = "-appendix",
               template = "\\label{{label}}\n\n{content}" }
leandef    = { view = "math", label = "def:{key}", template = "\\label{{label}}\n\\({content}\\)" }
LEANCLAUSE = { view = "math", comment = true, template = "\\clause{{content}}{{title}}" }
```

- **`label`** gives each block a label made from its key (spaces become
  `-`, and a character outside ASCII becomes `u` and its code point in hex,
  `WeakFEPair.Λ` giving `WeakFEPair.u39b`, since LuaLaTeX cannot hold the
  characters `imprimatur.sty` makes active in a label). A key stated again, say in an appendix, gets **`repeat_suffix`** on
  its second label, then the suffix with `2`, `3`, … on later ones.
- **`template`** is the content, with `{content}` for the view's text, and
  `{label}`, `{key}` and `{title}` (the block's second argument). The
  default is `{content}`, after a `\label` line when `label` is set.
- **`comment = true`** makes the alias a region delimited by comments,
  `%NAME{key}{title}` … `%ENDNAME`, for places where an environment would
  disturb TeX, such as a row of a tabbing display. The splicer writes
  `[sum=…]` after the marker name.

**Options** go in the optional argument: `view`, `wrap`, `label`, `sum`,
`dflt`, `src`, `srcbase`, `notation`, `include`, `exclude`, the theorem
modifiers `rule`, `def`, `forall`, `unfold` and `names`, a display's `types`,
the prose view's `items` ([views.md](views.md)), and `claim`. The splicer writes `sum=`, `dflt=`, `src=` and `srcbase=` itself.

**`claim`** marks an item, or a `\leancheck`, whose result is stated but not
proved in the development: its proof is `sorry` on purpose, as when a paper
states what another development proves. `check` then reports the `sorry` as a
warning (`claim`) instead of an error; the axioms and the dependency cone are
checked as for any result, so a claim is still a well-defined statement
([trust.md](trust.md)).

## Where generated content goes

- **Blocks.** If the rest of the header line is blank or a comment, the
  content starts on the next line. Otherwise it starts right after the
  header. It ends at the start of the `\end{…}` line, or at `\end` itself if
  something precedes it on that line. Generated content always ends with a
  newline.
- **Inline items and references.** The content is the second argument.

## What the scanner skips

- **Comments.** Markup after `%` is ignored, but `\%` is not a comment.
- **Verbatim text.** `\verb|…|`, `\verb*|…|`, and the environments
  `verbatim`, `verbatim*`, `Verbatim`, `lstlisting`, `minted`, `comment` and
  `alltt` are skipped. Add other environments with `verbatim_envs = […]`.
- **`known_macros = […]`** lists macros that packages the paper loads define
  (`["toprule", "midrule"]` for booktabs), so that generated content may use
  them without an `undefined-macro` warning.
- **`custom_views = […]`** lists the project's own views that its authors
  vouch for, and **`redefined_macros = […]`** the macros of generated content
  that the paper means to define again, to restyle them. A reader who trusts
  neither has two lists to look at.
- **Conditionals** are not skipped: blocks in a branch that is off are kept
  up to date like any other. The scanner does note which blocks are typeset,
  for views that index the paper: not those in a branch that is off
  (`\iffalse`, or a switch declared with `\newif\ifNAME` and set with
  `\NAMEfalse`), nor those in a file input only from one.
- **Definitions.** The command named after `\newcommand`, `\providecommand`,
  `\NewDocumentCommand`, `\def` and their relatives is being defined, not
  used, so a paper can define `\leancheck` itself:
  `\NewDocumentCommand\leancheck{O{} m}{}` prints nothing.
- **Uses without arguments.** `\leaninline` that isn't followed by `[` or `{`
  is a definition, as in `\newcommand{\x}{\leaninline}`, not a use.

**Files.** The scanner follows `\input`, `\include` and `\subfile`. Paths are
relative to the main file's directory, as in LaTeX, and `.tex` is added when
needed. A file that doesn't exist is a warning, because it may be generated
later.

## Checksums and hand edits

Each block and inline item records a checksum of its content in `sum=`. The
checksum is the first 60 bits of the SHA-256, in base64url. It is taken
after:

- line endings are normalised to `\n`;
- trailing spaces and tabs are removed;
- blank lines at both ends are dropped;
- slot texts are emptied.

**Editing generated content by hand.** The checksum then no longer matches.
`apply` refuses to overwrite the block and `check` reports it, until you
either:
- move the edit into Lean or into a slot; or
- rerun with `--force KEY` to discard the edit.

**Editing a slot is always allowed.**

References (`\leanref`) carry no checksum and are always regenerated.

## Source links

A profile with `source_links = "url"` (DESIGN §11) gives `\leanref` a
permalink, and also writes one as `src=` on every block, inline item and
`\leancheck`, from `url_template` with `{commit}`, `{path}` and `{line}`:

```toml
[profile.public]
source_links = "url"
url_template = "https://github.com/ORG/REPO/blob/{commit}/lean/{path}#L{line}"
```

```sh
imprimatur build --profile public --commit "$(git rev-parse HEAD)"
```

`{path}` is the file inside the Lean project, so the template names the
project's directory in the repository. A dependency's declaration, a
Mathlib definition the paper states, links into its own repository: for a
package on GitHub, from the Lean project's `lake-manifest.json` alone, at
the revision it pins; for any package, from a `packages` table in the
profile, with `{rev}` for that revision:

```toml
[profile.public]
source_links = "url"
url_template = "https://github.com/ORG/REPO/blob/{commit}/lean/{path}#L{line}"
packages = { mathlib = "https://github.com/leanprover-community/mathlib4/blob/{rev}/{path}#L{line}" }
```

A dependency with neither gets no link. With hyperref loaded by the paper, a
wrapped block's title becomes the link, and a block without a title, a block
without a wrap, an inline item and a `\leancheck` get a small marker,
`\LeanSourceMarkText` (`↗`), after them; without hyperref nothing is
typeset. `\LeanSourceTitle{url}{title}`, `\LeanSourceMark{url}` and
`\LeanSourceLine{url}` set the style, and can be redefined. A key with no
source location gets no link. `src=` follows the commit: `apply` always
regenerates it, `check` never counts it as stale, and under the `relative`
and `none` profiles it is removed, so a paper built for submission again
holds no URL. `strip` drops it with the other options.

The index views link row by row ([views.md](views.md)): the `vocabulary`
table's project constants and the `provenance` table's locations are
written `\LeanSourceRef{path}{line}{text}`, and under the `url` profile the
block gets `srcbase=`, the template with the commit filled in and
`\LeanSrcPath` and `\LeanSrcLine` where the path and line go, from which
`\LeanSourceRef` makes each text a link. It follows the commit, and is
removed, like `src=`.

## Links to the index of notation

A reader who meets `e ⟶ e'` and wants to know what `⟶` is can click it: the
extractor wraps a notation's own symbols in `\LeanRef{constant}{symbols}`,
and `imprimatur.sty` links them to the constant's row in the index of
notation (the `vocabulary` view, [views.md](views.md#views-that-index-the-document)),
which gives the constant's name, its type as Lean prints it, its gloss and,
under the `url` profile, its Lean. The row is written
`\LeanIndexRow{constant}{type}` by the extractor, and is the link's target;
the viewer's back button returns. The same link is on every constant of the
`lean` view (`\LeanConst`) and on a constant without notation
(`\LeanMathConst`). A notation that is more than its constant applied to
variables (`flagged_S(G, ts, σ)` for `Flags.any (readBackWith S G ts σ).2`)
has its own signature, `SortAlgebra → Grammar → Array String → String →
Bool`, in the index and as its tooltip, where the constant's type, `Flags
→ Bool`, would mislead; its links are keyed `constant/hash`. A link needs hyperref, loaded by the paper, and a row
to go to: a notation whose constant has no row (a notation pack's, unless
an index of the paper lists the packs with `packs=true`; or a paper without
an index of notation) is set as it is, and so is everything without
hyperref. The rows are known from the previous LaTeX run, through
the aux file, as a `\ref` is, so a new index links on the run after it.

A variable's name is wrapped too, `\LeanVar{ℂ}{s}`, with its type inline
as Lean prints it, since a variable's type is local to its statement and no
row of the index stands for it: the type is its tooltip under the
`tooltips` option, and there is no link. A type the notation writes as one
word is named by it in the tooltip's text, with Lean's name in brackets
(`Context (Ctx)`), on variables and in the index's rows alike.
`latex_style variable_types := off` writes the names alone
([variable-types.md](variable-types.md)).

**HTML.** arXiv converts submissions to HTML with LaTeXML, and
`tex/imprimatur.sty.ltxml` is the binding that tells LaTeXML what each
macro of the style becomes there: the `lean` view's names link to the
index's rows with the type as their tooltip, and a formula's symbols carry
their links as MathML attributes, which Firefox shows and Chrome does not
(spike [S4](spikes/S4-latexml.md); a tooltip on a symbol in a formula waits
on LaTeXML's schema and on the browsers). Convert with
`latexmlc --path=tex --dest=paper.html paper.tex`, twice, as LaTeX needs
two runs: the index's types pass through `paper.leantypes`.

The wrapper costs the spliced TeX some readability, a design discussed in
[constant-types.md](constant-types.md): `\LeanProse{… $\neg (\val
\LeanRef{Step}{\longrightarrow} e)$ …}`. It goes on a notation's symbols,
not on its arguments and not on its punctuation (a symbol that a hole's
subscript follows, `\mathsf{flagged}_{#A}`, is wrapped before the
subscript); a paper that wants its
TeX plain turns the wrappers off in its notation module, with
`latex_style links := off` ([notation.md](notation.md#latex_style)), and
keeps the index.

With `\usepackage[tooltips]{imprimatur}`, a constant's symbols become one
annotation, a form widget that shows the type as its tooltip and jumps to
the row when clicked (a link beside a widget would take the mouse in
Acrobat and hide the tooltip), and the type is also shown when the
pointer rests on the symbols, on a constant of the `lean` view or on a
`\LeanMathConst`, in the viewers that show form-field tooltips: Acrobat and
the poppler viewers (Evince, Okular), not the browsers' built-in viewers
(spike [S3](spikes/S3-pdf-tooltips.md)). The option loads pdfcomment, which
loads hyperref, so a paper that gives hyperref options loads hyperref before
imprimatur. The type text is Lean's own pretty-printing, as the `lean` view
is, not the paper's notation, and is not read back
([trust.md](trust.md#what-is-not-checked)).

## Slots

A slot's text is carried over each time the block is regenerated, matched by
id and by occurrence. There are two forms:

- **`\leanslot{id}{text}`.** The id is chosen by the view, usually a
  constructor name.
- **Slots by position.** Declared in an alias: the given argument of each
  listed macro is a slot, identified by the text of another argument. This
  matches existing grammar markup without edits.

**Default text.** A new slot gets the view's default, usually a docstring.
A block with slots records a digest of its slots' default texts in `dflt=`.
While its slots still match that digest, nobody has edited them, so when a
default changes in Lean, `apply` gives the slots the new defaults. Once any
slot of the block is edited, the block's slots all keep their text. If a
default then changes, `apply` and `check` warn (`slot-default`), listing
the slots whose text differs from its new default, and record the new
digest so the warning is given once.

A slot that the new content no longer has is dropped, and its text is
printed as an `orphan-slot` warning. `--rename-slot OLD=NEW` keeps the text
when the slot was renamed. `migrate-slots --bundle B` rewrites slots by
position into `\leanslot` form. It matches each old slot to the new
`\leanslot` inside the macro with the same identifying argument.

## Commands

| Command | Does |
|---|---|
| `imprimatur scan [-o requests.json]` | lists every key and view the document asks for, and the document's inventory: its blocks, with the labels they will get, and its `\label`s, in document order, for views that index the paper |
| `imprimatur apply --bundle B` | regenerates content. Writes nothing if there is any error. Options: `--force KEY`, `--keep-stale`, `--rename-slot OLD=NEW`, `--profile P`, `--commit SHA` |
| `imprimatur check --bundle B` | reports what `apply` would change, without writing. Options: `--diff`, `--check-fail-msg MSG` |
| `imprimatur strip -o DIR` | writes a copy without markers: blocks become their content, wrapped in `wrap` if given; slots become their text; `\leancheck` and `\leanindex` disappear |
| `imprimatur migrate-slots --bundle B` | see Slots above |
| `imprimatur build` | `scan`, then `imprimatur-export` in `lean_project`, then `apply`; takes `apply`'s options. The bundle it writes, `.imprimatur/bundle.json`, holds its entries, the transcript of Lean's answers and its environment: it is the one bundle `audit`, `replay` and `imprimatur-verify` read |
| `imprimatur check` | the same, with `check` instead of `apply`; writes only the bundle, in `.imprimatur/` |
| `--timing` | with `build`, `check`, `accept` or `show`: log where the time goes to `.imprimatur/timing.jsonl` (one JSON line per phase, entry, view and validated formula) and end with a summary naming the slowest |
| `validate = "error"` | in `imprimatur.toml`: a rendering that does not read back as its statement (`unfaithful-rendering`) fails `check` as an error rather than a warning, for a document that is published, such as the examples whose PDFs the site serves; `validate = false` reads nothing back |
| `--log` | with `build`, `check`, `accept` or `show`: write what translation validation made of each formula to `.imprimatur/validation.jsonl` (one JSON line per formula: `key`, `view`, `tex`, its `readings`, the `typed` ones and what they denote (`denotes`), the term it was `rendered` from and, when the notation reads it differently, the `normalised` term, the `verdict` — `validated`, `misread`, `ambiguous` or `not validated` (`skipped`, in the logs of extractors before 2026-12-11, was a formula with two free variables printing alike, now `not validated`) — with its `reason`, and the `ms` it took) and end with the counts of the verdicts |
| `imprimatur accept KEY…` / `--all` | the same, then records the current statement hashes in `\leancheck` ([trust.md](trust.md)) |
| `imprimatur replay` | renders every entry's views of the last bundle, `.imprimatur/bundle.json`, or of the one `--bundle FILE` names, again over a host that answers only from the bundle's transcript, with the development's constants and the notation rules as the export had them, and requires each view's text, verdicts and formula records to come out the same; prints what differs and one line of counts; exits 1 when anything differs or a judgement is missing. It exports nothing. For finding what differs, view by view: `imprimatur-verify` runs the same replay, and `audit` runs the views again with Lean answering (docs/verified-extraction.md, phase F) |
| `imprimatur audit` | runs the extractor in audit mode on the last bundle, `.imprimatur/bundle.json`, or on the one `--bundle FILE` names. In the development, it compares each key's statement, each constant the views looked up and the notation's rules with the Lean; runs each view the replay computes again with Lean answering, requiring that Lean is asked nothing the transcript does not hold, answers as the transcript says, and that the view prints the bundle's text; computes each key's verdict again (its axioms, whether it uses `sorry`, its cone) (verified-extraction.md, phase J); and judges again what the bundle records of Lean's verdicts on each formula read back (that the one well-typed reading's denotation has the formula's type, and is definitionally equal to the formula as read exactly when the bundle says so). A bundle that holds no transcript (one from an earlier imprimatur, or from `imprimatur-export` without `--judgements`) is refused, with exit code 2: only the last of these could be done of it. With `--recheck`, every constant the development's compiled modules hold, outside the trusted prefixes, is sent through Lean's kernel again, as `leanchecker` does. Prints what disagrees and one line of counts; exits 1 when anything disagrees; writes nothing but the requests (DESIGN §18.4, [verified-extraction.md](verified-extraction.md)) |
| `imprimatur-verify [--root DIR] [--config FILE] [--bundle FILE] [--macro NAME]… [--explain]` | the verifier, a program of its own that loads no Lean: it replays the bundle from its transcript and compares the document with it, and prints `verify: true` or `verify: false`, with exit code 0 or 1. `DIR` is the current directory by default, `FILE` is `imprimatur.toml` under it, and the bundle is `DIR/.imprimatur/bundle.json`. `--macro` names a macro the paper's packages define; `--explain` prints what differs. Its theorem is `Imprimatur.Model.verifyAt_sound`. It is built in `model/`: `lake build imprimatur-verify` there |
| `imprimatur complete [--macro NAME]… [--no-install]` | an experiment ([completion.md](completion.md)): whether each text of the paper fixes its statement, with no answer of Lean's about what a text means. It writes the document's tables to `.imprimatur/tables.txt` and runs `imprimatur-verify --tables` on the paper, the bundle and the tables. It exits with 0 when the answer is true, 1 when it is not, and 2 when something cannot be read or the verifier is not built |
| `imprimatur certify [--no-build] [--recheck] [--macro NAME]…` | before a release: `build`, then the splicer's `check` against the bundle just written, which must report nothing, a warning included; then `audit` (with `--recheck` if given); then `imprimatur-verify` (with each `--macro`). It stops at the first that fails, prints each step's report under its name and one verdict, and exits 0 exactly when all four pass. `--no-build` certifies the document and the bundle as they are, writing nothing but the requests. The verifier is found beside imprimatur's sources, in `model/`, or where `IMPRIMATUR_VERIFY` says; when it is not built, `certify` says how to build it and exits 2 before anything runs |
| `imprimatur show KEY [--view VIEW]…` | runs the extractor for one key and prints its renderings, with the problems translation validation found in each, its axioms and whether it uses `sorry`; writes nothing. The views are those given, else those the document uses for the key, else `math`. For working on notation |
| `imprimatur toolchain install VERSION` | builds the extractor for a toolchain ahead of time, for external mode; `build`, `check` and `show` build it themselves when none is cached. A toolchain outside the supported range is refused (`IMPRIMATUR_ANY_TOOLCHAIN=1` tries it) |
| `--no-install` | with `build`, `check` or `show` in external mode: fail when no extractor is cached, instead of building one; for CI that must not compile what it did not ask for |

The configuration is `imprimatur.toml` in the current directory, or
`--config FILE`. With `--main FILE.tex`, no configuration file is needed.

**Exit codes.**

| Code | Meaning |
|---|---|
| 0 | success; warnings allowed |
| 1 | `check` or `apply` found an error, or `check` found stale content |
| 2 | bad arguments, configuration or bundle |

## Diagnostics

Every message has a stable code.

| Code | Severity | Meaning |
|---|---|---|
| `stale` | error (`check`) | content, `sum=` or `dflt=` is out of date; `apply` would change it |
| `hand-edit` | error | generated content was edited by hand |
| `missing-key` | error, or warning with `--keep-stale` | the bundle has no entry for the key |
| `missing-view` | error | the entry has no such view, or the view failed to render (the reason is shown) |
| `bad-ref` | error | a `\leanref` can't be rendered (no source location, or no `--commit` for a URL); or, under the `url` profile, a block, inline item or `\leancheck` has no `--commit` for its `src=` |
| `bad-content` | error | generated text would break the document: unbalanced braces in an inline item, or `\end{env}` inside a block |
| `broken-ref` | error | a `\leancheck` key has no entry in the bundle |
| `untrusted` | error | the result depends on `sorry`, uses an axiom outside `allowed_axioms`, or has untrusted constants in its cone |
| `claim` | warning | an item marked `claim` depends on `sorry`, as a claim may |
| `drift` | error | a `\leancheck`'s statement changed since it was accepted ([trust.md](trust.md)) |
| `sig-changed` | warning | a `\leancheck`'s statement reads differently but means the same |
| `no-hash` | error | the bundle has no statement hash for a `\leancheck` key |
| `not-checked` | warning | `accept` was given a key that no `\leancheck` mentions |
| `leanok-untrusted` | error | a blueprint node marked `\leanok` depends on an untrusted declaration |
| `bad-manifest`, `missing-manifest` | error, warning | a comparator manifest can't be read, or a pattern matches none |
| `orphan-slot` | warning | a slot disappeared; its text is printed |
| `unstable-output` | error | the text `apply` would write doesn't scan back to what it built (the generated content opens or ends a block, for instance), so nothing is written |
| `not-fixed-point` | error | applying the bundle again to what `apply` would write would change it, so nothing is written |
| `slot-default` | warning | a slot default changed in a block whose slots were edited, so the slots keep their text; those that differ from their new defaults are listed |
| `undefined-macro` | warning | generated content uses a macro that nothing defines: not a file of the document, a package of the paper's own beside its main file (or a local file one loads), LaTeX, amsmath, amssymb, mathpartir or imprimatur.sty. List a package's macros in `known_macros = ["toprule", …]` |
| `custom-view` | warning | a typeset block is shown in a view of the project's own, whose text is not checked against the statement. If you vouch for the view, list it in `custom_views = ["paper.theorem", …]` |
| `redefined-macro` | warning | the document defines again a macro of LaTeX or imprimatur.sty that generated content uses, so the content may not be typeset as it is checked. If the new definition says the same, list it in `redefined_macros = ["LeanConst", …]` |
| `missing-input` | warning | an `\input`ed file doesn't exist |
| `absolute-input` | warning | an `\input` names an absolute path, which isn't followed |
| `outside-project` | warning | `strip` skipped a file reached through `..`, outside the project |
| `missing-main` | error | the main file doesn't exist |
| `parse-error` | error | malformed markup, with its position |
