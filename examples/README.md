# Examples

Seven small papers built with imprimatur. Each is a directory with a Lean
project, an `imprimatur.toml`, and a `paper.tex` whose blocks are empty until
`imprimatur build` fills them in. `expected/paper.tex` in each is the result,
as the end-to-end tests check it.

| Example | Mode | What it shows |
|---|---|---|
| [minimal](minimal/paper.tex) | in-project: the Lean project requires imprimatur ([result](minimal/expected/paper.tex)) | the smallest setup: declarations in each view (`lean`, `meta`, `math`, `prose`), with a one-rule notation module inside the project |
| [sidecar](sidecar/paper.tex) | sidecar: a separate Lake package beside the host reads it ([result](sidecar/expected/paper.tex)) | a theorem as Lean prints it, with its source, axioms and `sorry` status, without touching the host's lakefile |
| [external](external/paper.tex) | external: the host is read as it is, with a notation file outside it ([result](external/expected/paper.tex)) | a formula typeset from a notation file outside the host, which is read unchanged |
| [semantics](semantics/) | external | a short paper on a typed λ-calculus: a generated grammar and rules, theorems and worked examples as sentences, hand-written prose checked with `\leancheck` |
| [riemann](riemann/) | external, on Mathlib | a note stating the five theorems of the Lean proof of the Riemann Hypothesis and its generalisation, from a host that rests on the Lean community's version of the proof: a named proposition unfolded, an instance binder as a hypothesis, a host of some eighteen thousand modules, an index of the Mathlib notation used; skipped by the tests unless `E2E_MATHLIB=1` |
| [uktax](uktax/) | external | a note stating what a Lean model of the UK income tax for 2025-26 proves: definitions in pence and ticks kept as they are, with `£y` for `100 * y`; theorems about particular people, whose records are written by a rule per shape; a computation's projection as one function of the person; long statements as displays |
| [informath](informath/) | external, on Mathlib | a note stating fourteen of Mathlib's own theorems with the `informath` packs, generated from Aarne Ranta's Informath lexicon: formulas the default packs leave bare (`range`, `\aleph_0`, `o_\infty`), propositions and type classes in words, and the note's own rules where the packs' screen left a rule out or a rule reads back but says the wrong thing; skipped by the tests unless `E2E_MATHLIB=1` |

To build one (see [Try it in two minutes](../README.md#try-it-in-two-minutes)
for installing imprimatur, and the same commands on this example):

```sh
cd examples/semantics
(cd host && lake build)
imprimatur build
imprimatur check
git --no-pager diff paper.tex
latexmk -pdf paper.tex
```

The host is built as its owners build it; `build` fills in the blocks,
building the extractor the first time; the diff is what `build` wrote.

The modes are explained in [docs/blocks.md](../docs/blocks.md).
