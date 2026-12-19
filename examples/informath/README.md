# Mathlib in its own words

A note that states fourteen of Mathlib's own theorems with the `informath`
and `informath-words` notation packs ([paper.tex](paper.tex), the result in
[expected/paper.tex](expected/paper.tex)). The packs are generated from
Aarne Ranta's symbol table for Mathlib, made for
[Informath](https://github.com/GrammaticalFramework/mathlib-informath), and
are off by default ([docs/notation.md](../../docs/notation.md)). The note
turns them on after the five default packs:

```toml
notation_packs = ["core", "logic", "sets", "order", "mathlib", "informath", "informath-words"]
```

The host, [host/](host/), is Mathlib and nothing else: one file that imports
it. Every block names a Mathlib theorem.

What the note shows:

- **Formulas the default packs leave bare.** `Set.range`, `Cardinal.mk` and
  `Cardinal.aleph0`, `Nat.divisors`, `orderOf` and `Asymptotics.IsLittleO`
  read as `\operatorname{range}(f)`, `\# \alpha \le \aleph_0`,
  `\operatorname{divisors}(m)`, `\operatorname{ord}(x)` and
  `\log = o_\infty(\mathrm{id})`. The packs only add to the defaults:
  `\operatorname{ord}(x) \mid |G|` takes the order from `informath` and the
  cardinality from `mathlib`.
- **Propositions in words.** Predicates (`IsCompact`, `BddAbove`,
  `Continuous`, `Summable`, `Polynomial.Monic`, `IsCoprime`) and the type
  classes a theorem assumes (`LinearOrder`, `CommSemiring`) read as
  sentences in the prose view: "Assume α is a linearly ordered set … and
  s is compact. Then s is bounded above."
- **Where a paper still chooses.** The packs are screened mechanically when
  they are assembled. The screen leaves out a rule that would make the
  read-back ambiguous. It cannot judge meaning. The note's notation file,
  [notation/InformathTeX.lean](notation/InformathTeX.lean), does both jobs:
  - It restores rules the screen left out. The lexicon words `Countable`
    and `Set.Countable` alike, and the read-back tells them apart by sort.
    It writes `HasDerivAt` as `f'(x) = a`, which other rules already read.
    It words `Matrix.IsSymm`, `SetRel.IsSymm` and the forms' `IsSymm`
    alike, "is symmetric".
  - It corrects a rendering that reads back but says the wrong thing: the
    lexicon writes `\det M` without brackets, so that `\det M \cdot N` is
    the determinant of a product. Others were corrected in the lexicon
    itself: it worded `Matrix.IsSymm` as "is inverse" until
    [mathlib-informath#1](https://github.com/GrammaticalFramework/mathlib-informath/pull/1).
- **An index of notation** of the library's rules the note uses, from the
  packs and from the note's own file, with each constant's gloss.

Two statements were tried and left out, as `imprimatur check` found their
renderings ambiguous (`unfaithful-rendering`):

- `Set.Ici_inter_Iic`: `[a, \infty)` also reads as the interval `[a, b)`
  with `\infty` for `Filter.atTop`. The packs' screen let these rules
  through, as it judges each rule only against the rules kept before it
  (#202).
- `Set.preimage_comp`: the pack's `f^{-1}[s]` was screened out, and the
  note's own `f^{-1}(s)` also reads as an inverse applied to `s`. A
  project's rules are not screened; `check` is what catches them.

It runs in the end-to-end tests only with `E2E_MATHLIB=1`, like
[riemann](../riemann/README.md). To build it:

```sh
cd examples/informath
(cd host && lake exe cache get && lake build)
imprimatur build
imprimatur check
latexmk -pdf paper.tex
```

With the packs, `build` warns that some 700 of their rules are left out in
this environment, as the project or an earlier pack writes their constants,
their arity is not Lean's here, or they would print alike a rule kept.
