# Proposal: chains of invisible coercions, closed

Status: route A taken (27 October 2026, issue #87), after route B
(chosen 25 October; phases B0–B2 merged) proved too slow on deep grammars:
its depth cap let the project C paper's chains grow six levels, and extracting
that paper did not finish in an hour. Route A's phases are below; route B
is kept for the record. Follows
docs/pollack-consistency.md (PR #83), whose theorem
`SpliceModel.pollack` is about the grammar `SpliceModel.Reads`. That
grammar limits chains of invisible coercions, for speed, and the question
this proposal answers is whether the limit loses readings.

## The answer

It does. The restricted grammar and the unrestricted one have different
readings, and the difference can hide an ambiguity. The real parser, with
Lean's sort algebra, shows it on this grammar:

| Production | Sort | Body |
|---|---|---|
| `x` | `Nat` | `x` |
| `Option.some`, invisible | `Option(?α)` | `#a : ?α` |
| `g` | `Prop` | `g ( #a : Option(Option(Option(Nat))) )` |
| `h` | `Prop` | `g ( #a : Nat )` |

On the tokens `g ( x )` the parser returns one reading, `h[x]`, with no
flag, so the formula is validated. But `g (some (some (some x)))` prints
as `g(x)` too. In the unrestricted grammar the text has two readings, and
the theorem's "every reading in the grammar is the expected one" is false
of it. The same happens with a cast under a cast when the casts project,
as with `unwrap : Wrap(?α) → ?α` over `unbox : Box(?β) → ?β`.

So the gap cannot be closed by proving the two grammars equal as they
stand. Two routes close it. Route A, the one taken, makes the renderer
obey the parser's chain rule, so that no rendering needs a chain the
parser does not read. Route B keeps the renderer and changes the parser's
chain rule to one that is complete for Lean's algebra of sorts, proving
for that algebra that a bounded chain reads everything an unbounded one
does; it was tried first and withdrawn.

## The restriction before either route

The parser's question carries `used`, the sorts asked above it on the
chain of coercions it is the argument of (`Imprimatur.Validate.coes`,
`SpliceModel.Reads.coe`). A coercion `k` has a result sort `T_k` and one
hole of sort `s'_k`. Its argument is asked at `e_k := expected [] s'_k`,
which depends on `k` alone. At a question of sort `s`, coercion `k` is
tried only when:

- `e_k` is not in `used`; and
- if `k` is a *cast* (its result sort stands for any sort,
  `SortAlgebra.anySort`), no cast is above it on the chain (`castMark` is
  not in `used`).

The argument's question then has `used' = s :: used`, plus `castMark`
after a cast. A hole, the emitter's parentheses and a TeX group start a
new chain (`used = []`).

"Each sort once" is loose. The rule compares the argument's sort with
the sorts above it, the top question's included. So the top sort is
never revisited, and the first argument sort may repeat once,
immediately. At a concrete hole two hidden `some`s are read. At a hole of
unknown sort only one is: `x = y` with `y : Option(Option(Nat))` has no
reading if it was printed from `some (some x) = y`.

## Where readings are lost, and why

One fact organises the analysis. **An answer's sort never depends on the
sort asked for.** A production's reading has sort `expected env T`, with
`env` from its body, which is read under no bindings. A coercion's
reading has sort `f_k(σ) := expected (bind [] s'_k σ) T_k`, where `σ` is
its argument's sort. Parentheses pass their inside through. The sort
asked for, and the chain, only *filter* answers, through `compat T_k s`
and `compat (f_k σ) s`. So a chain is a path through the finite set of
argument sorts `E = {e_k}`, and the sort it ends with is
`f_{k_1}(f_{k_2}(… σ))`.

Coercions fall into three kinds by `f_k`:

- **Forgetful.** `T_k` shares no type variable with `s'_k`, so `f_k` is
  constant. The core pack's casts are of this kind (`Nat.cast`,
  `Int.cast`, `Subtype.val`, result sort `*`).
- **Growing.** `T_k` puts a variable of `s'_k` under a constructor:
  `Option.some : ?α → Option(?α)`, which the paper's own notation hides.
  Each application makes the sort deeper.
- **Projecting.** `T_k` is a variable that sits under a constructor in
  `s'_k`: `unwrap : Wrap(?α) → ?α`.

Readings are lost in three ways:

1. **A growing coercion reapplied.** `some^n(x)` has sort
   `Option^n(Nat)` for every `n`. The rule stops at two, or one at an
   unknown-sort hole. A context that needs more, such as a concrete hole
   `Option³(Nat)` or a binding that a later hole checks, finds nothing.
   This is the counterexample above.
2. **A projecting cast under a cast.** The cast rule blocks it, and the
   inner projection changes the sort the outer one sees.
3. **A path back to the top sort.** A chain that returns to the question's
   own sort reaches answers that a direct path also reaches, but under a
   different first coercion, and so with a different sort. Answer sets
   differ. I have not found a formula whose *readings* differ this way.

One case loses nothing. A forgetful cast under a forgetful cast,
`((n : ℤ) : ℝ)` printed `n`, is read by the inner cast alone, with the
same reading and the same sort `*`. The probe confirms it.

## Why no proof covers every algebra

The theorems hold for any sort algebra. For this gap that generality is
fatal. An algebra may accept `Option^n(Nat)` only for `n = 1000`, so no
bounded search is complete for every algebra. An unbounded search does
not end: at an unknown-sort question, `some^n` gives a new answer for
every `n`. A parser complete for the unrestricted grammar, for every
algebra, would have to set a flag on every formula with an unknown-sort
hole and a growing coercion, which is most formulas of the paper.

So closing the gap needs one of two things. Either laws of Lean's algebra
that bound the chains that matter (route B), or a target grammar that is
not the unrestricted one (route A).

## Route A: the renderer obeys the chain rule (taken)

The theorem needs the grammar to contain the renderings, not Lean's
types. Every reading the unrestricted grammar has and `Reads` lacks is a
term printed with a chain the rule does not read. If the renderer never
prints such a chain, those terms print differently. Then they are not
readings of the text, and they cannot collide with it.

### The shared rule

`Imprimatur.Validate.Chain` in `bundle/ImprimaturBundle/ReadBack.lean`, which the parser,
its specification (`SpliceModel.Reads.coe`) and the renderer all use. It
is the rule before route B with one change. The chain records the
argument sorts of the coercions on it, not the sorts asked for: the
renderer cannot know the sort asked at a hole, since it comes from the
parser's bindings, and a rule that mentions it could not be obeyed by
construction.

- `allows ch k := !ch.visited.contains e_k && !(forgetful k && ch.cast)`
- `push ch k := { visited := chainWith e_k ch.visited, cast := ch.cast || forgetful k }`

A cast is `forgetful`, as route B's phase B0 defined it: its sort stands
for any sort and its hole's sort does not mention it. Chains stay finite,
of length at most `|E| + 1`. A plain count of coercions (`Chain.count`,
set by `Grammar.count`) is kept for tests, in place of the rule.

### What changes

- **Parser.** `coes` and `Reads.coe` take `Chain.allows` as a premise,
  with the argument at `Chain.push`, which no longer mentions the sort
  asked for. The depth cap of route B (`fits`) is gone, and with it the
  grammar's depth. The soundness and completeness proofs did not change
  in shape: they never looked inside the rule.
- **Renderer.** `Render.Ctx` carries the chain of invisible coercions
  above the term being rendered. A coercion rule is applied invisibly
  only when `Chain.allows` permits it. Otherwise it gives way, to a rule
  that shows the coercion or to the constant applied,
  `\LeanMathConst{Option.some}\,x`, which the grammar already reads. Any
  other form starts a new chain. Both sides compute `e_k` and the cast
  from `Validate.ofRule` of the same rule (`Render.coercionOf`).
- **Paper.** The conventions say what a reader needs: an invisible
  coercion never hides another whose argument has the same sort. Where
  one would, it is written.

### What is proved

`SpliceModel.ReadBackChains`:

- `Exp.free`: the rule only narrows. The unrestricted grammar is `Reads`
  with `free` set, which applies a coercion whatever the chain (`ExpFree`);
  every reading in the parser's grammar is a reading there.
- `pollack`, as before, for the parser's grammar, which is the
  renderer's.
- **The counterexample**, under a total toy algebra (`Pun.toy`): the
  unrestricted grammar reads `g ( x )` as both `g[x]` and `h[x]`
  (`Pun.pun_free`), and the parser's grammar not as `g[x]` (`Pun.pun_rule`;
  every reading it has is made by `h`, `Pun.only_h`). This records in Lean
  why the target is the renderer's grammar.

What stays trusted is unchanged in kind. "The grammar follows the
renderer" now covers coercion chains, and their structure holds by
construction, through the one function both call, as the holes'
precedences do through `Doc.holeNeeds`. Whether a chain's sorts pass the
filters remains the existing assumption that the algebra models Lean's
types.

### Every other narrowing, audited

Route A is only as good as the claim that `Reads` holds every rendering.
The other premises of `Reads` that are narrower than Lean:

| Premise | Renderer's side | Status |
|---|---|---|
| A coercion passes the precedence asked for | A coercion returns its argument's `Doc`, so its precedence too | By construction |
| A coercion passes the exclusion (an operand of a chain is not the chain) | `collect` and the emitter's parentheses around a coerced chain operand | **To check**: `a + ↑(b + c)` |
| Parentheses reset the precedence, the exclusion and the chain | The emitter's parentheses | By construction |
| A TeX group keeps the precedence | Braces in templates | By construction |
| A body is read under no bindings | None: this is the grammar's model of elaboration | Trusted, under "sorts" |
| A lone type variable is unknown | Only widens the grammar | Safe for uniqueness |
| Caps, budget, lists, cuts | Flagged, so never validated | Safe |

The exclusion row gets a fixture in phase A2.

### Phases

| Phase | Work | Status |
|---|---|---|
| A0 | **Measure.** The goldens, the fixtures and the papers under the rule: what renders differently, and the cost. | Goldens byte-identical (153 extractor tests); the papers below. |
| A1 | **The shared rule** in the parser and the specification; B0's depth cap and growth budget removed; the proofs rebuilt. | Done. |
| A2 | **The renderer obeys it**; `ChainLaws.lean` tests that the parser reads what a printer obeying the rule prints, for random terms of the counterexamples' shapes, and that the counterexample's two terms print apart. | Done. |
| A3 | **In Lean:** the rule only narrows, and the counterexample under a toy algebra; the paper's §9 and the trusted base. | Done: `SpliceModel.ReadBackChains`. `Reads` takes a flag `free`, with which a coercion is applied whatever the chain: `ExpFree`, the unrestricted grammar. `Exp.free`: every reading in the parser's grammar is one in it. `Pun.pun_free`: under a toy algebra it reads `g ( x )` as `g[x]` and as `h[x]`; `Pun.pun_rule`: the parser's grammar does not read it as `g[x]`. `pollack` is unchanged: it was about the parser's grammar already, which route A makes the renderer's. |

### Cost and risk

Rendering changes only where the renderer hides a chain that `std`
forbids. Most such formulas are "not validated" today, since the parser
cannot read them. Three cases are validated today and would change, and
phase A0 counts each:

- Two consecutive `some`s at a concrete hole. The current rule reads
  them; `std` without repeats does not (decision 2).
- A forgetful cast under a forgetful cast, `((n : ℤ) : ℝ)`. The parser
  reads it today through the inner cast alone; `std` with the cast clause
  would make the renderer show one cast (decision 3).
- None other that I know of. A0's comparison is what establishes this.

Making the rule independent of the top sort also lets the parser explore
one more step at the top of each chain. That costs time, also measured
in A0.

## Route B: prove that long chains add nothing (withdrawn)

Withdrawn on 27 October 2026 (issue #87). On the project C paper the
grammar's depth is 5, set by one production's sort, so chains could stack
six growing coercions in every combination, under every span: a 7-token
formula asked the parser 144,481 questions, and extraction did not finish
in an hour, against about two minutes under the rule before. Lowering the
depth lost formulas' own readings. Phases B1 (Lean's algebra, total) and
B2's laws of sorts (`SortLaws.lean`) stay; B0's rule is replaced by route
A's. The plan follows as it was.

Keep the renderer as it is. Take the unrestricted grammar as the target
of the theorem, for Lean's algebra of sorts, and prove that the parser
finds every reading the unrestricted grammar has, with a chain bound that
the grammar determines.

### The target

Write `Reads∞` for `Reads` with `Reads.coe` freed of its chain premises.
The theorem to reach is

> **Small model.** For Lean's algebra, any grammar, any text: if
> `Reads∞ (.expr s 0 none 0 n) (.one r σ)`, then
> `Reads (.expr s 0 none [] 0 n) (.one r σ')` for some `σ'`, where `Reads`
> is the parser's grammar with the chain bound of this plan.

With `readBack_complete`, a formula the parser validates then has no
reading tree in the unrestricted grammar but the expected one, and
`pollack` is Pollack-consistency against the grammar as Lean's types
define it, with nothing narrowed. The renderer, the goldens and the paper
do not change.

The theorem is false for an arbitrary algebra of sorts, since an algebra
may accept `Option^n(Nat)` for one `n` only, and false for the parser's
present chain rule, by the counterexample above. So Route B changes the
parser's chain rule to one that is complete for Lean's algebra, and proves
that completeness of Lean's algebra alone. Soundness and
`readBack_complete` stay generic.

### The idea of the proof

Three facts about Lean's algebra, each a probe today and a lemma in phase
B3:

1. **An answer's sort does not depend on the sort asked for.** A
   production's sort is `expected env T` with `env` from its body, read
   under no bindings; a coercion's is `f_k(σ) = expected (bind [] s'_k σ) T_k`
   from its argument's sort `σ`. The question only filters.
2. **Compatibility is structural, with wildcards.** `compat σ e` compares
   sort trees node by node; `*` and a type variable match anything below
   them. So against a sort `e`, `compat (Option^n(Nat)) e` is the same for
   every `n` beyond the depth of `e`: the probe gives
   `[false, true, true, true, true]` against `Option(*)`.
3. **Binding is structural.** `bind` binds the type variables of a hole's
   sort to the parts of the filler's sort at the same positions, and binds
   nothing to `*`. Two towers compared through a shared type variable
   must be of equal height: `?α := Option(Nat)` rejects `Option²(Nat)`.

Let `D` be the depth of the deepest sort written in the grammar: a
production's sort, a hole's sort, an atom's sort. Every sort in a
derivation is built from these by binding and by coercions. A sort deeper
than `D + 1` has, below depth `D + 1`, structure that no grammar sort
reaches: it can be compared only with another such sort, through a type
variable, and then for equality. Define the **truncation** `φ_D` on sorts:
replace every subterm at depth `D + 1` by `*`. Then:

- `compat σ e → compat (φ_D σ) (φ_D e)`: the comparison agrees above
  depth `D + 1` and `*` matches anything below.
- `φ_D (bind env s σ) ⊑ bind (φ_D env) s (φ_D σ)` and
  `φ_D (expected env s) = expected (φ_D env) s` up to `*` at depth `D + 1`,
  where `⊑` says the left binds whatever the right binds, to sorts that
  agree above `D + 1`. (Grammar sorts `s` are unchanged by `φ_D`, having
  depth at most `D`.)

Phase B2 states these as five laws of the order `σ' ⊑ σ` (`σ'` is `σ`
with some parts replaced by `*`), which is what the normalisation uses,
and tests them (`extract/test/ExtractTest/SortLaws.lean`):

1. *Sorts are terms*: `parse (render t) = t`.
2. *The cut*: `φ_d t` has depth at most `d`, is `t` when `t` has, and is
   below `t`.
3. *Compatibility is monotone*, in both sorts: `σ' ⊑ σ → e' ⊑ e → compat σ e → compat σ' e'`.
4. *Binding is monotone*: for a hole's sort `s` of depth at most `D`,
   `bind env s (φ_{D+1} σ)` binds the same variables as `bind env s σ`,
   each to a sort below; and a new binding is no deeper than `σ`. The
   cut must lie below every variable of `s`: cut at a variable's depth,
   a filler binds fewer variables, and a later occurrence of one may then
   bind it to something else (`Prod(?α, ?α)` against `Prod(Nat, Bool)`
   binds `?α := Nat`; against `Prod(*, Bool)`, `?α := Bool`).
5. *The expected sort is monotone* in the bindings, and no deeper than
   the hole's sort and the deepest binding together.

**Normalisation.** Given a `Reads∞` derivation, apply `φ_D` to every sort
in it. Every premise `compat …` still holds, by the first law, since it
held before. Every `bind` and `expected` still computes the written
sorts, by the second. The reading trees are untouched. The result is a
`Reads∞` derivation in which every sort has depth at most `D + 1`. In
such a derivation a chain of coercions at one span applies each growing
coercion at most `D + 1` times, each projecting coercion at most `D + 1`
times, and visits each sort at most as often as sorts of depth
`≤ D + 1` over the grammar's constructors allow, which is finite.

### The chain rule, as phase B0 settled it

A plain count of coercions is not the bound to use. Phase B0 tried it:
with the count alone, the Patterns fixture takes 1.2, 1.6, 7, 20 and 80
seconds at bounds 1, 2, 3, 4 and 6, and from bound 3 a formula overflows
the variant cap. The cost is the towers: every `some` on the chain makes a
new sort, each sort a new question, each question a new body answer. Two
changes make the bound affordable, and both are what the normalisation
needs anyway:

- **The depth cap, in the parser.** A reading whose sort is deeper than
  `D + 1` is not kept (`Imprimatur.Validate.fits`, which the spec's
  `prod` and `coe` rules demand too). With it the count bound costs
  nothing: the fixture takes 1.3 seconds at every bound from 1 to 8. But
  the paper's grammar has nine coercions and depth 5, so the count comes
  to 54, and a question is asked again for every count that reaches it:
  the paper took 286 seconds against 40.
- **A chain rule in three parts** (`Imprimatur.Validate.Chain`): the sorts
  asked above on the chain, visited once each but for growth; a growth
  budget of `D + 1`, spent by coercions whose sort is deeper than their
  hole's (`growing`); and no cast below a cast, a cast being a coercion
  whose sort stands for any sort and whose hole does not mention it
  (`forgetful`), so that what it yields does not depend on what it is
  given. The parser and the spec use the same `Chain.allows` and
  `Chain.push`, so no equivalence lemma stands between them.

Under this rule every counterexample of this document reads correctly:
`g(x)` is ambiguous, `n(y)` reads through its two projections, and
`x = y` reads at every height of `y`. The goldens are byte-identical, the
fixtures take what they took, and the paper extracts in 58 seconds
against 40 before, with no formula flagged.

**What B4 must prove** is then `Reads∞ → Reads` for this rule, in three
redundancy lemmas on a normalised derivation, each a rewriting of a chain
to a shorter one with the same reading and the same sort at the top:

1. **Towers.** Truncation at depth `D + 1`, as above; a growing coercion
   then applies at most `D + 1` times on a chain.
2. **Revisits.** A chain segment that returns to a sort already asked,
   through coercions that do not grow, can be cut: a round trip of a
   projection and its growth (`unwrap (wrap x)`), or of two
   size-preserving coercions (`toList (toArray l)`), yields the sort it
   started from.
3. **Casts.** A forgetful coercion below another yields what the inner one
   alone does, since its sort does not depend on its argument's.

The second is the one to watch: it holds when the segment's effect on the
sort is the identity, and the proof must show that a non-growing revisit
is always that, or find the shape that is not and add it to the rule.

### Where it can fail

- **A law may be false** of Lean's algebra as written. The rules for
  `Prop` below `Sort` and `Sort*`, a named type where a function is
  expected, and a type parameter `'x` are the places to look. Each is
  tested in phase B2 before any proof; a failing law is either an
  honest restriction of the theorem (the formulas it excludes, counted on
  the paper and project B) or a fix to the algebra, with goldens reviewed.
- **Truncation may not commute with binding** where a hole's sort is
  itself deep. `bind env (Option(Option(?α))) σ` reads `σ` two levels
  down, and `φ_D σ` may have `*` there. Since hole sorts have depth at
  most `D`, the read stays above `D + 1` and the law holds (B2 tests it
  under that hypothesis, and found it false without: law 4 above); the
  proof must track that invariant, which is the delicate part.
- **The rule may still lose a reading.** B0 measured the rule against the
  count bound on the fixtures and the paper and on this document's
  counterexamples, not on random grammars; B2's property tests compare
  the two on random grammars, where a shape that the revisit lemma does
  not cover would show.
- **Towers through productions.** `Option` as a visible production
  (`some x` written) builds depth by tokens, not by chains; the depth
  bound counts them too, but they are bounded by the text's length, so
  normalisation is only ever needed for invisible chains.

### Phases

Each phase keeps the goldens, the end-to-end suite and the paper
byte-identical unless it says otherwise.

| Phase | Work | Exit |
|---|---|---|
| B0 | **A bounded chain, measured.** Done: the count bound tried and rejected, the depth cap and the three-part chain rule adopted (above); the counterexamples read correctly; goldens byte-identical; the paper at 58 seconds. | Done. |
| B1 | **Lean's algebra, total and in the module.** Done: `STerm`, `parse` (fuel: the text's length), `render`, `compat`, `expected` (by `subst`), `bind` are total in `bundle/ImprimaturBundle/ReadBack.lean`, structural on the term; `leanSorts` is the extractor's algebra; `lint/verified` covers them. | Done: goldens byte-identical. |
| B2 | **The laws, tested.** Done: `extract/test/ExtractTest/SortLaws.lean` states the cut `trunc`, the order `below` and the five laws below as properties of `leanSorts` on random sorts and bindings (10,000 cases under three seeds, all pass); `ChainLaws.lean` reads random texts under random grammars of the counterexamples' shapes under the rule, under a plain count of twelve and under a cap three deeper, and compares the readings (3,300 cases, all agree). In CI the cap is one deeper, on at most 100 cases a run, since each level of depth costs about ten times the last (three deeper took over five minutes on 300 cases). No clause of the algebra fails a law. | Done. |
| B3 | **The laws, proved**, for the total algebra. Done 2026-12-08 (`splice/SpliceModel/Sorts.lean`, docs/notation-types.md property 3): the two truncation laws, the cut below the sort, and compatibility monotone under the order (a sort compatible with another stays so when either is cut). Still tested, not proved: that a sort parses back from its text, and the laws of `bind` and `expected`, which pass through text. | Proved; `lint/axioms` clean. |
| B4 | **Normalisation.** `Reads∞` in `SpliceModel`; `φ_D` on derivations; the small-model theorem; `Reads∞ → Reads` under the bound. | Proved. |
| B5 | **Paper and docs.** `pollack∞`; §9 and the trusted base say the grammar is Lean's types with nothing narrowed; DESIGN §18.3 condition 2 and §18.4; this document's status. | `check` clean. |

B0 is a day and decides whether to continue; B1 two or three days; B2 a
week, the one that finds out; B3 and B4 two to three weeks together, B4
the hard one; B5 a few days. Phases B0–B2 leave value if B3 or B4 stall:
a parser whose chain bound is complete in practice, with the laws it
relies on tested, and the counterexample closed.

### Decisions needed

1. **The algebra's clauses that fail a law** (phase B2): restrict the
   theorem, or change the clause and review the goldens. Recommended:
   decide per clause, and prefer a change where it only reads more.
   Settled: no clause fails.
2. **Casts.** Keep the cast clause and prove the forgetful short-cut (that
   a cast under a cast reads as the inner cast alone), or drop it and let
   the bound cover casts too. Recommended: prove the short-cut, since the
   probe shows it holds and it keeps the parser's cost down.
3. **`N_g` in the paper.** State the bound, or only that chains are
   bounded by the grammar. Recommended: state it, in DESIGN.

## The probe

These results come from `lake env lean --run` in `extract/`, on grammars
built with `Grammar.of`, using the same coercion shapes as the core pack
and the paper's notation:

| Grammar | Tokens | Parser | Unrestricted grammar |
|---|---|---|---|
| `g` at `Option^d(Nat)`, `d = 1, 2` | `g ( x )` | `g[x]` | `g[x]` |
| `g` at `Option^d(Nat)`, `d = 3, 4` | `g ( x )` | none | `g[x]` |
| the pun above | `g ( x )` | `h[x]`, no flag | `g[x]`, `h[x]` |
| the same pun, nothing hidden | `g ( x )` | `g[x]`, `h[x]` | `g[x]`, `h[x]` |
| `unwrap` over `unbox`, `n` at `Nat` | `n ( y )` | none | `n[y]` |
| `((n : ℤ) : ℝ)`, both casts hidden | `r ( n )` | `r[n]` | `r[n]` |
| `x = y`, `y : Option(Nat)` | `x = y` | `Eq[x; y]` | `Eq[x; y]` |
| `x = y`, `y : Option²(Nat)` | `x = y` | none | `Eq[x; y]` |

The unrestricted column is from hand derivations. Phase A3 proves the
pun row in Lean.
