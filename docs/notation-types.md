# One signature per notation rule

*Design for #160, written 2026-12-07; built 2026-12-08, with the
differences recorded at the end. It follows
[constant-types.md](constant-types.md) (#157, #159), whose tooltips showed
that imprimatur types a notation in three places that do not agree.*

## The request

The tooltip on `flagged S (G, ts, σ) = false` showed `Flags → Bool`, the type
of the head constant `Flags.any`, where the notation stands for `Flags.any
(readBackWith S G ts σ).2` and the reader expected a type of `S`, `G`, `ts`
and `σ`. #159 fixed that case by computing the notation's own signature. The
fix is a third way of typing a notation, next to two that were there, and
the question behind it is whether there should be one.

## What is there already

A notation rule is typed in four places, in three representations, at three
times.

- **The validator's sorts.** `NotationRule.sort` and `holeSorts` are strings
  in `sortKey`'s format (`Prop`, `?α`, `(A → B)`, `Option(Label)`), computed
  once when `latex_notation` is elaborated (`elabPatternSorted`,
  `Commands.lean`), with the `loose` heuristics: a universe the elaborator
  defaulted becomes `*`, a type that mentions a pattern variable becomes a
  type variable. The validator's `ofRule` (`Validate.lean`) then forgets
  more: a type variable that one hole alone mentions becomes `*`, a chain's
  operands lose their variable, a folded binder's variables are `*`. Pack
  rules (`Packs.lean`) skip the elaboration: their sorts are hand-written
  (`sort := "?α"`, `holes := "?α"`, the datum sort `!`) and nothing checks
  them against Lean.
- **The index's type.** `typeCode` (`Views/Index.lean`) pretty-prints the
  constant's own type. The index shows it for a bare pattern (the constant
  applied to variables) and for every binder notation.
- **The notation's signature.** `Pat.signature?` (`Notation.lean`, #159)
  re-elaborates the pattern with a fresh metavariable for each variable,
  infers the type and abstracts the variables: `∀ vars, ty`, a Lean `Expr`.
  It is computed at index time and shown only when the pattern is not bare,
  binds no variable, and no metavariable survives. So `a + b` and `a = b`
  have no signature of their own and fall back to the constant's type,
  though the validator holds exactly the right one, `?α → ?α → ?α`, as a
  string. The link key `constant/hash` (`NotationRule.refKey`) exists only to
  tell the rules that have a signature from those that do not.
- **Atoms at render time.** An applied constant's sort is rebuilt from the
  expression as an arrow of its shown arguments' sorts (`Render.lean`, the
  fix for #90), and a `latex_category` letter carries a type compared by its
  `sortKey` head.

What follows from the list:

- A reader of a tooltip cannot tell whether they see the constant's type or
  the notation's. The three fallbacks are ad hoc.
- The validator's sorts are a lossy version of what `signature?` computes,
  derived independently, so they can disagree and nothing would say so.
- Pack sorts are a second source of truth with no check at all. A wrong one
  makes the validator accept or reject readings silently.
- The whole assignment of sorts to rules is trusted. The splice model's
  readback theorems hold for every sort algebra
  (docs/verified-validator.md, "Sorts are a parameter"); what Lean's algebra
  says is tested by `extract/test/ExtractTest/SortLaws.lean`, not proved. No
  theorem in `SpliceModel` mentions `STerm`; the only algebra in a proof is
  the toy one of `ReadBackChains.lean`. The B3 row of
  [coercion-chains.md](coercion-chains.md) says the laws are proved; they
  are not.

## The proposal

Make the signature the one typing of a rule, and derive the rest from it.

### 1. One signature per rule

```
Sig r = ∀ (x₁ : T₁) … (xₙ : Tₙ), T
```

one binder per shown variable of the pattern, in the pattern's order. It is
`Pat.signature?` with two changes:

- **Type variables are kept.** A metavariable that survives (the `α` of `a =
  b`, the element type of `List.cons a l`) is abstracted as an implicit
  binder, `{α : Type u} → α → α → Prop`, instead of making the signature
  `none`.
- **A binder notation's body is a function of the bound variable.** For
  `∃ x, p` the pattern binds `x` and the hole `p` stands for the body, so
  the signature is `{α : Sort u} → (α → Prop) → Prop`, as in Danielsson and
  Norell's mixfix operators with binders (DESIGN §18.3). The hole's sort is
  the codomain, `Prop`; the bound variable's type is the domain. The
  `binderVars.isEmpty` condition of `ownSignature` goes.

A bare pattern then needs no special case: `Step e e'` has `Tm → Tm → Prop`,
the constant's type with its implicit arguments abstracted, and that is what
the tooltip shows. The index row keeps the constant's own type beside it.

### 2. The validator's sorts derived

`holeSorts` and `sort` become `sortKey` of the signature's domains and
codomain, one function `Sig.sorts`, replacing the computation in
`elabPatternSorted`. The `loose` rules reduce to one: a type variable of the
signature is a type variable of the sort, `?α`. `ofRule`'s forgetful steps
stay where they are, since they are about what the grammar can check, not
about the type; they become the one documented map from a signature to a
production.

The exit test is that every golden and every example's expected output is
byte-identical. Where one differs, either the old heuristic or the new
derivation is wrong, and the diff says which.

### 3. Pack sorts derived

The extractor runs with the project's imports loaded, so a pack rule's
signature can be computed when its constant is in the environment, at the
point the pack is loaded, and its sorts derived as in step 2. The hand-written
sorts stay as a check: a lint that each is `compat` with the derived one,
and a diagnostic when a constant is present and they disagree. When every
pack rule's hand-written sort agrees, the hand-written sorts can go.

### 4. The display and the keys simplified

With every rule carrying a signature, the tooltip and the index's type
column show the signature always, `ownSignature` and the `constant/hash`
key go (`\LeanRef{key}{…}` keys the rule), and `\LeanRuleType` is written
for every rule. `\LeanIndexRow` keeps the constant's type for the row.

## Properties

The signature makes four properties statable. Two are checks on Lean's
side, two are theorems.

1. **The signature is a true type.** If a rule's pattern matches `e` with
   bindings `xᵢ ↦ eᵢ`, then `inferType e` is definitionally equal to `T[xᵢ
   := eᵢ]`. This is a `MetaM` fact, outside the model, but it can be checked
   per rule at extraction, after each match, the way #144 checks that a
   formula's denotation is the expression it was rendered from. A failure is
   a diagnostic. It turns the signature from a trusted computation into a
   checked one, and the `flagged` tooltip would have been a reported
   discrepancy rather than a reader's question.
2. **The sort filter is complete.** The condition the validator relies on,
   and the readback theorems assume, is that a filler whose Lean type fits a
   hole's domain is `compat` with the hole's expected sort. The renderer has
   both types at every hole of the expected reading, so the condition can be
   checked per formula and reported when it fails. #90 was a violation of
   it (an application's sort was `*`, so `≤` over a sum could not tell
   `NNReal` from `ENNReal`). This is the one property that connects Lean's
   types to the parametric theorems.
3. **The algebra's laws, proved.** `STerm.compat`, `bind` and `expected` are
   total and structural in `bundle/ImprimaturBundle/ReadBack.lean` since coercion-chains
   phase B1, so the five laws `SortLaws.lean` tests (parse after render,
   the cut, and the monotonicity of `compat`, `bind` and `expected` under
   it) can be proved in `SpliceModel`, with reflexivity of `compat` on known
   sorts and `compat s "*"`. That makes the B3 row true and retires the
   property tests.
4. **Distinct readings.** DESIGN §18.3's side condition 1 and lint #99 become
   a check on signatures: two rules with the same template must have result
   sorts that are not `compat`. With a signature for every rule, packs
   included, the check is complete.

## Trust

Steps 2 and 3 move nothing in or out of the trusted base: the sorts were
trusted and stay so, but come from one computation instead of two and a
hand. Property 1 narrows what is trusted about that computation to the
matcher and `inferType`. Property 2 does the same for the algebra, per
formula. Property 3 moves the algebra's laws from tested to proved; the
theorems about the search already hold for every algebra. `docs/trust.md`
gets a line for each check.

## Not in this design

- **Dependent holes.** `(n : Nat) → Fin n → …` is a fine signature, and
  `sortKey` drops the non-type argument as it does today (`Fin`). A sort
  algebra that keeps it is #90's successor and not this.
- **Universe polymorphism in sorts.** A universe stays `Sort*` or `*` in a
  sort; the signature keeps the level.
- **Glyphs** (#43) and **synonyms**, which are about readings, not types.

## Order of work

1. Step 1 and step 2: the signature with type variables and binders;
   `holeSorts` and `sort` from it; goldens and examples byte-identical.
   Step 4 follows at once: the uniform tooltip, the hash key removed.
2. Step 3: pack signatures and the lint against the hand-written sorts.
3. Properties 1 and 2 as diagnostics, measured on the paper and the
   examples before either is made an error.
4. Property 3 in `SpliceModel`; property 4 as a lint.

Each is a pull request; the first changes no theorem and the fourth changes
no output.

## What was built, and where it differs

Steps 1 to 4, in one pull request. The differences from the proposal
above, each for a reason found in the code:

- **One computation, two readers.** `Pat.withSignature` (`Notation.lean`)
  elaborates a pattern once, its free variables locals of the types the
  pattern gives them, and runs a continuation on them and the result type.
  `Pat.sorts` reads the validator's sorts off it, and `latex_notation`
  (`elabPatternSorted`) takes them from there; `Pat.signature` closes it
  for the index and the tooltip. Every golden bundle and every example's
  expected output was byte-identical after the change but for the keys
  below, which is the exit test the proposal asked for.
- **The hash key stays.** One constant can carry several notations
  (`Prod.fst` under `readings` and under a pair's projection), so a key
  that names the rule, not the constant, is still needed where the
  signature is the rule's own. `ownSignature` is now simply "not bare": a
  bare pattern's signature is its constant's type by construction (the
  constant applied to variables has the type the constant states), so its
  key is the constant and its tooltip the constant's row. A binder's rule
  now has a signature of its own, so `∃ x, p` is keyed `Exists/hash` and
  its tooltip reads `{α : Sort u} → (α → Prop) → Prop`, the body's binder a
  function of the bound variable, as proposed.
- **The result's universe.** The old rule kept a result sort of `Sort` only
  when the head constant had no universe parameters. The new one keeps it
  when the universe is fixed (`Type`, not `Type u`), which is what that rule
  approximated; no fixture or example told them apart.
- **Pack sorts fill what the pack leaves unknown.** A pack's hand-written
  sort stays as its author's word (`!`, a datum, which Lean's types do not
  express), a `*` is replaced by Lean's, and each stated sort that Lean's
  type contradicts is a warning of `imprimatur build` (`imprimatur-export:
  warning: pack core: …`). None fires on the core packs, on the Mathlib
  stubs of the `MathlibPack` fixture, or on the examples. The sorts are
  derived once per export (`Entry.packRules`), not once per entry.
- **Hidden variables stay in the signature.** A variable a rule hides
  (`hide ρ := Fin.elim0`) is a binder of the signature, since it is an
  argument of what the notation denotes, though the notation does not show
  it.

- **The checks are a measurement first** (#163). With
  `IMPRIMATUR_CHECK_SIGNATURES` set, each rule that fires is checked
  against its signature (property 1, `Pat.signatureMismatch`: the match's
  types unify with the signature's) and against its sorts (property 2: each
  filler's sort against its hole's under the type variables bound so far,
  and the result's against the rule's), as warnings of the export. Nothing
  fails on the examples, 330 firings on `semantics` among them, so neither
  is a diagnostic of `check` yet.
- **The laws proved are those of the cut** (#164, `SpliceModel.Sorts`):
  the two truncation laws, the cut below the sort, and compatibility
  monotone under the order. What passes through text stays tested: that a
  sort parses back, and the laws of `bind` and `expected`.
- **The lint skips rules of one pattern** (#165, `Validate.alikeRules`):
  a project's rule beside a pack's for the same constant gives one
  reading, not two. Pairs alike only through hidden coercions, which #99
  also asks for, are not covered.
