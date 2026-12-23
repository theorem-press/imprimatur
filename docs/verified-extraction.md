# Proposal: extraction, proved — a paper that checks clean is true of its Lean

Status: phases 0 to G built, 2026-12-10 to 2026-12-11 (the migration plan
below); phase H, the run proved to be the replay's, begun 2026-12-14: the
views' computations as syntax, the raw record, Lean as the oracle, and the
driver with its checked certificate are built, the export runs its covered
views by the driver, every example unchanged, and the model is restated
over the driver's programs, and each view of the export's own run is
proved to replay (`Model.viewReplays_of_export`), so that Theorems 13 and
14 hold of the export's run ("Phase H" at the end). Companion to `docs/verified-splicer.md`,
`docs/verified-extractor.md` and `docs/verified-validator.md`, which this
plan completes: those three proved the splicer, the layouts and the parser;
what is left of the trusted base is the extractor's adequacy, and this plan
removes it. The paper states the goal as two conjectures at the end of its
section "What is proved" (branch `storyline` of imprimatur-paper), in the
form the extractor would print them, until they are theorems.

## Goal

Today's top theorem, `SpliceModel.Theorem1.checkDoc_sound`, has the
hypothesis `W ⊨ b`: the bundle is true of a world. The world of a paper is
`Development.world`, a function of a `Development` and a `Notation`, and
that these stand for what the extractor gathers from Lean is the paragraph
"The hypothesis" of the paper's trusted base: which binders are variables
and which hypotheses, which rule a term matches, what a reading denotes,
and that the extractor renders as the model says and reports what the
validator refuses. None of it is a theorem, because all of it runs in
`MetaM`.

The theorem to reach, in the paper's terms:

> **A paper that checks clean is true of its Lean.** Let `E` be an
> environment, `R` the rules of a notation module, `rs` the requests of a
> document `d`, and `b = extract E R rs` the bundle the extractor that runs
> writes. If `check b d = []` then `world_R(E) ⊨ d` and `pollack_{E,R}(d)`.

Unfolded for one block `block k v r ∈ d`: there is a constant `c` with

1. `E.find? k = some c`;
2. `axioms E k ⊆ allowed d` and `¬ sorry E k`;
3. `r = fill (slots r) (render R v c.type)`;
4. for every formula `f` the rendering prints of a part `p`, there is a
   reading `rd` with `Exp (grammar R) (tokenize f) rd`,
   `E ⊢ ⟦rd⟧_R : type p` and `E ⊢ ⟦rd⟧_R ≡ norm_R p`, and every reading
   `rd'` of `f` with `E ⊢ ⟦rd'⟧_R : type p` is `rd`.

Everything named is a function on `Lean.Expr`, `ConstantInfo`, strings and
the shared modules, except the two judgements `E ⊢ e : τ` and
`E ⊢ e ≡ e'`, which are Lean's elaborator's: whether a denotation, a term
with metavariables at the positions the text does not write, has the
formula's type with its instances found, and whether it is definitionally
equal to the part at reducible transparency. They are the theorem's
parameters, as the sort algebra is the parser's, and the bundle records
their verdicts so that a small audit can recompute them.

A theorem *about the code that runs* means, as in docs/verified-splicer.md,
a Lean theorem whose subject is a constant the `imprimatur-export` binary
calls on its path, with no reimplementation between the two.

## Decisions taken

Taken on 2026-12-09, in the conversation that wrote the conjectures.

1. **Definitional equality, not skeletons.** `Denote.agrees` accepts a
   reading when `withReducible isDefEq` holds against the normalised part,
   *or else* when the two terms have the same skeleton (implicit arguments,
   instances, proofs, hidden coercions, numeral types and chain bracketing
   erased). The fallback goes. It exists for what the text cannot write: a
   hidden cast makes `n = m` the text of `(↑n : ℝ) = ↑m`, which no unifier
   recovers; a numeral has no type; a chain through a hidden coercion
   defeats the rebracketing. Measured on 2026-12-09 with
   `IMPRIMATUR_VALIDATE_DEBUG=1` (the gate, phase 0 below), the
   conjectures sample has 52 formulas of 515 that the skeleton alone
   accepts, and the paper has one of about 1,077:
   `"% ".toList ++ name ++ " is not a constructor".toList` for
   `("% " ++ String.ofList name ++ …).toList`, where the hidden coercion
   commutes with `++` only by a theorem.
2. **A hidden cast is shown where hiding it fails.** This is Wiedijk's
   fallback to a fail-safe syntax, applied to one coercion at a time
   rather than to the formula: the renderer prints with the notation's
   coercions hidden; where the one well-typed reading is not definitionally
   equal to the part, the coercions the part contains are printed (`↑x`,
   or `(x : τ)` where the target matters, `(2 : ℝ)` for a numeral) and the
   formula is validated again. Which coercions to show is a function of
   the term, decided before the text is written, so that the rendering
   stays a function of the statement and the rules, which conjunct 3
   assumes. The paper's sentence that imprimatur does *not* fall back to a
   fail-safe syntax changes to say where it does. Pollack-consistency
   strengthens in meaning: the text determines the term, not the term up
   to casts.
3. **The sort algebra is part of the published grammar.** The conjecture
   quantifies over the readings of `grammar R` under `leanSorts`, which
   Appendix A prints with the rules. No theorem relates the algebra to
   Lean's types; what is proved of it (`SpliceModel.Sorts`) and tested
   (`SortLaws`, `ChainLaws`) stays as it is. The alternative, proving that
   every reading Lean types is one the algebra admits, needs the oracle in
   the statement again and is not taken.
4. **The `lean` and index views are outside the theorem.** They print with
   Lean's own pretty-printer and are not read back; the theorem is about
   the views the validator checks.
5. **The oracle is recorded, then proved against.** Before any proof, the
   bundle records what Lean judged, and an audit program recomputes it.
   The theorem's residue is then concrete and inspectable, whatever the
   state of the proofs.
6. **The shared modules are a package** (taken 2026-12-10, for phase F).
   The model of the extractor imports the extractor (`extract/`, which
   imports Lean) and the splicer's model (`SpliceModel`, in `splice/`),
   and the two shipped packages each carried byte-identical copies of the
   modules they share, under one module name, which Lake cannot resolve
   in one workspace. The copies are now one Lake package, `bundle/`
   (`imprimatur-bundle`, modules `ImprimaturBundle.Bundle`, `Layout` and
   `ReadBack`, namespaces `Imprimatur.*` as before), which both shipped
   packages require by path and which depends on nothing, so a host
   project's pins are undisturbed (DESIGN §4, constraint 6, reworded). The
   module prefix changed from `Imprimatur` because a Lake library owns
   every submodule of its roots: the extractor's library `Imprimatur` would
   claim `Imprimatur.Bundle` as its own. The alternative, a `model/`
   package with a lint-checked copy of `SpliceModel`, was not taken: the
   theorem would then be about a copy of the splicer's model, with a
   byte-equality lint as the link.

## Phase A, as built

Built on 2026-12-10 (branch `casts-shown`). What differs from the plan
above, each taken because a run asked for it:

- **Levels, not one round.** `Render.Ctx.explicit` is 0, 1 or 2: at 1 the
  casts of what is no numeral are shown, as `(x : τ)`, and `∃` binders get
  their types, as `∀` binders have; at 2 the casts of numerals too. A
  formula whose text at one level denotes another term, or determines the
  formula only through holes the text leaves open, is rendered at the next;
  a text no more explicit than the last is not read again; the least
  explicit text that denotes the formula is printed, and one that agrees
  only by filling holes serves when no text closes them; a formula that
  denotes the formula at no level keeps its first text and is reported on
  it. The validation log records the level (`explicit`).
- **One built-in form, `ascription`.** `(x : τ)` is read at any sort, since
  its sort is the type written, and denotes `x` at `τ` as Lean elaborates
  the ascription: as it is when its type unifies, else through the coercion
  Lean finds (`coerce?`), else fit through the notation's rules. The
  numeral rule `OfNat.ofNat n => n` is no longer a coercion rule for the
  fit: a variable is not a numeral, and `OfNat.ofNat a` at a type with
  `OfNat` for every `n` typed where `↑a` was meant.
- **Reducible and instances.** `agrees` unfolds instances as well as
  reducible definitions: `Int.cast i` at `ℤ` is `i`, as Lean's `(i : ℤ)`
  elaborates it, and `a + 0` is `a` by Lean's offset support, but `a · 1`
  is still not `a`. The paper's "refuses `n + 0` for `n`" becomes "refuses
  `n · 1` for `n`" (phase G).
- **What Lean makes of the text on its own.** Unification with the formula
  filled every hole the text left open, so `2 / 4 · 4 = 0` passed as the
  integers' division. The denotation now does what the elaborator does at
  the end of a term: the instance problems still open are tried once an
  argument has a head constant to search by (`Membership ℤ (List ?β)`,
  whose one instance fixes `?β`), and those still open are given Lean's
  default instances, the highest priority first across all of them
  (`instHAdd` ties an operator's types before `instOfNatNat` makes a
  numeral a natural), each in the hole's own local context, since a hole
  made under a binder is `?m' n` once the binder closes and its real
  pending hole is `?m'`. A hole that remains (a binder's type nothing uses,
  an implicit argument such as a dependent function's motive) is reported
  as open, and filled from the formula only when no more explicit text
  closes it.
- **A put-off fit follows its placeholder.** `resolvePostponed` skipped a
  placeholder unified with another hole as "assigned" (`Fin ?n` against
  `Fin ?n'`), and the bound of `∀ j : Fin 100` stayed open; the skeleton
  hid it. It now resolves through the hole the placeholder became.
- **A λ over a proof stays in argument position.** `Render.normalise`
  stripped every λ over a proof, which made `dite c (fun h => t) (fun _ =>
  e)` ill-formed and `if h : c then t else e` a misread once the skeleton
  no longer hid it. It strips a λ only where the renderer writes it as a
  form.
- **A gap is not a misread.** A λ over a pattern or a case analysis
  denotes a metavariable (#41's remaining gap); where unification does not
  fill it, the formula is reported as not validated, naming the gap, not
  misread, and not rendered again. The Notation fixture's `logic` theorem
  shows one, which the skeleton used to accept.
- **Granularity.** The casts are shown for the whole formula that failed,
  so a conjunction in the `math` view with one conjunct that needs a cast
  shows them all; the `prose` view, whose conjuncts are formulas of their
  own, shows only the one. Showing casts in the failing subterm alone is a
  refinement left for later. A shown cast inside a call form doubles the
  parentheses, `f((j : ℕ))`.

- **Bottom-up where Lean is bidirectional.** An ascription `(N : ℝ)` on
  a bound `N` whose type nothing had fixed yet made `N` real, where a
  later use `F N` with `F : ℕ → ℕ` makes it a natural; it is now put off
  until the fits put off have fixed what they can, and resolved in the
  order met. A λ whose binder's type nothing in the body fixes, which Lean
  would take from the type expected where the λ stands, gets its type
  written at level 1 (a typed λ form in the grammar). A text with no
  well-typed reading is retried with the casts shown, not reported at
  once. An `∃` binder over a class is a local instance.

**The sample, with the casts shown** (`sweep/results/2026-12-10-casts-shown.md`
in the paper repo): of 515 formulas, 495 validated, 18 misread, 2
ambiguous, against 476, 37 and 2 before; 57 formulas are rendered at
level 1 and 7 at level 2; of the 52 the skeleton alone accepted, 47
validate and 5 do not; 24 formulas that were misread or ambiguous before
validate now, since the instances the text leaves open are tried once an
argument has a head constant to search by, and defaulted as Lean defaults
them. The five left (three statements) are follow-ups in the denotation:
a rule whose binder is in a λ of its pattern (`lim_{N → ∞} F N / N`)
resolves the use that fixes the binder's type in a scope of its own,
so the ascription after it sees the type open; a product chain whose
operands are put off against each other; and an `∃` over instance
binders whose two terms print alike and still differ.

What the goldens changed on: the Mathlib pack's floor-and-ceiling sum
(`(⌊x⌋₊ : ℤ) + (⌈x⌉₊ : ℤ)`) and its coercions theorem (`(q : ℝ) = x`,
`(m : ℕ) = 1`); the Notation fixture's `binders` theorem (`∃ a : ℕ, ∃ b :
ℕ, a = b`, the types the text left open) and its `logic` theorem (the gap,
reported); uktax's `HICBC` definition (`200 · (j : ℤ)`), its `Fin`-bound
steps (`(j : ℕ) + 1`, `∃ j : ℕ_{<100}`). A new fixture theorem,
`Notation.casts`, has a formula for each level.

## Phase B, as built

Built on 2026-12-10 (branch `audit`). What differs from the plan:

- **A table of terms, not serialised strings.** `Trust.ser` is a Merkle
  hash, not a serialisation: anything longer than 64 characters is its
  SHA-256, and no program can rebuild the term from it. The bundle instead
  carries a table, `terms`, of Lean's `Expr` as data (`Imprimatur.Node`,
  bundle/ImprimaturBundle/Bundle.lean): one node per distinct subterm, children by index,
  so that a subterm shared by the statement, the formula and its
  denotation is written once, and universe levels as nodes too. Every
  node is an array of scalars, one line of the file. The Notation fixture's
  433 formulas take 1,600 nodes.
- **Scope and holes as data.** A formula is read back under the binders
  the renderer has opened, so its terms have free variables: each record
  carries the local context as `scope`, the declarations in order with
  their types (and a `let`'s value) over the variables before them; the
  audit opens them again with `withLocalDecl`, which makes an instance
  binder a local instance. A metavariable the denotation leaves open after
  it has agreed (a predicate that reduced away, a proof) is a named hole,
  `?0`, `?1`, …, recorded with its type, in an order where each type
  mentions only the holes before it; the audit makes a fresh metavariable
  of each. Binder names are recorded without macro scopes, so the file is
  the same on every run.
- **The audit is a mode of the extractor.** `imprimatur-export --audit
  bundle.json` loads the development as an export does, decodes the terms
  and asks Lean: that each entry's recorded statement is the type of the
  constant its key names (`Expr` equality up to α, metadata stripped); and
  for each formula with a denotation, `check`, that its type is
  definitionally equal to the formula's, and `withReducibleAndInstances
  isDefEq` against the formula as read, which must come out as the bundle
  recorded (`Imprimatur.Audit`). `imprimatur audit` runs it on
  `.imprimatur/bundle.json` through the same wrapper as `build`, in every
  mode (decision 3). The extractor's own `wellTyped` is not rerun: once
  the denotation is a term, Lean's `check` and `isDefEq` are the
  judgement, and the audit asks them and nothing of imprimatur's.
- **Fields added, no schema bump.** The fields are optional, as the
  schema's rule for a major version has it (DESIGN §8); a bundle without
  them is from an older extractor, and the audit says so rather than
  guessing. Challenge entries, exported from their own environment, are
  skipped and listed.
- **What is recorded of a formula that did not validate.** Its terms, and
  its denotation when it had exactly one well-typed reading (a misread,
  or a gap), with `agrees` false: the audit confirms the disagreement too.
  A formula with no reading, two, or one ill typed is recorded without a
  denotation. A formula is recorded only when its text is final (reported
  or accepted, or at the last level), so the levels of phase A leave one
  record per formula.
- **What the audit does not yet check.** That `normalised` is `part` as
  the notation reads it (`Render.normalise` is still `MetaM`, phase E
  makes it pure and shared), that the formula's TeX reads back as the
  recorded denotation (the parser is proved; the denotation is phase E),
  and anything of the rendering (phases C and D). The audit is Lean's two
  judgements on recorded terms, which is what the end-to-end theorem takes
  as its parameters.

## Phase C, as built

Built on 2026-12-10 (branch `gather`). What differs from the plan:

- **The oracle is Lean's judgement, not a refusal.** The plan had a binder
  the syntactic rule cannot decide reported as not rendered. The rule's
  question is whether `E ⊢ t : Prop`, Lean's typing judgement, which the
  end-to-end theorem already takes as a parameter (it is what `typed`
  asks of a denotation); so where the syntax is silent, the gatherer asks
  Lean, and nothing is refused and no hypothesis is added. The gatherers
  are written over any monad with the oracle as a parameter
  (`Gather.statement`, `Gather.conclStep`): the extractor's is
  `Render.propOracle`, the syntax first and `Meta.isProp` after; the
  model's will be pure.
- **The syntactic rule.** `Gather.isProp?`: a `Sort` is not a proposition;
  a `∀` is one when its body is; a `let` is read through; a constant or a
  bound or free variable applied has the type of its head with as many
  binders stripped, at the arguments (`@id Prop True : Prop`, which an
  uninstantiated body would misjudge), and that type decides: a `Sort` by
  its level, a `∀` or a variable or a type headed by an inductive, a
  constructor, an axiom or an opaque is no `Sort`, and a head that is a
  definition, a recursor, a projection or a redex may unfold to one and
  is undecided. The extractor's local context is part of the pure view
  (`Env.fvarType?`), since the views gather under binders they have
  opened.
- **Where it is used.** `statementParts` (the `math`, `prose` and `clauses`
  views and quoting), `gatherConcl`, the rules view's premises, the
  `clauses` signature row, the grammar view's predicate test
  (`conclusionSort?`) and its fields' types (`fieldTypes`, the
  projections' types instantiated, in place of `inferType`). The views
  open the binders the gatherer sorted, with `withLocalDecl`, and render
  as before; the rendering is phase D.
- **The measure.** Every fixture's export compares each syntactic
  decision with Lean's (`gatherCheck`), and the goldens are byte for byte
  what they were: 775 binders decided, 0 left to Lean, 0 against Lean.
  The formal-conjectures sample (100 statements, `IMPRIMATUR_GATHER_DEBUG=1`
  on the three batches): 343 binders decided, 0 left to Lean, 0 against.
  The examples (external 1, minimal 7, semantics 88, uktax 110 binders):
  all decided, 0 left to Lean, 0 against. The rule decides every binder
  met so far; the oracle is there for the one it cannot.
- **Not in `bundle/`.** The plan put the gatherer in the shared module.
  The splicer may import nothing of Lean beyond `Lean.Data.Json`
  (`lint/splice-imports`, DESIGN §4), and `Expr` is Lean's, so
  `Imprimatur.Gather` is the extractor's. The same goes for phase F: a
  model that takes `Expr`s and an environment, `Development.ofEnv`, cannot
  live in `splice/SpliceModel`; it needs a home that imports both the
  model and Lean, the extractor's test package or a package of its own,
  and the adequacy theorem with it (decision 5, below).

## Phase D, as built (first part)

Built on 2026-12-10 (branch `pure-render`). The phase is in two parts: the
readings, built here, and the monad, to come.

- **The readings.** `Imprimatur.Typing` reads a term's type off the term:
  `typeOf`, a constant's declared type at its arguments (a binder
  stripped per argument, reducible definitions unfolded where a binder is
  not showing), a bound variable's binder type lifted to its use, a free
  variable's from the local context, a `Sort`'s, a λ's and a `∀`'s from
  their parts, a literal's, a projection's from its field's type; `whnf`
  with a delta predicate and fuel (`whnfR` for reducible constants,
  `whnfD` for every definition), which also reads `let`s through, reduces
  a λ applied and a projection of a constructor; `sortKey`, the
  elaborator's `Notation.sortKey` line for line with the readings in
  place of `whnfR`, `whnf` and `inferType`; `functionTypeOf?`, a type that
  is a function type by definition, decided only when nothing more could
  unfold. Each returns `none` where it cannot decide what the elaborator
  would, and the renderer then asks Lean (`Render.typeOracle`,
  `sortOracle`, `chainHomogeneous`; `propOracle` from phase C).
- **Where they are used.** `sortOf` (every atom's sort for the grammar,
  the formula's sort for the parser), `shownSortOf`, a chain's
  homogeneity in `normalise`, the target type of a shown cast, the
  projection of a class with one field (`instanceHypothesis?`), and the
  renderer's uses of `isProp`. A literal pattern (`Pat.lit`, a closed
  subterm elaborated at `latex_notation`) matches by syntactic equality
  up to α and metadata, with `isDefEq` asked only to compare.
- **The measure.** Every fixture's export compares each reading with
  Lean's (`ReadCheck`), and the goldens are byte for byte what they were.
  Fixtures: sorts 4,868, propositions 1,446, types 196, literals 37,
  chains 5 decided from the term, 0 left to Lean, 0 against Lean. The
  examples (external, minimal, semantics, uktax): sorts 810, propositions
  266, types 21, literals 622, all decided, 0 left to Lean, 0 against.
  The formal-conjectures sample (100 statements): literals 145,
  propositions 2,231, types 356 all decided; sorts 4,784 decided and 104
  left to Lean, 0 against. The 104 are variables that are not in the
  local context where their sort is asked, and terms over them: Lean
  sorts those from the head alone, or fails to `*`, and the reading
  declines rather than guess.
- **The scope, second part.** The renderer no longer reads Lean's local
  context for what it says of a variable: `Render.Ctx.scope` holds the
  binders it has opened, each variable's name and type, and `scopeName`
  and `scopeType` read it (`withBinder`, `withTelescope` and `withRenames`
  maintain it, and open or rename Lean's locals alongside, for
  validation's judgements and Lean's printer). A rule's pattern binders
  and a `case`'s pattern variables enter the scope through the matcher's
  `Opener` (`Render.mkOpener`), the one place the matcher opens locals.
  On the fixtures the renderer reads a variable from its scope 5,652
  times and from the local context not at all; the goldens are unchanged.
- **The context names what is Lean's, last part** (branch `pure-ctx`).
  What the rendering still asks of Lean is a field of `Render.Ctx`: the
  environment's view (`env`, `Gather.Env` taken once, with the scope's
  variables' types, `ctxEnv`), which the readings of types and
  propositions consult instead of Lean's state; the coercion functions
  (`coe`); Lean's printer (`printer`, for a subterm nothing renders, which
  the check reports as not validated, and for a tooltip's type); and
  Lean's matcher (`matcher`, a `case`'s equations). A category's type
  unfolds by the view's `whnfR`, a structure field's type is read from the
  scope. What is left outside the fields: the locals opened alongside the
  scope (fresh identifiers, and the context the judgements need), the
  oracles' fallback to Lean where a reading is undecided, and validation,
  which is Lean's by design. `RenderM` was still `ReaderT Ctx MetaM` at
  this point; the two bullets below make it a reader over any host.
- **The matcher first** (branch `generic-render`). `Pat.matchExprK`,
  `matchExpr`, `tryMatchK` and `tryMatch` are written over any monad with
  a `MatchHost`: the environment's view (a constant's explicit arguments,
  `explicitArgs`, `explicitArgsLoose` and `splitAfterExplicit`, are pure
  over it), `binder` (a binder pattern's local), `rename` (a `case`'s
  pattern variables), `destructure` (a `match` on a variable) and `lit`
  (a literal pattern's term, the same term up to α and metadata). Lean's
  host (`leanMatchHost`) is what the extractor passes; the renderer's
  (`mkOpener`) records what it opens for the scope.
- **The renderer's monad** (branch `generic-render`, with the matcher).
  `Render.Host m` is a class of what rendering asks of its host, and
  every function of `Render.lean` is written in `RenderIn m := ReaderT
  (Ctx m) m` over any `[Host m]`; `RenderM := RenderIn MetaM` is the
  extractor's, and the notation modules' custom views, which are written
  in it, are untouched. Lean's instance (`instHostMetaM`) closes the
  module; a reader over a host is a host (`Host (RenderIn m)`), so the
  renderer's code asks the host directly. What differs from the sketch
  above: a class, not a record in the context (a record with operations
  polymorphic in their result would lift the context a universe, out of
  `ReaderT`); the oracles stay the renderer's, generic, and the host
  answers only the judgements they fall back to (`isProp`, `inferType`,
  `defEqR`, `isProof`, `typeKey`), so the readings are shared by every
  host and the theorem's parameters are the judgements alone; validation
  stays generic too, with the host asked for the elaboration of a reading
  (`denote`, `wellTyped`, `agrees`, `openHoles`), a budget (`guard`), and
  the record (`record`); the context's references are cells of the host
  (`Cell m`: a reference in Lean, a state slot in a model), so the context
  needs no `CtxData` split; the printer and the matcher move from the
  context's fields to the host (`print`, `matcher`, `isMatcherApp`, and
  `destructure` and `litEq`, from which the matcher's host is built); the
  synonym equations are elaborated once per notation by Lean
  (`Imprimatur.Synonyms`, moved out of the renderer) and handed to it as
  data (`Ctx.synonyms`, `Ctx.synonymTemplates`), as are the grammar
  categories and their style (`Ctx.categories`, `Ctx.categoriesStyle`),
  which the renderer read from the environment's extensions. The rest of
  the host is the extractor's plumbing: locals (`withLocal`,
  `withRenamed`, `localName?`, `localType?`), `instantiate`, `attempt`,
  `moduleOf?`, `transform` and `applyEquation` (for the synonyms), `event`,
  `now`, `heartbeats`, `flag`, `eprintln`, `trace`, `checking`, `note`,
  `timing`, `logging`, `log`. Goldens and the examples' papers are byte
  for byte what they were.
- **The views over the host** (branch `generic-views`). The `math`,
  `prose`, `rules`, `grammar`, `clauses` and index views are written in
  `RenderIn m` too. What they asked Lean for beyond the terms is the
  host's metadata: `docString?`, `eqnTypes?` (a definition's equation
  lemmas, which Lean generates on demand, so their types come from the
  host and not from the environment's view, a snapshot), `auxiliary`
  (recursive, or a helper), `delta?`, `endsInProp`, `signature`,
  `typeCode` (a type as Lean prints it), `notationConsts`, `events`, and
  `fail` for a view's error. The notation module's declarations the views
  read are context data (`conventions`, `rulesStyles`, `ruleLabels`,
  `categoryArgs`); a structure's fields and whether a name is a structure
  are the environment's view (`Gather.Env.isStructure`). Two functions
  that opened Lean's locals to rename or rebuild binders are written over
  the term's own binders instead: `nameEqnBinders` (an equation lemma's
  binders named after their categories, a pure function of the term, the
  view and the categories) and `unfoldStatement`. The `lean` view stays
  `MetaM`: it is Lean's text, trusted as Lean is. Goldens and the examples'
  papers unchanged. With this, `extract/Imprimatur/` mentions `MetaM` at
  extraction time only in the hosts' instances, `Entry.lean`'s
  orchestration, and the `lean` view; phase F's `extract` can instantiate
  the renderer and the views at a pure host.

## Phase E, as built (first part)

Built on 2026-12-10 (branch `pure-denote`). What differs from the plan:

- **The skeleton, not a pure `Denote.run`.** The plan had the denotation
  built purely with holes as data and `fit` reduced to `coerce?`. The
  denotation as it stands is elaboration through and through: a fit
  decides by unification where a coercion goes, a fit put off waits for a
  sibling to fix a type, the operands of `a ++ b` are brought to one type,
  the instances left open take Lean's defaults. That is what the elaborator
  does with the text, and it is what the theorem's `typed` oracle stands
  for. What is pure is the term *before* elaboration: the skeleton
  (`Imprimatur.Skeleton`), a hole at every position the text does not
  write, every choice the elaborator could make given (rules of one shape,
  a chain's two bracketings), a function of the reading, the rules, the
  atoms and the environment's view (`candidates`).
- **Refinement.** The denotation refines a skeleton (`refines`): holes
  filled; a coercion inserted around a subterm, by Lean's registered
  coercion functions (`coeExt`) or the notation's coercion rules, applied
  further where a function was coerced (`⇑f x`); a value wrapped as
  `fun h : p => a` where a function from a proof was expected; the rest the
  same term up to binder names, universe levels and metadata. On the
  fixtures every one of 1,073 denotations refines a skeleton, on the
  examples every one of 299, on the formal-conjectures sample every one of
  503. Two things had to be learnt on the way: the skeleton's holes carry
  their binders' types (`Gather.Env.mvarType?`), since `Subtype.mk a` has a
  proof binder whose type, `?p a`, is a proposition only once `?p`'s type is
  known; and a hole the elaborator left open in the denotation, applied to
  the binders it was made under (`?m O O' N`, a formula validated up to its
  open holes or not validated), is consistent with anything, as a hole of
  the skeleton is.
- **Recorded and audited.** Each formula's record carries the skeleton its
  denotation refines (`skeleton`; a skeleton's holes are `?` nodes named
  in no list, standing for anything), and `imprimatur audit` decodes both
  and checks `refines` again. The conjecture's ⟦rd⟧ is then precise: a
  term that refines a skeleton of `rd` and that Lean types at the part's
  type and finds definitionally equal to the part as read. That the
  skeleton is one of `candidates(rd)` is the extractor's claim, pure, for
  the model of phase F; the audit does not recompute the reading.
- **`normalise`, second part.** `Render.normalise` walks the term under its
  own bound variables, the binders' types as its context, and no longer
  opens locals: a function of the term, the rules and the oracles
  (`propOracle`, `chainHomogeneous`, `typeOracle`, each now taking the
  context). It is `partial` still, and in the extractor, not `bundle/`
  (`Expr`), so "total and shared" is not met as written; what is met is
  that the audit computes it again for every recorded formula and requires
  the recorded term, up to the holes the synonym equations leave open
  (`Skeleton.refines` with no coercions, both ways), which closes the gap
  phase B left ("what the audit does not yet check"). The synonym
  equations are computed once per notation (the template of each synonym
  read back in the rest of the notation and denoted, which is elaboration,
  at notation time as a pattern's is) and are data thereafter.
- **What remains Lean's in validation.** The two judgements, and the
  denotation's elaboration that the skeleton's refinement describes: the
  host's `denote`, `wellTyped` and `agrees` (phase D, the monad).

## Phase F, design (2026-12-10, for review)

Written after phase D closed and the bundle package was built (decision 6),
from a reading of `SpliceModel.Validator`, `Views`, `Basic` and `Summary`
against the extractor as it now is. What the plan's phase F row assumed,
and what is found:

- **The abstract model's views are coarser than the extractor's.**
  `Development.render` prints `prose` by `proseLayout` over the printed
  parts and `rules` by `figureLayout`, which is what the extractor does
  (both layouts are the shared module's); but every other view is "one
  part, printed" (`formula v S`), and `document_pollack_formula` reads the
  block's whole text back as that part. The extractor's `math` view of a
  theorem renders each hypothesis and the conclusion as its own formula,
  each validated on its own, and composes them as a `Doc` broken at the
  view's width (`\LeanMath{h₁ \wedge h₂ \implies c}` with `\LeanBreak`s);
  `grammar` and `clauses` print rows with slots (`\leanslot{id}{doc}`),
  whose default texts are docstrings; custom views print anything. So
  adequacy cannot be stated for those views until `Development` has their
  shape: an anatomy per view, as `Prose` and `Rules` have, with a layout in
  the shared module (`mathLayout` over `Doc`s, since the breaking is the
  `Doc`'s, not the strings'), and slots as segments with their default
  text as data. The first version of the theorem can cover `prose`, `rules`
  and `math`, and leave `grammar`, `clauses` and custom views outside with
  `lean` and the index views (decision 4 extended), since the paper's
  conjectures are about statements.
- **A part is a term in a scope.** The parts of a statement are subterms
  under the binders the view opened: terms with free variables whose
  names and types are the renderer's scope (`Ctx.scope`). `Part := Expr`
  alone does not print; `Part := Scope × Expr` does, with `print` the
  renderer at a pure host in a context with that scope.
- **The renderer is `partial`.** 49 definitions on the formula path
  (`render` and its mutual block, `normalise`, `withTelescope`, the
  gatherers' telescopes) are `partial`, so Lean has no equations for them
  and nothing can be proved of them by unfolding, which the phase F row
  assumed ("adequacy by unfolding"). Each recurses on a term through
  `instantiate1`, which is not structural; a fuel argument (the term's
  depth, or `Expr.approxDepth`) makes them total. This is mechanical, and
  it must come before any proof about the running code; without it, the
  model's `extract` can be *defined as* the generic code at a pure host
  and run, but not reasoned about.
- **`validate` is more than `Accepts`.** The model's `Validator.Accepts`
  is: the parser returns readings with no flag set, exactly one is
  `typed`, and that one `denotes` the part. The extractor's `validate`
  has, besides, the two further levels of explicitness, the synonym
  rewrite of an ill-typed reading, gaps (a λ over a pattern), variables
  that print alike, the category check, and the record for the audit. The
  proof that "no problem reported" implies `AcceptsAll` is a proof about
  that logic, and it needs `normalise` total. (As built: `validate` was
  split into what is read, as data, a pure decision, and the report;
  `typed` and `denotes` are the judgements as recorded, the synonym
  rewrite included; see "The verdict" below.)

The staged plan, in the order the pieces unblock each other:

1. **A pure host, and replay** (the first deliverable, and the concrete form
   of decision 5). `Model.Host`: a state monad over a `Model.State` (the
   cells, a counter for fresh locals, the logs), whose judgements
   (`isProp`, `inferType`, `defEqR`, `isProof`, `typeKey`, `denote`,
   `wellTyped`, `agrees`, `openHoles`, `instantiate`) are answered from a
   table of recorded judgements, and whose metadata (`docString?`,
   `eqnTypes?`, `signature`, `typeCode`, …) is data; `print` and
   `matcher` as parameters; `fail` as `Except`. The extractor's export
   path is run over it: `extract E R meta judgements rs`. The audit grows
   a `--replay` mode: with the bundle's records and a table of Lean's
   answers recorded during the export (the bundle gains them, as it gained
   the terms), the pure host re-renders every entry and the bundle must
   come out byte for byte. This shows, by running it, that the bundle is a
   function of the development, the rules and the recorded judgements, and
   it is what the adequacy theorem will later state. Two weeks.
2. **Totality.** Fuel through the renderer's mutual block, `normalise`,
   the telescopes and the gatherers' loops; `partial` removed on the
   formula path; goldens unchanged (the fuel is never reached on a term's
   own depth). One week.
3. **The model's shape.** `Development` with an anatomy per covered view
   (`math` added: hypotheses and conclusion as parts, `mathLayout` in the
   shared module, and the extractor's `mathDoc` written with it, goldens
   unchanged); `Part := Scope × Expr`; `Notation.print` to `Doc`. The
   abstract theorems (`Development.sound`, `document_pollack_*`,
   `Summary`) re-proved for the new shape. Two weeks.
4. **`ofEnv`, `ofRules`, and adequacy.** `Development.ofEnv E meta` and
   `Notation.ofRules R judgements`, defined as the pure-host run of the
   extractor's gatherers and renderer, so that `Development.extract (ofEnv
   E) (ofRules R) rs = extract E R meta judgements rs` holds by unfolding
   the (now total) definitions; and `problems v S = #[] → AcceptsAll S`,
   the proof about `validate`'s logic. Three weeks, the uncertain one.
5. **The theorems.** `clean_paper_true_of_lean` and `block_shows` from
   `Summary.paper_true` and `document_pollack_*` at `ofEnv`/`ofRules`;
   `lint/axioms`; the paper's conjectures generated from the Lean. One
   week.

What stays trusted at the end: Lean's judgements as the host answers them
(recorded, audited, replayed), the splicer's parsing of the paper
(`checkDoc_sound`'s hypotheses), and the shared modules' totality lint. The
estimate is nine weeks against the row's three; the difference is the
totality step and the views' shape, which the row did not see.

## Phase F, as built (first step)

Built on 2026-12-10 (branch `pure-host`), the first step of the staged plan
above, with what it found:

- **The record.** `imprimatur-export --judgements` has Lean's host record
  every answer it gives (`Imprimatur.Judgements`): the judgements the
  readings fall back to, `instantiate`, the elaboration of a reading
  (`denote`, `typed`, `agrees`, `holes`), the printer, the matcher, a
  synonym's equation applied, the equations themselves, and the metadata
  (a docstring, equation lemmas, a signature, a type's code, a module). A
  record is the question as the replay will ask it: the local context as
  the formula records write a scope, the term arguments interned in the
  bundle's table *uninstantiated* (a host that cannot assign a hole must
  spell the same question), a variable outside the local context (an atom
  of a formula rendered under a binder since closed) as a hole named by
  its order, and the answer with any term as an index. A question asked
  before is on record already. On uktax, 1,856 records; the bundle grows
  from 0.5 to 1.1 MB.
- **The host.** `Imprimatur.Replay`: a reader of the record and a state
  (locals of its own with fresh names, the holes decoded with their
  recorded types, the table, the formula records written, the index's
  events), with failure; its cells are references, and so is its state,
  since Lean's `try … catch` keeps what a failed computation did. Every
  operation of `Render.Host` is a lookup, except the locals, the literal
  comparison (syntactic), `fail`, `attempt` and `guard`; the record module
  is written over a host too (`Record.Host`), so the replay writes its
  records as Lean does.
- **The replay.** `imprimatur-export --replay bundle.json` renders every
  entry's covered views again (`math`, `prose`, `rules`, `grammar`,
  `clauses`, of a declaration, a group or a display) over the replay's
  context built from Lean's for its data, and compares; `imprimatur
  replay` exports with the record and replays. On uktax: 73 entries, 61
  views rendered again, 0 differ, 0 judgements missing. The e2e tests
  replay every example.
- **What it took to agree.** Four things, each a place where the two
  hosts spelt a question or an answer differently: the synonym rewriting
  opened binders in Lean (`Meta.transform`) and not in the replay, so it is
  now one traversal over the term's own bound variables in every host
  (`Render.transform`), and the host's `transform` operation is gone; the
  record instantiated metavariables while the replay cannot, so a
  question is spelt uninstantiated, and the formula record's denotation
  and normalised term are instantiated through the host
  (`Host.instantiate`, itself recorded) before they are recorded; a
  synonym's equation was named by its rule's origin and template, which
  two rules may share, so it is named by head, pattern and variant too;
  and whether an argument is a proof, asked of every argument written,
  was Lean's alone, and is now read off the term (`proofOracle`), with
  Lean's answer the fallback. Three further operations were made the
  renderer's rather than the host's: destructuring a `match` (over the
  host's matcher), the synonym templates (pure), and the matcher's answer
  (`Render.Matcher`, four fields, instead of Lean's `MatcherApp`).
- **Totality (step 2).** The 49 `partial` definitions on the formula path
  are `def`s: each recursion that is not structural on the term (a binder
  opened with `instantiate1`, a `let` read through, a chain collected, a
  pattern's children in an array) is structural on a fuel instead, a
  million steps (`Gather.maxFuel`), out of which a function answers its
  simplest fallback (an empty rendering, no reading, no skeleton). The
  renderer's mutual block, `normalise`, the telescopes, `transform`, the
  readings, the matcher (`Pat.matchExprKF`, its loops over constraints and
  arguments included), the pattern's structure, the synonym templates, the
  skeleton's three blocks, `refines` and `mismatch`, and the views'
  recursions; where a function is called from outside with its old
  signature, the fuelled one has an `F` suffix and the old name supplies
  the fuel. Lean's structural recursion compiles the renderer's block in
  about a minute. Goldens unchanged. With this, the generic code has
  equations, and a proof about the extractor is a proof by induction on
  the fuel.
- **The model's shape (step 3, first part).** `Layout.Math α` in the shared
  module is what the `math` view says, in each of its forms: `implication
  hyps concl`, `definition name args body`, `typed name type`, `formula`
  (`forall`), `rule` (`rule`), `equations` (`def`); `Layout.mathDoc` and
  `Layout.mathLayout` set it out as the extractor did, line for line (the
  `\LeanMath` wrapper, the width at three quarters, `\inferrule`, the
  aligned rows), and `Views.Math` builds the data and calls the layout;
  goldens unchanged, once the conclusion was rendered before the hypotheses
  again (the records keep the order the formulas are read back in). In the
  model, `Notation.print` is a part's document and `Notation.text` its one
  line; `Development.math : View → Stmt → Option (Math Part)` replaces the
  one-formula `formula`, for every view that is neither prose nor rules,
  with `width`; `AcceptsAll`'s third clause is over the parts of
  `math`; the anatomy has `printDoc`, `math` and `width`, and
  `Anatomy.Sound` two clauses more, discharged by `Development.sound` as
  the prose ones are. `Anatomy.Math v r S` says the body is the math layout
  of the parts the view says and each part's formula reads back as its
  part: no parser undoes the layout (the splicer reads no math block
  apart), so the theorem is about the layout of these parts, not a
  decomposition of the text; `math_true`, `document_pollack_math` and the
  summary's `ReadsAs` follow. `lint/axioms`: 1,008 theorems on the standard
  axioms. Still to do in this step: `Part` as a term in its scope
  (`Array Binder × Expr`, the shape of the bundle's formula records), which
  `ofEnv` needs in step 4.
- **Gather, then print (step 4, first part).** The views are written in
  the model's shape: `Views.Part` is a term over the binders the view had
  opened when it found it (name, binder info, type over the earlier ones),
  with the renderings a metavariable convention gives its variables, by
  position, and whether it is a `case`'s pattern; `partOf` abstracts the
  renderer's scope into one, `withPart` opens it again and `printPart`
  renders it. `proseParts`, `mathParts`, `ruleParts` and `equationParts`
  gather; the views print with the layouts' monadic maps (`Prose.mapM`,
  `Math.mapM`, `Rule.mapM`, in the order the parts are listed) and then set
  out as before. `Layout.Prose α β`: a definition shown in prose is what the
  math view says of it (`β`, a `Math` of parts; its one line of text,
  `Layout.mathText`, once printed), where the model had one formula and the
  extractor a composite the model did not describe. The witness of *there
  is x such that* is a part, read back, where it was the variable's name
  alone: the model always read it back, and the extractor now does. The
  goldens change in those two ways and in the order of the math view's
  records.
- **The pure host, and isolation (step 4, second part).** The replay's
  host is pure, `ReaderT Env (ExceptT String (StateM State))`, and running
  it a function (`Replay.run : Env → State → ReplayM α → Except String α ×
  State`); the `EIO` host with reference cells is gone, and `imprimatur
  replay` runs over the pure one (uktax: 61 views, 0 differ). Its state is
  a world (locals, fresh names, the holes' types, the table) and logs (the
  rules used, the problems, the atoms and the binders opened as slots, the
  formula records, the index's events, the questions missing, the
  failures). The adequacy theorem needs a part's printing to be a function
  of the part, which a run in whatever state the view reached is not, so
  the host has one operation more: `isolated x` runs `x` in the record's
  own world (no locals, the bundle's table; `Env.world₀`) from empty logs,
  restores the world and appends `x`'s logs to the earlier ones. `printPart`
  and the gatherers (`proseParts`, `mathParts`, `ruleParts`, the math
  view's parts) run isolated; in Lean's host `isolated x = x`. What
  `isolated` returns and logs is, by its definition, `Replay.run env
  (initial env) x` up to the logs' concatenation, which is the lemma the
  model's `ofEnv` and `ofRules` rest on: `(parts).mapM printPart` from any
  state is `parts.map (print env)` with the problems concatenated, by
  induction on the parts.
- **`ofEnv`, `ofRules`, adequacy (step 4, third part).** In `model/`,
  `Model.Record` is the record and the renderer's context; `eval R x` runs
  a computation of the renderer over the pure host from the record's own
  world, a function. `Development.ofEnv E R width` has Lean's constants as
  statements, the extractor's `Part`, `gather := eval (proseParts c)`,
  `math v c := eval (mathPartsWith c opts)`, `ctors := eval (rulesParts …)`
  when every item is a rule, and the metadata (`Meta`: kind, statement,
  trust, hashes) as parameters; `Notation.ofRules R V` is a validator `V`
  (a parameter still) with `print := eval (printPart p)`. `Model.Adequacy`
  proves the extractor adequate to them: `Returns env x b` says `x` answers
  `b` from every state it answers from; it is closed under `pure`, `bind`,
  `map`, `if` and the layouts' monadic maps (`Math`, `Prose` with its
  statement, groups, hypotheses and conclusion, `Rule`, `Item`), and an
  isolated computation returns what it answers from the record's own world
  (`returns_isolated`, from `isolated`'s definition on the monad's
  representation). Hence `printPart` returns `print`, each gatherer returns
  the model's parts, and `mathViewWith`, `proseView` and `rulesView`
  return the layouts of the model's parts printed by the model's notation;
  `math_adequate`, `prose_adequate` and `rules_adequate` conclude that
  when the extractor's view answers `t`, `(ofEnv E R width).render
  (ofRules R V) v c = some [.gen t]`. 107 theorems on the standard axioms
  (`lint/axioms` runs on `model/` too). The hypotheses name what the model
  does not yet cover: a `math` view with `names=full` (a second notation),
  a `prose` view with `items=list` or `unfold` (the model's prose has no
  options), a `rules` figure naming a non-constructor, groups and displays
  (the model's statements are declarations), and the context: the extractor
  builds one per view (`ctx.view`, the variant, the grammar when
  validating), where the model has one record. Still to do in this step:
  `problems v S = #[] → AcceptsAll S` (the validator as `ofRules`'s `V`),
  and the top-level statement over the export's dispatch (`renderView`).
- **The verdict (step 4, fourth part).** `Render.validate` is three
  functions: `readFormula` reads a formula back as data (`Read`: the text,
  its atoms, the grammar and sort it was read in, the readings and flags
  the shared parser returned, each reading judged, well typed or not, with
  its gaps, whether its text leaves holes open and whether its denotation
  agrees with the formula, and whether two free variables print alike),
  `decide` is a pure function of it (the verdict, the problem if any, the
  agreement for the record), and `report` says the problem and does the
  rest as before (the log, the record, the categories). The retry over the
  levels of explicitness is `checked`, a function of a renderer at a
  level; `renderTop` returns the text with what was read, and `printRead`
  a part's. Goldens and the replay unchanged. In `model/`,
  `Validator.ofRecord R` is the splicer's validator read off the record:
  Lean's sorts, and of each part the grammar, the sort and the judgements
  of its final reading; the splicer's `Validator` reads a part's formula
  in a grammar of the part (`grammar : Part → Grammar`, the notation's
  productions and the part's atoms) where it had one grammar, since the
  atoms are the formula's. `decide_accepts` is the decision's soundness:
  no problem and `done`, with no two variables printing alike, means
  exactly one reading judged well typed, no flag, and that reading judged
  to agree. `ReadInv` is what `Read` records of its run (the text is the
  document's, the readings and flags the parser's on the text's tokens in
  the grammar at the sort), carried from `readFormula` through
  `validate`, `checked`, `renderTop`, `withPart` and `isolated` by
  `Satisfies`, the counterpart of `Returns` for a property of the answer.
  `accepts_of_decide` concludes: a part printed under validation whose
  decision finds no problem is accepted by `Validator.ofRecord R` as its
  text. 139 theorems on the standard axioms. What this does not yet say:
  that a view with an empty verdict had such a decision for each part
  (`report` pushes the problem `decide` names; the step from "nothing
  pushed" to "no problem decided" is about `report`, and excludes an empty
  text, which is read as nothing), and so `AcceptsAll`; and the pruning
  lemma, that the formula's grammar reads the same as the notation's.
- **What keeps the problems (step 4, fifth part).** From "the view reports
  nothing" to "the decision found no problem" one needs that nothing but
  the decision's push changes the problems logged. `Model.Frame`: `Keeps x`
  says `x`, however it ends, from any state, leaves the problems logged
  before as a prefix of those after; it is closed under the monad's
  operations, `try … catch`, `for`, `mapM`, the host's local opening and
  isolation, and holds of every operation of the pure host, the questions
  asked of the record included (`ask`, the decoders by induction on their
  fuel). For the interning of a question's terms, which is the record
  module's generic code, the pure host runs it on the world alone
  (`WorldM`, `onWorld`), so that it keeps the logs by definition. `Grows
  x` says an answer logs one more problem; `report` is four functions (the
  debug output, the push of the decision's problem, the rest, with the
  log's event `logFormula`), and `report_grows` says that for a text with
  tokens, when `decide` names a problem, the report grows the problems. The
  proofs are by two tactics, `keeps` and `grows`, over laws that bring a
  renderer computation to the host's level (`simp_run`), and run in a few
  minutes.
- **A view with no problem is accepted (step 4, sixth part).** The host
  gains `framed`: in Lean the computation itself; in the pure host, the
  computation with the problems after it taken as those before, then what
  it added, which is what it leaves when it only adds problems, as the
  renderer does (one place, `delabF`, pushes). `checked` runs the rendering
  of a formula framed (`atLevel`: a fresh cell for the atoms, the rendering
  at an explicitness level, the atoms read; `checked` and `levels` carry the
  atoms as data), and `validate` runs `readFormula` framed, so both keep
  the problems by definition: this is the one step about the renderer's
  core the model takes without proof, and the replay exercises it (the
  frame is the identity on every example). `Model.Clean`: `Marks x` says
  `x` leaves a problem logged whenever it answers; `Passes x P` says that
  when `x` ends with no problem logged, none was logged before and `P`
  holds of its answer; what keeps passes with nothing said, what marks with
  anything, a bind with what its second part says given its first.
  `passes_report`: for a text with tokens, the report clean means `decide`
  found no problem and the verdict is the decision's; `decide_not_done`
  and `decide_done_of_not_retry` for the retry's verdicts; then
  `validate`, `levels`, `checked`, `renderTop`, `withPart`, `isolated`
  (`passes_printRead`: the context's problems cell the host's, no atoms
  yet), and `decided_of_clean`, `accepts_of_clean`: a part printed with no
  problem, for a text with tokens and no two variables printing alike, the
  record's validator accepts. `Model.Accepted`: `Checked R q` (the part's
  printing succeeds with a read and logs none, both functions of the
  record), `Passes` through the layouts' monadic maps, and `math_accepts`,
  `prose_accepts`, `rules_accepts`: the view run over the pure host from
  any state, answering with no problem logged, has every part the
  development says it shows accepted as the notation's text, and the
  sentence or rules plain (the views push a problem for one that is not).
  These are `AcceptsAll`'s three clauses for the view run; `AcceptsAll`
  itself quantifies over every `math` view `v`, including ones the
  document never runs and `names=full`, whose print is another notation's,
  so the statement for the document (step 5) should take the views run,
  not all. Two side conditions came out of the proof: an empty text is
  read as nothing and answered `done` with no problem, where the model's
  validator has no reading of it; and a formula with two free variables
  printing alike is skipped, not validated (`decide` answers `done` with no
  problem; the report names the pair unless both print as `\_`, which it
  does not report at all), so such a formula passes the extractor with
  nothing said. Both are hypotheses of the theorems (`Readable`); the
  second is a gap to close in the extractor. 332 theorems on the standard
  axioms.
- **The formula's grammar reads as the notation's (step 4, seventh part).**
  The validator reads a formula in a grammar of its own
  (`Validate.formulaGrammar`, #178): the notation's productions whose tokens
  all occur in the formula, then its atoms, compiled afresh, which
  renumbers the productions and lists the reading relation names by index
  (the production an operand of a chain may not be made by, the list a tail
  continues). `SpliceModel.GrammarPruning` shows nothing is lost, in three
  parts. Compiling a production's symbols onto a grammar is the compilation
  onto the empty grammar, relocated (`compileSyms_reloc`; its tails point
  into the lists it made, `compileSyms_tailsIn`; its tokens are all in its
  body, so a production whose body was read is present,
  `present_of_compile`). Two grammars related by a renumbering of kept
  productions and lists (`Prunes`: a production present in the formula is
  kept, as is a coercion; variables' names read the same; the chain rule is
  the same) read alike (`Reads.prune`, by induction on the reading
  relation, for a question naming kept indices only, `LiveQ`; a body read
  has its tokens in the text, `tokens_read`). And the notation's grammar
  with the atoms, `Grammar.of (ps ++ atoms)`, and the formula's are so
  related (`prunes_formulaGrammar`), by induction on the productions
  compiled, with an invariant (`BuildInv`) that each body's and list's
  indices are the grammar's; it asks of the notation's productions that
  none names a variable (the atoms do) and that a coercion is present. Hence
  `Validator.accepts_readsPart_unpruned`: a formula the validator accepts,
  reading in the formula's grammar, reads back as its part in the
  notation's grammar extended with the atoms (`of_append`,
  `of_prods_fst`). In `model/`, `ReadInv` records the formula's grammar too
  (the context's notation productions, `baseProds`, pruned to the text's
  tokens, with the atoms), and `withPart` keeps those productions;
  `Validator.unpruned R` is the record's validator reading in
  `unprunedGrammar R q`, and `readsPart_unpruned`: a part the record's
  validator accepts as its text reads back as the part in the unpruned
  grammar, for a notation whose productions are `Prunable` (none a
  variable's name, a coercion one hole). `Validate.ofRule` now builds its
  production through `ruleProd`, so that `ofRule_prunable` is a line, the
  built-in forms are checked one by one (`builtins_prunable`), and
  `prunable_notationGrammar` discharges the hypothesis for the notation
  grammar of any rules; `readsPart_unpruned_of_ctx` takes a context that
  validates in that grammar, as `ReplayRun.runView` builds it. 345 theorems
  on the standard axioms in `model/`, 48 more in the splicer's model.
- **A rendering reads back in its view (step 5, first part).** `World.Reads`
  takes the view (`Reads : View → τ → Stmt → Prop`), so an image is
  faithful view by view (`Image.Of.faithful`, `Bundle.True.view`,
  `Piece.True`), as the extractor validates: before, the model's `problems
  v S` ignored `v` and reported every view of a statement when any failed,
  so the model's bundle could not be the extractor's. The development's
  world reads a rendering back when the validator accepts what the notation
  prints of the statement in that view (`AcceptsView`, in place of
  `AcceptsAll`, which asked it of every view, run or not, `names=full`
  among them). The model dispatches a view as the extractor does, on its
  parsed base (`parseViewSpec`, moved to the bundle package):
  `prose|items=list` is a prose view, `rules|include=…` a rules view,
  `math|def=` a math view; `Development.gather` and `ctors` take the view,
  for its options, and a view of any other base renders as the
  development's `other` says (`grammar`, `clauses`, a custom view: the
  extractor's rendering, of which the model says nothing but that the block
  is the statement's; `ofEnv` renders none of them yet). The anatomy,
  `Anatomy.Sound`, `prose_true`, `rules_true`, `math_true`,
  `document_pollack*`, `ReadsAs` and `Pollack` follow the base. In
  `model/`, `ofEnv` reads `items=list` and `unfold` off a prose view
  (`proseOf`) and selects a rules view's constructors as
  `ReplayRun.renderView` does (`rulesCtors`: an inductive's, or a
  constructor's own, under `include` and `exclude`); `prose_adequate`,
  `rules_adequate`, `prose_accepts` and `rules_accepts` hold for every
  prose and rules view, where they excluded `items=list`, `unfold` and the
  selection. Nothing rendered or reported changes.
- **The notation is the view's (step 5, second part).** A view names a
  variant of the rules, and `names=full` prints with no namespace stripped,
  so the notation a block is printed and read in is the view's: the
  development's world takes `N : View → Notation` and prints and validates
  a view with `N v`; the anatomy is a family too (`Development.anatomy N
  v`, `Anatomy.Sound (A : View → Anatomy W)`), and `document_pollack*`,
  `ReadsAs` and `Pollack` read a block in the anatomy at its view. In
  `model/`, the record holds the base context, and `Record.view R v` is the
  record in the view's context as `ReplayRun.runView` builds it (`viewCtx`:
  the variant and view, the problems cell, no atoms, the notation grammar
  at the variant, the variant's synonyms as the record answers and their
  templates, and nothing stripped for `names=full`); `Notation.ofRules R V
  v` prints in `R.view v`, `Validator.ofRules R v` is the record's validator
  there, and `ofEnv` gathers each view in its context. The adequacy and
  acceptance theorems are stated at the view's context, so `names=full` is
  no longer apart: the math view's change of context for it is the identity
  on the view's (`viewCtx_full`, by `Ctx.strip_eta`), and the hypotheses
  that the context has the problems cell and no atoms are discharged by
  definition. 354 theorems on the standard axioms in `model/`.
- **Groups and displays are statements (step 5, third part).** A key may
  name a title rather than a declaration: a `latex_group` of rules, or a
  `latex_display` of declarations (`Kind.group`; `Entry.groupEntry`), and
  the paper's "what a block shows" would be false of such a block if a
  statement were a constant. The model's statements are now a sum
  (`Model.Stmt`: `decl c`, `group g`, `display ds`); `rulesCtors` selects a
  group's constructors as the extractor does, so `rules_adequate` and
  `rules_accepts` hold of a group's rules view as of an inductive's; the
  prose and math views say nothing of a title, and a display has only the
  views outside the anatomy. The splicer's model is untouched: its `Stmt`
  was abstract.
- **The two gaps are closed in the extractor (step 5, fourth part).** The
  conjecture promises every formula of a clean paper a reading, and the
  extractor passed two kinds with none: an empty text, which `report`
  answered `done` without deciding, and a formula with two free variables
  printing alike, which `decide` answered `done` with no problem (a pair
  printing as `\_` not even noted). Weakening the conjecture with a side
  condition a reader cannot see was ruled out, so the extractor changed:
  `decide` names a problem for each (`Problem.empty`, `Problem.alike`;
  `pushDecision` says "not validated, as it prints as nothing", and names
  the first pair printing alike as `reportRest` did), `report` decides every
  text, and variables printing as `\_` are not alike (nothing uses them).
  The model's `Readable` hypothesis is gone from `accepts_of_clean`,
  `accepts_of_checked` and the views' theorems, and `Clear` and `Answered`
  no longer assume tokens; a decision is unfolded by `rw [Render.decide]`
  and the emptiness test split by `by_cases`, since `split` tries to
  evaluate the tokenizer on a variable text. Goldens and the replay are
  unchanged: no example had either case. 364 theorems on the standard
  axioms in `model/`.
- **The document-level statement (step 5, fifth part).**
  `model/Model/Document.lean` states what `imprimatur replay` checks of a
  bundle, for the model's record (`Entry.Replays`, `Bundle.Replays`): each
  entry's kind, hashes and verdict are what the record says of its key, and
  each of its views, run again over the pure host in the view's context
  from some state, answers the bundle's text and logs no problem where the
  bundle records none; the views are the ones the model covers (`viewRun`:
  `math` and `prose` of a declaration, `rules` of the constructors the view
  selects), and a rules view's names are all constructors (the model's
  figure has rules only). Then each entry is true of the world the record
  presents (`Model.world`, `entry_true`): its views are the world's
  renderings by the adequacy theorems (a `math` or `prose` view that
  answers has parts, `math_some_of_ok`, `prose_some_of_ok`, since the
  gatherers run isolated and the record's answer is the same from any
  state), and a view recorded clean reads back by the acceptance theorems.
  So the bundle is true (`bundle_true`), and by the splicer's
  `check_sound`, **a paper that checks clean against a bundle the record
  replays is true of the record's world, and each formula of each of its
  blocks in a math, prose or rules view reads, in the notation's grammar at
  the view, only as the part it was printed from**
  (`paper_true_of_replays`). 376 theorems on the standard axioms in
  `model/`. What this leaves to trust is what the plan foresaw: Lean's
  judgements as the record has them (audited, replayed), the splicer's
  parsing of the paper, and the shared modules' totality; and what it
  leaves to do: a rules view with a name that is no constructor is
  outside, the hypothesis that a bundle replays is checked by the tool and
  not yet proved of `imprimatur-export`'s own run, a golden for the empty
  case, and the paper's conjectures regenerated from the Lean (phase G).
- **Every view of a real bundle (step 5, sixth part).** The statement
  above applied only to bundles whose views are all math, prose or rules,
  which no example's is (the replay's "not covered" counts). Now the
  `clauses` and `grammar` views are computed over the record too: the
  extractor's views run isolated (`Host.isolated`, the identity in Lean's
  host, so nothing emitted changes; in the pure host their answer is a
  function of the record), and `Development.ofEnv` renders them by
  `otherRun` as `ReplayRun.renderView` and `Entry.groupEntry` dispatch (a
  declaration's clauses or grammar, a display's, `grammar|display`), with
  nothing claimed of their reading back (`AcceptsView` is `True` off the
  anatomy). The views the model does not compute (`lean`, the index views,
  a notation module's custom views) are carried as the exporter wrote them
  (`Meta.others`), and a bundle replays (`ViewReplays`) when each view
  either replays over the record or is one of those: the theorem then
  applies to every bundle the exporter writes, and claims of such a view
  only that the block is the exporter's rendering, which is decision 4
  extended. `block_shows` unfolds the statement for one block, as the
  paper's second conjecture does: the key names a trusted statement, the
  body is its rendering with the authors' text in the slots, the rendering
  reads back, and the block reads only as the statement. 388 theorems on
  the standard axioms in `model/`.
- **The paper quotes the theorem (phase G, first part).** The about paper's
  Lean project requires imprimatur's `model/` package besides `splice/`,
  so that the extractor, as a library, is compiled into the paper's build
  and the two conjecture blocks are generated from `paper_true_of_replays`
  and `block_shows` (`latex_entry` titles in the paper's notation module;
  categories `E`, `R`, `S`, `N` for `Meta`, `Record`, `Model.Stmt` and
  `Notations`). The check asks that a quoted theorem's dependency cone hold
  no `partial` or `unsafe` constant, and six remained in the model's: the
  derived `BEq` and `Repr` of `Pat` and the derived `Repr` of `Reading`
  (nested inductives, which `deriving` compiles as `partial`), `Pat.shape`,
  `TeX.markdown` and `Record.term`. All are total now: the printers are
  written out in the derived format to the character, since the record
  keys its judgements by that text (checked against the derived instances
  on samples, and by the goldens and the replay); `shape` and `markdown`
  take fuel; `term` interns a term by its structure with gas for the types
  of its holes, instantiating metavariables once at the top. The paper's
  pin can move only when this branch is on GitHub; until then the paper's
  Lean points at the local checkout by path.
- **What the replay shows, and does not.** That the bundle's covered
  views are a function of the development's constants, the rules and the
  recorded judgements, by running the same generic code at a host that
  knows nothing else. It does not show that the judgements are right
  (the audit does, for the final ones), nor anything of the views it does
  not cover.

## Where things stand

From an inventory of `extract/Imprimatur/` (10,409 lines, 2026-12-09),
the calls into Lean's elaborator (`isDefEq`, `inferType`, `whnf`,
`synthInstance`, `instantiateMVars`, `elabTerm`, fresh metavariables,
`ppExpr`) are concentrated:

| File | Calls | What for |
|---|---|---|
| Denote.lean | 92 | denotation: terms with metavariables, `fit` and coercions, `wellTyped`, `agrees`, skeletons |
| Notation.lean | 47 | elaborating rule patterns; matching a term against a pattern |
| Render.lean | 34 | sort keys of subterms (`inferType`), projections' types, homogeneity of a chain (`isDefEq` of operand types), `isProp` of binders, `whnfR` of a type |
| Commands.lean | 15 | the `latex_*` commands' elaboration (notation-definition time, not extraction) |
| Entry.lean | 12 | gathering a statement: binders, `isProp`, constructors |
| Views/Index.lean, Quote.lean, Views/Math.lean, Views/Grammar.lean, Trust.lean, Views/Rules.lean, Views/Lean.lean, Views/Display.lean | 1–7 each | index types, quoting, the `lean` view's pretty-printing, a few `isProp`s |

What is already pure and proved: the layouts and the emitter
(`bundle/ImprimaturBundle/Layout.lean`, docs/verified-extractor.md), the parser and the
grammar's construction from rules (`bundle/ImprimaturBundle/ReadBack.lean`,
docs/verified-validator.md; `formulaGrammar` since #178), the splicer
(docs/verified-splicer.md). The model's `Validator` already takes `typed`
and `denotes` as parameters (`splice/SpliceModel/Validator.lean`), and
`Development.sound` has no hypothesis: the model is shaped for this plan.

What is not: `Development` and `Notation` are abstract structures, not
functions of an environment and rules; the extractor's bundle is tied to
`Development.extract` by nothing; `Denote` and `Render` are `MetaM`
through and through; skeletons are `partial`.

## The pieces

### Casts shown (phase A)

- `Render.Ctx` gains `showCoercions : Array Expr`, the subterms whose
  coercion is to be printed. A coercion rule prints as its hidden template
  unless the term is in the set, when it prints as its visible form.
- A coercion rule's visible form: `↑#x` by default, which `latex_notation`
  may override (`latex_notation Nat.cast x => "#x" | "(#x : \mathbb{R})"`,
  the second alternative the visible form). Numerals: `(#n : τ)` with
  `τ` rendered by the rules.
- `Render.validate` becomes a loop of at most two rounds per formula:
  render hidden, validate; on a `differ` verdict with one well-typed
  reading, compute the coercion subterms of the part, render shown,
  validate; the second round's verdict is final.
- `showCoercions` is computed from the part and the rules before the
  second rendering, not from the failed text, so `render` stays a function
  of `(R, v, S)` with the set as a derived argument.
- `Denote.agrees` loses `sameSkeleton`; `Skel`, `skeleton`,
  `chainOperands` and `coerced` go, and `partial` with them.
- `check` reports nothing new: a formula that fails both rounds is a
  misread, as now. `IMPRIMATUR_VALIDATE_DEBUG=1` names the formulas that
  needed the second round, for the gate's measurement.

### The bundle records Lean's verdicts; the audit (phase B)

- Per formula, the bundle's `validation` records the one accepted reading,
  its denotation as a serialised `Expr` (the existing `Trust.stmtText`
  serialisation, extended to terms with metavariables as named holes), the
  part as a serialised `Expr`, and the two verdicts.
- Per entry, the statement as a serialised `Expr`, beside its hash.
- `imprimatur audit`, a Lean program of a few hundred lines in the
  extractor's toolchain cache (it needs the environment): loads the
  development, and for each entry checks `(E.find? k).type == stmt` by
  `DecidableEq Expr`, and for each formula reruns `wellTyped` and
  `withReducible isDefEq` on the recorded denotation and part. It prints
  what disagrees. CI runs it on the examples and the paper.
- This phase makes the residue of the final theorem inspectable before any
  of the proofs: a reader who trusts Lean and reads the audit has what the
  theorem will give, minus the adequacy proof.

### Gathering, pure (phase C)

- `Imprimatur.Gather`, in the shared module: from a `ConstantInfo` and a
  pure view of the environment (a `Name → Option ConstantInfo`, taken once
  from `env.constants` in IO; the theorem is over this map, which closes
  the `Environment` API's movement across the toolchain matrix), the
  statement's binders, hypotheses and conclusion as `Expr`s; an inductive
  type's constructors and their telescopes; a structure's fields.
- A binder is a hypothesis when its type is a proposition. Decided
  syntactically: the type's telescope ends in an application whose head
  constant's type ends in `Sort 0`, or in a bound variable whose binder
  type is `Sort 0`, or in `Eq`, `Not`, `And`, … by the same rule. Where
  the rule cannot decide (a universe-polymorphic `Sort u` at the end,
  a type-level computation) the extractor reports the key as not rendered
  in the prose view, as plainness is reported, so the theorem needs no
  hypothesis about it. The gate measures how often that is.
- Differential test: the pure gatherer agrees with `Entry.lean`'s on every
  fixture, example and the two motivating projects, before `Entry.lean`'s
  is removed.

### Rendering, pure (phase D)

- Pattern matching (`Notation.lean`'s 47 calls): a rule's pattern is
  elaborated once, at `latex_notation` time, to an `Expr` with pattern
  variables; matching a term is syntactic, by head constant, arity and
  the explicit arguments, with the pattern's implicit positions wildcards.
  Today's matching by `isDefEq` with metavariables is replaced; where a
  rule relied on unfolding to match (a `synonym` whose head is a
  definition), the gate's differential test shows it and the rule is
  rewritten or declared.
- Sort keys (`Render.sortKey` via `inferType`): the sort of a subterm, for
  the grammar's holes and `leanSorts`, computed by a pure typing of the
  explicit structure: a constant's declared type instantiated at its
  arguments' positions, a bound variable's binder type, a `Sort`. This is
  not type inference; it is reading the types the term carries, which is
  what `STerm` keeps of them. Where it cannot be read (a metavariable
  head, a projection of an unknown structure) the hole's sort is `*`, as
  the current fallback `pure "*"` already does.
- Homogeneity of a chain, projections' types, `whnfR` of a type: the same
  pure reading, with reducible delta-unfolding by the environment map, with
  fuel. Chains that are not decidably homogeneous are not flattened, which
  prints more brackets and is still faithful.
- `Expr → Doc` then lives in the shared module beside `Doc`'s emitter, and
  `render R v S` is one pure function. Differential test as for gathering.

### Denotation, pure up to the two judgements (phase E)

- `Denote.run` builds the term of a reading: a rule's pattern at its
  children's denotations, with a hole (`Expr.mvar` with a fresh, pure
  index) at every position the text does not write; built-in forms as the
  binders and applications they are; atoms as what they name. This is a
  pure function once holes are data.
- What stays Lean's: `fit`, which inserts coercions where types require
  and resolves postponed fits; `wellTyped`; `isDefEq`. With casts shown
  (phase A) the notation's own coercions are read from the text, and
  `fit` is reduced to Lean's `coerce?` on the remaining type mismatches
  of numerals and literals. The two judgements of the theorem,
  `E ⊢ e : τ` and `E ⊢ e ≡ e'`, are what `wellTyped` and `agrees` compute,
  with `fit` inside the first: the oracle is "there is an assignment of
  the holes, with Lean's coercions at mismatches, under which the term
  has the type", and "under that assignment, the term is definitionally
  equal to the part". Both are recorded by phase B.
- `Render.normalise` (lets, instance binders, λ over a proof, synonym
  equations): already structural on `Expr`; it moves to the shared module
  and is total.

### The model, and adequacy (phase F)

- `Development.ofEnv (consts : Name → Option ConstantInfo) : Development`
  and `Notation.ofRules (R : Array NotationRule) (typed defeq) :
  Notation (ofEnv consts).Part`, in `SpliceModel/Validator.lean`, with
  `Part := Expr` and `sort`, `typed`, `denotes` as the pure functions of
  phases C–E and the two judgements.
- `extract E R rs`, the extractor's bundle as a pure function of the
  environment map, the rules, the requests and the recorded judgements:
  the composition of gathering, rendering, validation and the bundle's
  construction, which `imprimatur-export` calls after loading the
  environment.
- **Adequacy:** `extract E R rs = Development.extract (ofEnv E) (ofRules R)
  rs`, by unfolding; it is the statement that the extractor is the model's
  function. Then the two conjectures are theorems: `clean_paper_true_of_lean`
  from `Theorem1.checkDoc_sound` and `extract_true`, and `block_shows` from
  `document_pollack_formula` with conjuncts 1–4 read off `ofEnv` and
  `ofRules`.
- `lint/axioms` on the new theorems; the proofs over `Expr` use structural
  recursion through the computed `data` field, which Lean's `Expr`
  supports with `Expr.rec` but not with `match`-generated equations in
  every case; the plan budgets time for this.

### Paper and docs (phase G)

- The conjectures become `leantheorem` blocks with keys, their text
  generated; the hand-written blocks go.
- Section "The bundle" says where a cast is shown; the related-work
  sentence on Wiedijk's fail-safe syntax says imprimatur does it per
  coercion; the faithfulness definition in the appendix loses "or the
  same skeleton"; the trusted base loses "The hypothesis" and gains the
  audit and the two judgements.
- DESIGN §18.4–18.5, docs/notation.md (the visible form of a coercion),
  docs/trust.md, this note's status, the changelog.

## Migration plan

Each phase keeps the golden bundles, the end-to-end suite and the paper
byte-identical unless it says otherwise, and ends with the extractor's
tests, `scripts/test-all.sh --only splice`, `lint`, and `check` clean on
the paper. One PR per phase; none stacked on an unmerged one.

| Phase | Work | Exit |
|---|---|---|
| 0 | **Gate.** `IMPRIMATUR_VALIDATE_DEBUG=1` on the paper, LLMbda, every example, and the formal-conjectures sweep: count the formulas accepted by skeleton alone and the binders `isProp` decides that the syntactic rule would not; record the counts here. Fixtures for each: a hidden cast, a numeral at ℝ, a chain through a coercion, a `Sort u` binder. | **Done for the sweep's sample, 2026-12-09** (imprimatur-paper `sweep/results/2026-12-09-skeleton.md`, by `sweep/skeleton.py`): 100 statements, 515 formulas, 476 validated, 37 misread, 2 ambiguous; **52 accepted by skeleton alone** (10 %), in 27 statements: 26 casts placed elsewhere (about 22 of them a different proposition, ℕ-division for real division the commonest), 13 variables read as numerals (`OfNat.ofNat N` for `↑N`), 12 open metavariables from a cast's fit put off, 1 `∃` over instance binders. Showing the casts repairs 51 by construction; the one left is a normalisation case for phase A. The about paper has 1 of about 1,077; LLMbda 6 of 345. The `isProp` count and the fixtures are still to do. |
| A | **Casts shown.** `showCoercions`, the visible forms, the two-round `validate`, `agrees` by `isDefEq` alone; `Skel` removed. | **Built, 2026-12-10**, PR #180 (`casts-shown`); "Phase A, as built" above records what differs from this row. Goldens change on the formulas the gate counted and on binder types the text left open; the examples' misreads are unchanged; the paper's one formula is confirmed when the paper repins; the sample's counts with this extractor are in the paper repo's `sweep/results/2026-12-10-casts-shown.md`: 495 of 515 validated, against 476 before. |
| B | **The bundle records, the audit checks.** Serialised statements and denotations; `imprimatur audit`; CI runs it. | **Built, 2026-12-10** (branch `audit`); "Phase B, as built" below records what differs from this row. The audit is clean on the Notation fixture and on every example, and the end-to-end tests run it; the schema gains fields rather than a version; the golden bundles grow by their tables of terms. |
| C | **Gathering, pure.** `Imprimatur.Gather`; the syntactic `isProp`; differential test; `Entry.lean` calls it. | **Built, 2026-12-10** (branch `gather`); "Phase C, as built" below. Goldens byte-identical, the examples' papers too; on the fixtures 775 binders decided from the syntax, the examples 206, the sample 343: 0 left to Lean, 0 against Lean. |
| D | **Rendering, pure.** Syntactic matching, pure sort keys and chains, `Expr → Doc` in the shared module; `Render.lean` and `Notation.lean` free of `MetaM` at extraction time. | **Built, 2026-12-10** (branches `pure-render`, `pure-scope`, `pure-ctx`, `generic-render`): the readings (`Imprimatur.Typing`), the renderer's scope, the context's fields, then the matcher and the renderer over a host (`MatchHost`, `Render.Host`, `RenderIn m`); "Phase D, as built" below; goldens and the examples' papers byte-identical throughout. `Render.lean`, `Notation.lean` and the views mention `MetaM` only in Lean's instances of the hosts and the `lean` view. |
| E | **Denotation, pure up to the judgements.** Holes as data; `fit` reduced to `coerce?`; `normalise` total and shared. | **Built, 2026-12-10** in two parts (branches `pure-denote`, `pure-normalise`): the skeleton and the refinement, then `normalise` over the term's bound variables with the synonym equations as data and the audit normalising every part again; "Phase E, as built" below. Goldens gain the skeleton; nothing rendered changes. |
| F | **The model and adequacy.** `ofEnv`, `ofRules`, `extract`; `extract_eq`; `clean_paper_true_of_lean`, `block_shows`. | Proved; `lint/axioms` finds the standard axioms only. |
| G | **Paper and docs.** As above. | `check` clean; the conjectures are generated theorems. |
| H | **The run is the replay's.** The views' computations as syntax over the host (`Prog`); the recording done by a pure interpreter; `Bundle.Replays` proved of the bundle `imprimatur-export` writes. | Begun 2026-12-14: `Prog` and its interpreter; the raw record; the oracle; the driver and its certificate (`Runs`, sound and stable); the export runs the covered views by the driver, every example unchanged; the model restated over programs (`model/Model`); each view of the export's run proved to replay (`Model.viewReplays_of_export`). The earlier model retired. Left: the paper, and `--timing` on it. "Phase H" below. Exit: Theorem 13 with no replay hypothesis; the paper's figure "What is proved, of what" shows the extractor's views green. |

Sizes, from the three earlier proposals as the yardstick (the validator's
proofs were about 2,500 lines over six weeks): 0 a few days; A one to two
weeks, the sweep's count deciding how many rules need a visible form; B
one week; C one; D three to four, the uncertain one, since matching by
`isDefEq` is what makes some rules apply today; E two; F three, most of it
the `Expr` recursion and the unfolding of a long composition; G one week.
About four months; A and B alone give the audit, which is the residue made
concrete, and are worth doing first whatever follows.

## Risks

- **Casts on Mathlib papers.** The paper has one formula; the conjectures
  corpus is where casts live, and docs/fc-sweep's notes record "universal
  casts" as a trap already. If the gate counts hundreds, the visible form
  must be good (`(n : ℝ)` reads better than `↑n`), and a notation may
  declare a coercion *always* visible to keep a paper uniform. The answer
  is still yes: a cast the reader cannot see is a difference the text
  does not state.
- **Rules that match by unfolding.** A `synonym` or a rule whose head is a
  definition that `isDefEq` unfolds to match. The differential test of
  phase D finds each; the remedy is a rule on the constant the term
  actually has, or a declared equation.
- **`isProp` by syntax.** Universe-polymorphic conclusions
  (`Sort u`) and type-level computations are the cases; the gate counts
  them. Reporting them is safe; rendering them wrongly is not, so the rule
  errs on reporting.
- **`Expr`'s computed fields and the `Environment` API.** Proofs are over
  a `Name → Option ConstantInfo` map taken in IO, not over `Environment`;
  `Expr` proofs use `Expr.rec` where `match` equations fail. Both are
  known costs, not unknowns.
- **Performance.** The second rendering runs only on formulas the first
  round refuses; the pure sort keys replace `inferType` calls, which the
  timing (`--timing`, docs/timing.md) will show as faster or not. The
  audit runs once per CI job, on the examples.
- **The `lean` view.** Outside the theorem by decision 4; a reader who
  wants Lean's text has Lean's pretty-printer, trusted as Lean is.

## What stays trusted afterwards

- Lean's kernel, which accepted the proofs, and its elaborator's two
  judgements, typing with instances found and definitional equality at
  reducible transparency, as the audit recomputes them.
- That the environment the extractor loaded is the development: the
  `.olean` files Lake built from the sources the paper cites.
- The notation's meaning, Wiedijk's weak failures: a rule that writes `+`
  as `−` is faithful. Its visible and hidden forms of each coercion are
  now part of that meaning, and the paper prints the rules.
- The sort algebra, as the grammar's typing, printed with the grammar.
- TeX: category codes, and glyphs that print alike (#43). No theorem
  reaches the PDF.
- The splicer's shell and the scanner's reading of TeX, as
  docs/verified-splicer.md says.

## Decisions needed

1. **Adaptive or authored casts** (phase A): the renderer shows a cast
   where hiding fails (recommended; keeps clean papers clean and keeps
   `render` a function of the term), or `check` reports the formula and
   the author makes the cast visible in the rule or the statement.
2. **The visible form's default**: `↑x`, Lean's own, or `(x : τ)` with
   the target printed. Recommended: `(x : τ)` where `τ` has a rule, `↑x`
   otherwise.
3. **Where the audit lives**: in the extractor's cache beside
   `imprimatur-export` (it needs the toolchain), run by `imprimatur audit`
   through the same wrapper. Recommended. *Taken, phase B: a mode of
   `imprimatur-export` itself, so one binary serves both.*
4. **Order**: 0, A, B first, as the plan says, then C–E in order, F, G.
   A and B are useful on their own and are the measure of the rest.
5. **Where the model over `Expr` lives** (phase F): the splicer's model
   cannot import Lean's `Expr` (`lint/splice-imports`), so `ofEnv`,
   `ofRules`, `extract` and the adequacy theorem need a package that
   imports both `SpliceModel` and Lean: the extractor's test package, or a
   new `model/` package. Recommended: a new package, `model/`, built in CI
   as `SpliceModel` is, not shipped.

## Phase H: the run is the replay's

Planned 2026-12-14, from the paper's figure *What is proved, of what*
(imprimatur-paper, Section 7, after Theorem 14; `analytics/verified-diagram.py`)
and the trusted base's paragraph *The hypothesis*.

### Where things stand

Phases 0 to G are built. Of the extractor, the layouts and the parser
(`bundle/`) are theorems about the code that runs; gathering, rendering
and the views are pure code over a host since phases C to E, and
`model/` proves of them, run over the pure host from the record
(`Model.Adequacy`, `Model.Accepted`), that they print what the model's
development says and report what the validator refuses; Theorems 13
and 14 of the paper (`Model.paper_true_of_replays`, `Model.block_shows`)
follow. What is trusted of the extractor: Lean's judgements as the record
holds them (`imprimatur audit` recomputes them), the exporter's word about
the keys (`Meta`: which constant a key names, the hashes, the verdict),
and the hypothesis of this phase.

### The gap

Theorems 13 and 14 assume `Bundle.Replays E R width b`
(`model/Model/Document.lean`): each view of each entry, rendered again over
the pure host `ReplayM` from the record `R`, answers the bundle's text and
logs no problem where the bundle records none. `imprimatur-export --replay`
checks it on every run, and CI runs it. It is not a theorem that the bundle
`imprimatur-export` writes is one that replays: that Lean's host
(`instHostMetaM`, `extract/Imprimatur/Render.lean`) returned, during the
export, the answers it recorded in `R`, and that the generic code's answer
depends on the host through those answers alone. The paper says so:
"that the exporter's own run, inside Lean's metaprogramming, is the
replay's, the replay checks and nothing proves."

### The theorem to reach

> **The exporter's bundle replays over its own record.** For every request
> set `rs`, if `imprimatur-export` writes the bundle `b` with the record `R`
> and the keys' data `E`, then `Bundle.Replays E R width b`.

With Theorem 13 this gives *a paper that checks clean against the bundle
the exporter wrote is true of its Lean*, with no replay hypothesis. In the
paper's figure the three orange cells of the extractor turn green, the
note under the bundle keeps `audit` and drops `replay`, and the legend's
middle colour applies to nothing. `--replay` stays as a tool, no longer the
trusted link.

### Approach: take the recording out of `MetaM`

Every judgement method of `instHostMetaM` has one shape:
`Judgements.recording name args strs (ask Lean) enc`, which asks Lean,
writes the answer into the record, and returns it. Two facts are wanted:

1. *Trace faithfulness*: the answer returned is the answer recorded.
2. *Host independence*: a view's answer is a function of the part and the
   host's answers, and of nothing else about the host.

Neither can be proved of `instHostMetaM` as written: `MetaM` is `IO`
underneath (refs, `EIO`), and has no equational theory to reason in. The
route is to make the views' computations data, so that fact 2 holds by
construction and fact 1 is a theorem about pure code:

- **`Prog`, the views' computations as syntax.** A tree with a node for
  each method of `Render.Host` and the continuation on its answer, one
  more host for the views, which are polymorphic in theirs since phase D
  and do not change. Step 1, below.
- **The pure host runs syntax.** `Prog.run` interprets a program in any
  host; in the pure host (`ReplayM`) it is a homomorphism, so a view over
  syntax run there is the view over the pure host, method by method. Step
  1, below.
- **The oracle, with a certificate.** The export runs a view's program in
  `MetaM` with a driver that asks Lean at each node and builds the record
  as it goes; the driver is generic in its monad and returns, with the
  answer and the record, a *proof* that the program run against that
  record gives that answer (`Runs p R a`, a `PSigma` whose proof is built
  node by node). Nothing is then asked of `MetaM`'s equations: the only
  `MetaM` code is the oracle, one line per operation, and the certificate
  is checked by the type checker.
- **H1, pure.** From `Runs p R a` and the record's consistency (below),
  the pure host run from the record answers `a`: by induction on the
  certificate. The scoped nodes are the work: the pure host's world must
  be Lean's, see "What the design found".
- **H2, by definition.** The export (`ReplayRun.renderView`,
  `Entry.groupEntry`, `Export`) calls the driver on the view's program,
  with nothing between the two, as docs/verified-splicer.md's standard
  asks. The theorem is then H1 per view, and `Bundle.Replays` follows for
  the bundle written.

### Step 1, as built (2026-12-14)

`model/Model/Prog.lean` and `model/Model/ProgReplay.lean`, 960 lines, in
the model package; the extractor, the goldens, the replay and the paper
untouched. `lint/axioms` finds the standard axioms only.

- **`Prog.Tree α n`, `Prog α := Tree α 0`.** A free monad with the scoped
  operations (`isolated`, `framed`, `withLocal`, `withRenamed`, `attempt`,
  `guard`) as nodes holding a sub-computation of another type would
  quantify over that type and live in `Type 1`, where `Host` cannot take
  it (its monad is `Type → Type`). Instead the tree is indexed by its depth,
  the scopes open around it: a scope's node holds its body at depth
  `n + 1`, whose leaves are `exit` nodes holding the program to continue
  with at depth `n`; a program at depth 0 ends in an answer. `Monad Prog`
  binds into the leaves and through the exits; `Host Prog` builds the
  nodes, lifting a scope's body one depth; every program it makes is well
  scoped by its type, so no scoping invariant is carried. The views
  elaborate at `Prog` with no change.
- **The questions as data** (`Prog.Op`, 51 constructors, with the answer's
  type `Op.ans`): every method of `Host` that returns data, and the cells
  by slot. A cell (`Host.atomsCell`, `Host.openedCell`, the context's
  `used` and `problems`) cannot be held by a program, since it is the
  host's own; over syntax it is a slot, and a host for syntax keeps the
  slots (`Prog.Cells`; the pure host's are its logs' slots, as `atomCell`
  keeps them). `Prog.ctxOf` is the renderer's context over syntax.
- **`Prog.run`**, in any host with cells: a question is the host's method;
  a scope's body runs under the host's scoped method, which answers the
  computation to continue with, run after. What a program at depth `n + 1`
  leaves is that computation (`Prog.Rest`), so the interpreter is
  structural.
- **The homomorphism.** For a host whose scoped operations commute with
  `map` and whose failure absorbs a continuation (`Prog.LawfulHost`, seven
  laws): `run_bind`, `run_map`, and `run_isolated`, `run_framed`,
  `run_withLocal`, `run_withRenamed`, `run_attempt`, `run_guard`, the
  cells' and the questions' lemmas, each `Host Prog`'s method run as the
  host's own (`run_lift` and `run_andThen` by induction on the tree). The
  pure host satisfies the laws (`Model.ProgReplay`): each scoped
  operation is written on the monad's representation or restores its
  state around the computation whatever the answer.
- **The debug trace is not written over syntax.** `Host.trace` takes the
  message's computation, of type `String`, which a node cannot hold; the
  syntax host's `trace` is `pure ()`. At the rewiring either the output
  under `IMPRIMATUR_DENOTE_TRACE` is given up, or the method takes the
  message's text (the one use that prints a type, `Render.lean` line
  1398, prints it first), a change to the host's class.

### What the design found

The plan said H1 was "replaying a program against its own trace gives its
result, by induction on the program, the answers as opaque data". Working
it through against the pure host as written:

- **Positional replay is near-vacuous; the keyed replay is the content.**
  A record consumed in order makes H1 immediate from the free monad. The
  pure host does not consume it so: `ask` spells the question by interning
  the arguments and the local context in its own world, looks it up by that
  key, and decodes the answer in the answer's scope (`Replay.ask`,
  `question`, `answerScope`). The theorem to prove is that this keyed run
  gives Lean's answer, which needs the pure host's world to be Lean's at
  every question.
- **Intermediate values must be literally equal.** Lean's answers mention
  the variables Lean opened (`_uniq.N`), holes it made, binder names with
  macro scopes, `mdata`; the pure host opens `pure.x.n`, decodes holes as
  `pure.n`, and the bundle's encoding erases macro scopes and `mdata`. A
  theorem up to a renaming would need every continuation invariant under
  it, which is a statement about the renderer's code, 2,500 lines that
  compare names and terms: not provable generically, and not to be proved
  case by case. So the two runs must agree on the nose:
  - *Variables*: Lean judges in the pure host's scope. As built (step 2),
    the driver keeps no local context of Lean's at all: each question is
    asked under `Oracle.withScope`, a local context built from the pure
    host's locals with their ids (`pure.x.n`), the reverse of the replay
    following Lean.
  - *Holes, binder names, `mdata`*: not recoverable from the bundle. The
    pure host answers from a *raw record*, Lean's answers as the `Expr`s
    they are, keyed by the question as `(kind, texts, args, locals)` under
    `Expr` equality, with the types of the holes each answer mentions; the
    bundle's judgements are its encoding. `Replay.Env` gains the raw table,
    `ask` consults it before the encoded one (so `Model.Frame`'s `Keeps`
    lemmas extend), and `--replay` from a bundle has it empty, which keeps
    it the check of the decoding path. The theorem is of the raw record
    the run produced: `Bundle.Replays E R width b` with `R` raw, the
    bundle `encode R`, and `imprimatur audit` checking `encode R` against
    Lean as it does now. The encoding's faithfulness becomes the
    checked link, in place of the run's.
  - *The table of terms*: the pure host's world starts from the bundle's
    whole table, Lean's grows; a node's index is stable under growth, a
    lemma about `Record.Table.add`, so the formula records agree.
- **A hypothesis: the record is consistent.** Lean may answer the same
  question differently in one run (`instantiate e` before and after an
  assignment); the record keeps the first answer (`Judgements.seenRef`).
  H1 takes the hypothesis that every answer in the record is the answer
  given, decidable and checked at export; a run that breaks it is reported.
- **The gap between `view @Prog` and `view @ReplayM`.** That
  `Prog.run (view @Prog) = view @ReplayM` is a free theorem, not a Lean
  one: the view is a polymorphic function. `Model.Adequacy` is about the
  right-hand side. Resolution: state `Bundle.Replays` and the adequacy
  theorems of `Prog.run (view @Prog)`, and re-prove `Model.Adequacy` with
  the homomorphism lemmas in its simp set; its proofs unfold the views
  already. Done at the rewiring, where `Bundle.Replays` changes anyway.

### Step 2, as built (2026-12-15)

In `extract/` (shipped code, unused by the export yet) and `model/`; the
goldens, the replay and the paper unchanged, the replay of every example
still clean. The syntax and its interpreter moved from the model to the
extractor (`Imprimatur.Prog`), since the driver runs them; the
homomorphism lemmas stay in `Model.Prog`.

- **The raw record** (`Replay.Env.raw`, `RawTable`): Lean's answers as the
  `Expr`s they are (`Replay.Answer`, which mirrors the encoding's JSON so
  that one decoder reads both), or what Lean threw, with the types of the
  holes an answer mentions, keyed by the question *literally*
  (`RawKey`: the kind, the strings, the terms and the local context under
  `Expr.equal`), in buckets by its hash. `ask` consults it before the
  encoded record and reads a raw judgement with `readRaw`; `--replay` from a
  bundle has it empty, so behaves as before. The encoded key could not
  serve: it names holes by their order in the question, so questions about
  different holes share it.
- **Out of the raw table's reach, by definition.** `readRaw` decodes under
  `Env.withoutRaw`, and the certificate runs every operation that asks
  nothing of the record there too; so what they answer is the same for
  every raw table definitionally, and the record can grow during a run
  without a frame lemma (`run_op_withoutRaw`, by cases and `rfl`).
- **The questions as data** (`Replay.Op.asked`): for each operation that is
  a question of the record, its kind, its key's parts and its decoder.
  The pure host's methods spell the same questions, and `op_run_asked`
  checks the two agree by `rfl`, so they cannot drift.
- **The oracle** (`Imprimatur.Oracle`): `ask`, Lean's judgement of each
  question, the code `instHostMetaM` runs; `raw` and `holes`, the answer as
  the raw record keeps it; `enc`, as the bundle encodes it, so the audit is
  unchanged; `judge`, under `withScope`, Lean's local context built from
  the pure host's locals, so that Lean judges in the scope the record
  spells, with a runtime exception (the budget exhausted) recorded as
  thrown with `leanGuard`'s message; `effect`, the debug output and logs
  that the pure host leaves out.
- **The certificate** (`Imprimatur.Runs`): `Runs E s p out s'`, a program's
  run over the record node by node, the pure host's semantics with a
  question answered by its raw judgement. *Soundness*, `Runs.run`: a run is
  `Replay.run E s (Prog.run p)`. *Stability*, `Runs.mono`: a run over a
  record is one over any record with more raw judgements (`RawExt`;
  `RawExt.insert`: a judgement added goes after its bucket's, so what was
  found stays found).
- **The driver** (`Imprimatur.Drive.drive`): runs a program as the pure host
  would, putting to Lean each question the raw record lacks and adding the
  judgement before the pure host reads it; returns the end, the record
  grown, and the certificate (`Drove`). It is `partial` (a scope's
  continuation is not a subterm), which costs nothing: the certificate is
  a proof term the type checker has checked of the code, and
  `Drove.replays` is the pure host's answer over the record grown.
- **`imprimatur-export --drive`** (`Imprimatur.DriveRun`) renders a bundle's
  covered views by the driver and compares text, verdicts and formula
  records with the bundle's. Every example agrees: 115 views over minimal,
  checker, external, semantics and uktax, no difference, no question
  missing. The view dispatch is shared with the replay (`viewAct`).

What the driver does differently from `instHostMetaM`, all outside what
the examples exercise:

- *The clocks*, settled 2026-12-15. The pure host's `now` answered 0, so a
  driven run's timing events read 0, and a clock is no question with a
  stable answer. Now no reading of the clock reaches the program: the
  renderer sets named marks (`Host.mark`: `render`, `rendered`, `read`,
  `parsed`) and a timing or validation-log event names the spans it wants
  between them (`Host.timing kind since spans fields`, `Host.log spans
  fields`); the host measures (`Render.leanTiming`, `leanLog`, and the
  driver's `Oracle.effect`, which share `marksRef`), the pure host does
  nothing. The `renderMs` plumbing through `validate` and
  `checked.levels` is gone; the model's proofs lost two steps each. Only
  `Host.heartbeats` still reads 0 in a drive, for the debug statistics
  under `IMPRIMATUR_VALIDATE_STATS`.
- *The debug trace* (`Host.trace`) is not written over syntax.
- *The budget.* A question that exhausts the heartbeats is recorded as
  thrown and fails in the pure host, where an enclosing `attempt` catches
  it; in Lean a runtime exception passes `try … catch` and reaches the
  formula's guard. The verdict of a formula whose budget runs out inside
  an attempt can differ.

### Steps left

1. **The rewiring.** Begun 2026-12-15, behind `IMPRIMATUR_DRIVE=1`:
   `Entry.runRendered` runs a covered view by the driver (`Driven.runView`)
   when its caller passes the view's program (`Driven.viewAct`, the one
   dispatch the export, the replay and `--drive` share), under the view's
   budget (`guarded`), with the raw record grown across the export
   (`Driven.rawRef`). The pure host logs each formula raw as well
   (`Replay.RawFormula`), and the export interns it into its own table with
   Lean's recorder, in the scope it was read in: the pure host's table is
   reset by `isolated`, so its indices are not the export's, and the
   formula records are outside the theorem, which is of texts and
   verdicts. The bundle's judgements are the encoding `Oracle.judge`
   records. With the flag on, `scripts/e2e.sh` passes on every example
   (spliced papers, `check`, the PDFs' text, audit and replay), 2026-12-15.
   The driver is the default since 2026-12-15 (`IMPRIMATUR_DRIVE=0` runs
   Lean's host, for comparison); on uktax the bundle is byte-identical and
   the export as fast (21.6 s against 21.2 s). Left: the synonyms (the replay's context takes them from the record, the
   driver's from Lean, `validatingCtx`; one source for both); the debug
   trace and the budget inside an attempt, as above. The shared dispatch fixed a defect of the replay's: it called
   the `clauses` view without its `include` and `exclude` (added by #193),
   so such a view would have replayed otherwise; the model's `otherRun`
   likewise.
2. **The model at `Prog.run`.** Built 2026-12-15, and since then the model:
   the earlier model is retired, its lemmas about the pure host kept in
   `Model.Host`, every other module restated over programs (`Record`, `Adequacy`, `Verdict`, `Frame`,
   `Clean`, `Accepted`, `Document`), ending in `Model.paper_true_of_replays`
   and `Model.block_shows` for a `Bundle.Replays` whose views are programs
   run by the interpreter in the context the export ran them in
   (`Record.ctxAt`, data, with what the proofs need of it: the syntax's
   problems cell, no atoms, the notation grammar or none). The shallow
   modules (adequacy, verdict, acceptance, the document) push the
   interpreter inward with its homomorphism laws (`Model.Prog`, and
   `LawfulMonad Prog`); the deep ones lift the predicates instead
   (`PKeeps`, `PGrows`, `PPasses`, `PMarks`), since pushing made the
   frame module's proof terms too large for the kernel (killed for memory).
   - *Every program keeps the problems* (`Model.keeps_run`, `Model.Keep`):
     by induction on the program, once, where `Model.Frame` unfolds each
     function of the renderer (three minutes of its build). It needed the
     pure host's problems cell made append-only by definition
     (`Replay.appendOnly`: an update keeps the problems before it and
     appends what it added), which changes nothing the renderer does, since
     its every update is a push. The frame module over programs builds in
     30 s, the clean one's proofs are shorter than the originals.
   - *A defect found on the way.* Four checks of the form "push unless
     already reported" (the notation's conventions in `reportRest`, Lean's
     text in `delabF`) read the problems so far, which inside an isolated
     computation are, in the pure host, its own empty logs, so the driver
     reported the semantics golden's convention twice where Lean's host
     reported it once. The replay never ran on that fixture, and the
     examples do not hit it. Fixed by pushing always and saying each such
     problem once where a view's problems are collected
     (`Render.dedupOnce`), the same list Lean's host made.
3. **The theorem, per view.** Proved 2026-12-15, `Model.Export`:
   `Model.viewReplays_of_export`. The export ran a view's computation
   (`exportAct`: `Driven.viewAct`, with the entry's options for a
   declaration and none for a group or a display) in the context it built
   for the view (`Record.ctxAt`) by the driver, against the raw record as it
   had grown it; the drive answered `t`; the record the export ends with
   holds every raw judgement the drive's did (`RawExt`, by `Drove.ext`
   along the export) and is otherwise the drive's; and the bundle records
   the view's problems as the drive logged them, each once-said problem
   once. Then the view replays (`Model.ViewReplays`) over that record, as
   the bundle has it. With `Model.bundle_true`, `paper_true_of_replays`
   and `block_shows`, Theorems 13 and 14 hold of the export's run, the
   hypotheses being these facts of the export's code. The alignments it
   needed, each now a definition shared or a lemma:
   - *The dispatch.* `exportAct_eq`: the export's computation for a view is
     the model's `viewRun` (`viewAct_decl`, `viewAct_group`,
     `viewAct_display`). The model's declarations now carry their entry's
     options (`Stmt.decl c extra`, `specOf`), which it ignored before.
   - *`names`.* An entry's options no longer set `names`, in the export
     (`Driven.viewAct`) and in the model (`specOf`, `specOf_names`): the
     context a view prints in is the view's (`viewCtx`), and per-entry
     `names` would make it the entry's. No example sets it.
   - *The context.* `viewCtx` strips nothing only for a math view with
     `names=full`, as `mathViewWith` does for its run, where it was every
     view with that option; and `viewRun_run_viewCtx`: the model's context
     and the export's run the view's program the same (`mathView_run_strip`).
   - *The problems.* `dedupOnce_eq_empty`: a view the bundle records clean
     logged no problem.

   What is still read off the code and not proved: that the export writes
   into the bundle the text and the problems of the drive
   (`Entry.runRendered`, `Driven.runView`); that a rules view names only
   constructors (`hrules`, the smaller item below); that the kinds, hashes
   and verdicts are the export's (`Meta`, as before); and the encoding of
   the raw record into the bundle's judgements, which `imprimatur audit`
   checks.
4. `--timing` on the paper, against the validation share.

### Risks

- **Cost.** A `Prog` tree per formula, allocated then folded. Measure with
  `--timing` on the paper (docs/ci-timing.md): the budget is the validation
  share, 16 s of 98 s on 2026-12-14. A Church encoding of `Prog` keeps the
  theorem and removes the tree if it costs too much.
- **The scoped operations.** `withLocalDecl` with a chosen id,
  `withLCtx`, `try … catch`, heartbeats (`leanGuard`): the oracle must do
  with them what `instHostMetaM` does today, and that it does is the
  residue, read by eye. Keep each as one line that calls the same Lean
  function.
- **The views outside the anatomy.** `lean`, the index views and custom
  views are the exporter's (decision 4) and stay so; H changes nothing of
  them.

Size, revised: steps 1 and 2 two days, as built; the rewiring one to two
weeks, the model at `Prog.run` a week, the theorem a few days, with the
goldens, the replay and the paper byte-identical throughout.

### Smaller items, still open

- A `rules` view that names what is no constructor is outside the theorem.
- Of the reading back of a `clauses` or `grammar` block nothing is claimed
  (`AcceptsView` is `True` off the anatomy); a theorem would need those
  views read back, which no phase plans.
- A golden for the empty case (phase F).
- Phase 0's count of binders the syntactic `isProp` decides, and its
  fixtures.
- The splicer's phase 8 (docs/verified-splicer.md): a JSON round trip for
  the bundle; `accept`, `strip`, `requests` and `migrate-slots` on chunks.

### Not now

Issue #98, Pollack-consistency proved of the printer once, after
Danielsson, instead of validated formula by formula: agreed 2026-12-14 not
to pursue at the moment. It runs against the paper's thesis, that the
notation is the authors' and is checked run by run, and the paper's figure
keeps validation as the mechanism.

## Phase I: a theorem of the files

Planned 2026-12-20. Theorems 13 and 14 are of a record that no file holds.
This phase restates them of the files on disk, with one hypothesis, a check
that a program decides: for any bundle file and any record file, if the
replay of the one over the other passes and `check` is clean, the paper is
true of the world the record file gives. The exporter is then not trusted
for it, as the prover is not once the kernel has checked the proof.

### Where things stand: three records

- **The raw record**, in the export's memory (`Driven.rawRef`, Lean's
  `Expr`s). `Model.viewReplays_of_export` is of this one, and it is gone
  when the export ends.
- **The judgements, encoded** (`Bundle.judgements`, with `Bundle.terms`).
  Written only under `--judgements`, so not in the `bundle.json` that
  `build` and `check` use: `imprimatur replay` exports a second time, to
  `.imprimatur/replay.json` (4.9 MB on the paper, against 1.4 MB), and
  replays that file against its own texts. Nothing compares it with
  `bundle.json`, and nothing asks Lean these judgements again.
- **The formula records** (`validation`, `formulas`), in `bundle.json`:
  per formula, its reading, denotation and verdicts. `imprimatur audit`
  asks Lean these again. It does not read `judgements`.

So the theorem's record, the record replayed and the record audited are
three, in two files, tied by the export's being the same program each
time. On the paper, 2026-12-20 at the pin `6e77f81`, `imprimatur replay`
reports `3 differ, 3 judgements missing`: three `clauses` views (*The
prose parser*, *The rules layout*, *The rules parser*) ask a `module`
judgement the encoded record lacks. `refresh.sh` runs the audit and not
the replay, so nothing said so.

### The theorem to reach

> **A bundle that replays is true of its record.** Let `b` be the bundle
> parsed from one file and `R` the record parsed from another (or the
> same), and `I` what the replay reads of the environment: the notation's
> contexts and what each key names. If `replayOk I R b = true`, then
> `Bundle.Replays (metaOf I b) (recordOf I R) I.width (model b)`.

With `paper_true_of_replays`: if moreover `SpliceModel.check (model b) d =
[]`, the paper `d` is true of `world (metaOf I b) (recordOf I R) I.width`.
The statement starts from the strings read, so the JSON's printer, the
file system and the export are outside it. `Bundle.parse` is inside it, as
it is for `check` already.

What the theorem does not say is that `R`'s judgements are Lean's. That is
the audit's part, and today's audit covers the formula records only
(decision 3 below).

### The guarantee, as the paper would state it

**The record.** To render a statement the extractor asks Lean questions:
the type of a subterm, whether two terms are definitionally equal, whether
a binder is a proposition. The rendering is a function of the statement,
the notation and the answers. The record is those questions with Lean's
answers, and the replay is the renderer run again with each answer looked
up in the record. It asks Lean nothing, so it is a pure function. The
record may be a part of the bundle's file or a file beside it (decision 1).

> **Theorem (of the files).** Let *s* and *r* be any two strings, *L* a
> Lean development with notation *N*, and *d* a paper. Suppose *s* parses
> as a bundle *b* and *r* as a record *R*, the replay of *b* over *R*
> succeeds, and `check` reports nothing of *d* against *b*. Then every
> generated block of *d* shows the rendering of the statement its key
> names in *L*, as the model of the extractor defines it when Lean's
> judgements are those *R* records; every formula *b* records as validated
> reads back as its statement; and every `\leancheck` attests a statement
> whose hash is current.
>
> The theorem assumes nothing of where *s* and *r* came from. The
> extractor that wrote them is to it what a proof search is to a proof
> checker: its output is checked, and it is not trusted. The three
> hypotheses are computations a reader can run again on the files they
> hold, by the functions the theorem is about: `Bundle.parse`, the replay
> and `check`.
>
> `imprimatur audit` puts each question of *R* to Lean again and compares
> the answers. A reader who trusts Lean's answers has the conclusion of
> *L* itself.

The last paragraph can be claimed only once the audit reads the record
(decision 3). Until then the statement is "true of the record".

Against Theorem 13 as it stands: its hypothesis, that the bundle replays
over the record, is of a value in the export's memory that no file holds,
a claim about a run that is over. Here the hypothesis is the answer of a
function applied to files, and the theorem is of that function.

What stays trusted, as the paper would list it:

- Lean: the kernel, which accepted the proofs, and the elaborator's
  answers, which the audit asks again.
- The compiler and the shells: the theorem is of the definitions of
  `Bundle.parse`, the replay and `check`; the binaries are those
  definitions compiled, in a few lines that read the files and print.
- What a key names: its kind, hashes and verdict are the bundle's, as the
  exporter wrote them; the audit compares the statement with the
  constant's type.
- The notation's meaning, and TeX, as before.

Two limits the paper should state:

- **The views covered.** The replay renders the views the model computes
  (`math`, `prose`, `rules`, `clauses`, `grammar`). On the paper,
  2026-12-20, it rendered 86 views again and left 199 (not counted by
  kind; `lean` and `meta`, which every entry has, are among them). Of a
  block in a view not covered the theorem says that it is what the bundle
  holds, and no more.
- **The record's audit**, as above.

### The verifier, and the theorem of strings alone

The theorem above takes the paper as a document already scanned, and its
hypotheses are spread over commands: `check` parses the configuration and
the bundle, loads the files and compares; `replay` parses a record and
replays it, of another export; `audit` computes none of them. One
function gathers them, of the strings a reader holds:

> `verify I c φ json = true` exactly when there are `cfg`, `doc`, `b` with
> (a) `Config.parse c = .ok cfg`;
> (b) `Doc.load cfg φ = doc`, the main file and its inputs, scanned,
>     without errors;
> (c) `Bundle.parse json = .ok b`;
> (d) `replayOk I R b = true`, for `R` the record `b` holds, its
>     judgements over its table of terms (`recordIn`);
> (e) `checkDoc doc b … = #[]`, warnings included.

Here `c` is `imprimatur.toml`'s text, `φ` the files by path, and `json` the
bundle's file, exported with its record (decision 1's first option). One
bundle is the thing a reader holds: its entries are replayed over its own
record, and checked against. The verifier first took the record's text as
a second string, which could be the same file; no use was made of another,
and the one argument is what the paper can show.

**`I` is not a string.** It is what the replay reads of the Lean
development as built, the environment the `.olean` files give: the
notation's rules and settings, from which each view's context is made
(approach 3), and what each key names, a constant, a `latex_group` or a
`latex_display`, with the entry's options (`projectEntries`,
`projectGroups`, `projectDisplays`, `env.find?`). The verifier loads it
as the export does. That it is the development the paper cites stays
trusted, as *What stays trusted afterwards* says of the environment.

> **Theorem (of strings alone).** If `verify I c φ json = true`, then
> `Claims W doc b opts` for `W` the world the record presents, with its
> renderings as TeX (`checkDoc_sound`'s conclusion,
> `splice/SpliceModel/Theorem1.lean`); and for every typeset block of
> `doc` in a math, prose or rules view, the rendering `t'` its claim
> names reads only as its key's statement
> (`Development.ReadsAs`, at `ofEnv` and `ofRules` of the record).

The paper states both as conjectures (imprimatur-paper, Section 6,
2026-12-20): the first with the document scanned, the second of strings
alone with `verify` as its one hypothesis, followed by its instance for
the paper itself. What the second needs beyond the first:

- **The record's world over TeX.** `checkDoc_sound` assumes
  `b.True W (Verdict.trusted cfg.allowedAxioms)` for a `World TeX` and the
  bundle as parsed; `Model.bundle_true` gives it of the model's bundle, of
  bodies and Booleans, in `world E R width`. Either the world over TeX is
  the model's world's image and the truth of the bundle is carried along
  `Bundle.map`, or `Anatomy` is generalised over the rendering's type.
  To be read first: how `Theorem1` and the model's world are related now.
- **Pollack-consistency, of the files** (`checkDoc_pollack`). It is proved
  of the model's document only (`prose_true`, `rules_true`, `math_true`,
  `splice/SpliceModel/Views.lean`), but those proofs take from `check`
  just two facts of a block, `W.render v S = some r` and `W.Reads v r S`,
  and `checkDoc_block` gives both of a typeset block. The rest is the
  anatomy's soundness (`proseShows`, `rulesShow`, `mathShows`), which
  holds of any world. It is claimed of the rendering: the block's text is
  the rendering in its environment up to `normalize`, since a rendering in
  those views has no slots (`proseIds` and its like).
- **Where `verify` lives.** `checkDoc` is the splicer's, which imports
  nothing of Lean's but JSON (`lint/splice-imports`); `replayOk` needs
  `Expr`. One function needs a package that imports both, as `model/`
  does. Two processes run by the wrapper would not be one function.
- **The command.** `imprimatur verify`: reads the four inputs, loads `I`,
  calls `verify`, exits 0 exactly when it answers `true`. Its shell is
  what stays read by eye.

No theorem about a parser is needed: each of (a) to (d) says what the
parser answered. `Scan.print_scan` is what makes a claim about an item a
claim about the file's characters. Not said: that TeX reads a file as the
scanner does.

### As built (2026-12-20)

The theorem of strings alone is proved, `Imprimatur.Model.verify_sound`
(`model/Model/Strings.lean`), on Lean's standard axioms, and the verifier
runs as `imprimatur-verify` (`model/VerifyMain.lean`). It did not need the
replay of the tool restructured: the verifier has its own, written to be
the hypothesis by unfolding.

- **`Model.Verify`.** `Inputs` is `I`: the width, what each key states,
  and a base context per view. `recordOf I terms judgements` is the record
  a file gives, each view's context made from the base with the syntax's
  problems cell, no atoms, the notation grammar and the record's synonym
  equations, so that the three `ctxAt_*` facts hold by `rfl`. `metaOf I
  permitted b` is the exporter's word read off the bundle: a key's kind and
  verdict are its entry's, a statement's hashes and its renderings in the
  views the model does not compute are the first entry's that states it
  (looked up by `Stmt.id`, any function, since what is looked up is then
  compared). `replayOk` runs `Prog.run` of each view's `viewRun` over
  `Replay.run` from the record and compares, and decides `hrules`.
  `replays_of_replayOk`: if it answers `true`, `Bundle.Replays` of the
  bundle as the model holds it (`modelOf`: each text a body of generated
  text, each verdict read under the permitted axioms).
- **`Model.Strings`.** `worldTeX`, the record's world with its renderings
  as TeX: a rendering is the text of the model's, and reading back is the
  model's, which never looked at the rendering (`Reads := fun v _ S =>
  AcceptsView v S`). `true_of_replayOk` carries `Model.bundle_true` to it;
  `claims_of_replayOk` is then `checkDoc_sound`. `readsAs_of_render`
  (stated in `SpliceModel.Development`, to move to `Summary.lean`) is
  Pollack-consistency of a rendering with no document in sight, from the
  anatomy's soundness; `readsAs_of_replayOk` applies it to what
  `checkDoc_block` gives of a typeset block. `verify` and `verify_sound`
  join them: the two parses, the replay, `checkDoc`. Both are stated to
  be read in a paper: `verify` is one `match` on the two parses, with one
  clause for two that succeed; and the
  theorem's conclusion names its parts, the world the files present
  (`worldOf`), its development (`developmentOf`), the record the bundle
  holds (`recordIn`), and `Reads`, that every typeset block or inline
  item of the files reads only as its key's statement (`ItemReads`).
- **`Model.Command`.** The shell, in the library so that a paper can show
  it: `verifyFiles` gathers each argument of `verify` on a line of its
  own (the strings by `IO.FS.readFile` and `readFiles`, `I` by
  `readInputs`, `check`'s defaults and the macros) and calls it.
  `VerifyMain.lean` reads the flags and prints the answer.
- **`imprimatur-verify`.** Run in the Lean project (`lake env`), with
  `--root` the paper's directory and `--bundle`, a bundle exported with
  its record. The shell reads the files once into a table,
  which is the verifier's `files`; computes the document's requests itself
  (`Splice.requests`) for the settings; loads the environment as the
  export does; and builds `I` (`stmtOf` mirrors `exportEntries`; a
  context per variant by `renderCtx` and `Prog.ctxOf`). `--explain`
  prints, when the answer is `false`, what differs: no theorem is of that
  report.

On `examples/semantics` (33 entries; prose, rules, math and grammar views)
it answers `true`, and `false` when a view's text is changed in the
bundle, when half the record is dropped, and when the paper is edited.
On the paper about imprimatur (123 entries, 285 views), in a copy whose
Lean project requires this tree, it answers `true` in 11 s, once the
`module` judgements below are fixed; before, it refused the three views
the tool's replay refuses.

What the statement proved has that the plan's did not:

- `verify` takes `check`'s options and the macros the paper's packages
  define (`opts`, `extra`), which the command line computes; the shell
  passes the defaults and `--macro`.
- The record is parsed as a bundle's file, for its `terms` and
  `judgements`.
- A key that names no declaration, group or display (a key of custom or
  index views only) states, in `I`, a group of no rules under its title:
  the model's `Stmt` has no other way to say "nothing".

Limits, each a way to answer `false` of an honest export, none a way to
answer `true` wrongly:

- **A view's context does not know its key.** `Record.ctxAt` is by view.
  The export's context has the key, which the math view reads for
  `\leanhypref` (`Views/Math.lean`, `hypRefs`); the verifier replays with
  no key, so a block whose hypotheses the paper refers to would differ.
  The paper has none. To lift it the model's context must depend on the
  statement, with the key in it.
- **Challenge entries** (`@challenge`) are not replayed by the tool and
  are refused here.
- **`IMPRIMATUR_DRIVE=0`**, and a bundle exported without `--judgements`,
  have nothing to replay.

**The missing `module` judgements, found.** The record's table wrote a
binder's name without its macro scopes (`Record.binderName`), and the
renderer names a binder Lean named, whose body does not use it, `_`
(`Render.lean`, the `.lam` case; `Views/Math.lean` reads the same bit). So
a replay over the table's terms saw `x` where the export saw a hygienic
`x✝`, named the local `x` where the export named it `_`, and asked its
next question under another scope. The table now marks such a name
(`✝x`), and reading it gives a name with macro scopes again
(`Record.binderOfString`), one scope, the same in every run. This changes
the bundle's terms and scopes where a binder is hygienic.

### The replay, as it is

`Replay.replayBundle` (`extract/Imprimatur/ReplayRun.lean`) is close to
`Bundle.Replays` and is not it:

- It runs each view in `ReplayM` directly (`Driven.viewAct` at `m :=
  ReplayM`); `ViewReplays` runs the view's program by the interpreter
  (`Prog.run` of `viewAct` at `m := Prog`).
- It builds each view's context in the run: the grammar by
  `notationGrammar`, the synonym equations from the record (`synonyms`, a
  `ReplayM` action). The model's `Record.ctxAt` is data with three facts.
  Phase H left the synonyms open for the same reason.
- It finds what a key states in the environment (`projectEntries`,
  `projectDisplays`, `projectGroups`, `env.find?`), in `IO`, mixed with
  the comparison.
- It compares the text, the problems and the formula records, and reports
  judgements missing. It does not check that a `rules` view names
  constructors (`hrules`).
- It reads the judgements from the file it replays, so it cannot be
  pointed at `bundle.json`.

### Approach

1. **The inputs, then a pure function.** Split `replayBundle` into the
   part that reads the environment (`I`: a context per variant, and per
   key its `Stmt` and the entry's options) and `replayOk I R b : Bool`,
   which is `Replay.run` and comparisons. The report stays, computed
   beside it.
2. **Run the program.** The replay runs `Prog.run (act ctx)` for `act :=
   viewAct (m := Prog) …`, as the export's driver builds it, so that what
   it runs is `ViewReplays`'s term by unfolding. The alternative, proving
   `Prog.run (viewAct at Prog) = viewAct at ReplayM` with the homomorphism
   laws of `Model.Prog`, changes no code and is a larger proof.
3. **The context as data.** A first pass over the record computes each
   view's context (the synonyms among it); `recordOf I R` has it as
   `ctxAt`, with `ctxAt_problems` and `ctxAt_atoms` by `rfl` and
   `ctxAt_grammar` by the call the fact names.
4. **`hrules`, decided.** For a `rules` view the replay also evaluates
   `rulesParts` and requires `rulesOf` of it to be `some`. The smaller
   item of phase H closes.
5. **`metaOf I b`.** The kinds, hashes and verdicts are the bundle's own,
   and `stmt` is `I`'s lookup, so `Entry.Replays`'s `kind` and `verdict`
   hold by definition. This is the exporter's word as before, now said of
   the file.
6. **The theorem**, in `model/`: per view from `replayOk`'s comparisons
   (`dedupOnce_eq_empty` for the problems, as in `Model.Export`), then per
   entry and per bundle.
7. **One bundle.** The replay takes the `bundle.json` that `check` reads.
   Either `build` records the judgements in it, or the record is a second
   file and the replay takes both (decision 1).
8. **The world over TeX**, and the bundle's truth of it from a replay
   that succeeds (*The verifier*, first item).
9. **`checkDoc_pollack`** (second item).
10. **`verify`**, the theorem of strings alone, and `imprimatur verify`
    (third and fourth items).

### What becomes of phase H, and of the export's certificates

Phase H's theorem turns from soundness to completeness: an export that
drives its views writes a bundle the replay accepts, given that the
encoding is faithful. It is no longer what the paper's truth rests on.

Making the export's write proof-carrying (the `Drove` certificate kept
through `Driven.runView`, `Entry.runRendered` and the entry, to an
`Exported` value with `Bundle.Replays` of the raw record) would close
phase H's "read off the code" for that completeness claim. Not planned:
the replay failing says the same at run time. Two things of it are worth
doing anyway:

- **The export fails on a judgement it did not encode.** When it records
  judgements, every key of the raw table must have one in the bundle;
  otherwise it stops and names the key. By `throw`, not `assert!` or
  `panic!`: a panic in compiled Lean prints and carries on with a default
  value unless `LEAN_ABORT_ON_PANIC` is set, so the bundle would be
  written. This would have reported the paper's three.
- **`dedupOnce` once.** `Driven.runView` and `Entry.runRendered` both
  apply it to the driven view's problems.

### Steps

1. Fix the missing `module` judgements; `refresh.sh` and the paper's CI
   run the replay beside the audit. Independent of the rest.
2. Decision 1, measured: the export's time and the bundle's size with the
   judgements recorded, on the paper and on uktax.
3. Approach 1 to 4: the replay restructured. Its report on every example
   unchanged (`scripts/e2e.sh`).
4. Approach 5 and 6: the theorem. `scripts/check-axioms.lean` covers it.
5. Approach 7. The paper's first conjecture is then a theorem.
6. Approach 8 and 9, in the splicer's model: neither needs the replay.
   They can go beside steps 3 to 5.
7. Approach 10: `verify`, its theorem and the command. `refresh.sh` and CI
   run it in place of `check` and the replay. The paper's second
   conjecture is then a theorem.
8. Decision 3 if taken: the audit asks Lean the record's judgements again.
9. The paper: the two conjectures as theorems, rendered from the Lean; the
   instance for the paper itself, with its counts generated; the figure;
   the paragraph *The hypothesis*; and the sentence before Theorem 13 that
   Lean's host "records every answer in the bundle", which holds only
   under `--judgements`.

### Risks

- **Cost.** The second export and the replay took 60 s on the paper, where
  `build` takes 34 s; the replay alone was not measured. It is paid by
  whoever wants the theorem (CI, `refresh.sh`), not by every `build`.
- **The context's first pass.** If a view's synonyms depend on the state
  the earlier views left, step 3 is not a pure pre-pass. `startView`
  resets the logs, not the world: to be read.
- **Two world types.** The splicer's theorem of the code is of a world
  over TeX, the model's of a world over bodies. If the bridge (approach
  8) is not the restatement it looks, the theorem of strings alone waits
  on it, and the first theorem does not.
- **The size of the proof terms.** Phase H's frame module outgrew the
  kernel when the interpreter was pushed inward; approach 2's first form
  avoids that, the alternative may not.

### Decisions needed

1. **One file or two.** `bundle.json` with the judgements in it (one file,
   one theorem's worth of hypotheses, 3.5 times the size on the paper, and
   every `build` pays the recording), or `bundle.json` and a record file
   beside it, replayed together. Recommended: two files, unless step 2
   finds the recording cheap.
2. **What the commands are.** `imprimatur verify` computes `verify` and
   asks Lean nothing beyond loading `I`. `imprimatur audit` asks Lean
   again. Either they stay two, or `audit` runs `verify` first, so that
   one command says the files are true of this Lean. Recommended: `audit`
   runs `verify`; `replay` stays as the report of what differs.
3. **The judgements, asked again.** The audit asks Lean the formula
   records again, not the judgements the replay answers from. An audit of
   the record (each judgement's question put to Lean, the answers
   compared) would make "true of the record" into "true of this Lean" for
   a reader who trusts Lean. `--drive` is near it: it runs the views with
   Lean as the oracle and compares the texts. Recommended: yes, after the
   theorem.

## Phase J: two tools, and the bundle between them

Planned 2026-12-22. Phase I ends with one verifier, of strings and of `I`,
what the replay reads of the development as built. `I` is not a string:
the command loads it from the compiled Lean, by code no theorem is of
(`Model.Command.readInputs`, `unsafe`). So the theorem "of strings alone"
has an argument that is not one, and the paper must say so beside it.

This phase splits the work in two at the bundle. One tool faces the paper
and asks Lean nothing; the other faces the Lean and never sees the paper.

```lean
-- the paper against the bundle: pure, no Lean, a theorem
def verify (opts : ApplyOpts) (extra : Array String) (c : String)
    (files : String → Option String) (json : String) : Bool

-- the bundle against the Lean: runs Lean, no paper, no configuration
def audit (json : String) : MetaM Bool        -- in the development's environment
unsafe def auditFiles (libs : List System.FilePath) (bundle : System.FilePath) : IO Bool
```

> **The claim, in two parts.** If `verify opts extra c files json = true`
> and `audit json = true` in the environment of a development, then the
> paper the files hold is true of that development and reads only as it.
> The first conjunct is a theorem. The second is the trusted hypothesis,
> made a computation: it is trusted to mean what it says, and Lean is the
> one thing trusted for it.

### Where things stand

- **`verify`** (`Model.Strings`, as of the branch `single-bundle`) takes
  `I`, `opts`, `extra`, `c`, `files` and `json`. The bundle's entries are
  replayed over the record the same bundle holds; the record's text is no
  longer a second argument.
- **`I`** (`Model.Verify.Inputs`) is three things: `stmt`, what each key
  states, a constant with its type and value, a group or a display;
  `base`, the renderer's context at each view, which is the notation's
  rules and the settings; and `width`. `readInputs` makes all three from
  the loaded environment. It reads `json` only to find which variants of
  the notation the bundle has views in.
- **The bundle** holds, per key, the renderings, two hashes, a kind and a
  verdict with the axioms found; and, with `--judgements`, a table of
  terms and Lean's answers over it. It does not hold the notation's rules,
  nor the constants: of a key it has a name and a kind.
- **`imprimatur audit`** (`extract/Imprimatur/Audit.lean`) loads the
  development and asks Lean again the two judgements recorded with each
  formula. It does not read the record's judgements (phase I, decision 3,
  not taken), nor compare what a key states, nor recompute a verdict.
- **What ties `I` to the Lean today** is that the command loads it. That
  is a weak audit done implicitly, inside the tool whose theorem is meant
  to need none.

### What the bundle must come to hold

For `verify` to need no `I`, a pure function must make one of `json`:

> `inputsOf : FileBundle → Inputs`, and `verify … json` is today's
> `verify (inputsOf b) … json` at the bundle `b` that `json` parses to.

1. **The statements.** For each key, what it states, as terms over the
   bundle's own table: a declaration's name, kind, universe parameters,
   type, and the entry's options; a group's rules; a display's members.
   The model's `Stmt.decl` carries a `ConstantInfo`, value and all. What
   the views read of it is to be measured (step 1): if the type and the
   kind are all, the statement in the bundle is small; a proof term is
   not to be serialised.
2. **The notation.** The rules (`NotationRule`), the metavariable rules
   and the settings that make a `Render.Ctx`: the styles, the strip list,
   the variant. The rules are data already; their patterns are terms.
3. **The width**, with the settings.

The bundle then has three parts: entries, record, and this, which we call
its *environment*. It grows; by how much is step 1's to measure.

### The theorem to reach

> **Of strings alone.** For all `opts`, `extra`, `c`, `files` and `json`:
> if `verify opts extra c files json = true`, there are `cfg` and `b` with
> `Config.parse c = .ok cfg`, `Bundle.parse json = .ok b`,
> `Claims (worldOf (docOf cfg files) b) (docOf cfg files) b opts`, and
> `Reads (docOf cfg files) b`.

It is phase I's theorem with `I := inputsOf b`: `verify_sound` holds for
every `I`, so the proof is an instantiation, and the work is in `inputsOf`
and the parser of the new part. `worldOf`, `developmentOf`, `recordIn`,
`Reads` and `ItemReads` lose their first argument. Nothing is unsafe in
the command that runs it: it reads three files and calls a function.

What the theorem then says is *true of the world the bundle presents*, and
no more. Phase I's said the same of the world `I` and the bundle present,
and left "`I` is the development's" to the loading.

### The audit, specified

`audit json = true` exactly when, in the environment it runs in:

1. **Statements.** Each key's statement in the bundle is the
   environment's: the constant of that name has that kind and that type
   (compared as terms, after the table is decoded), or the notation module
   declares that group or display with those members.
2. **Notation.** The rules and settings in the bundle are those the
   notation module's environment extensions hold.
3. **The record.** Each recorded question, put to Lean again, gets the
   recorded answer: phase I's decision 3, now required, and covering every
   kind of question the host asks, not the two judgements per formula
   alone.
4. **Verdicts.** For each key, the axioms listed are those the walk of its
   proof's dependencies finds, and `sorry` is among them exactly when the
   bundle says so.
5. **The kernel, optionally** (`--recheck`). The modules the statements
   come from are replayed through Lean's kernel (`Lean.Environment.replay`,
   or `lake comparator`, in Lean since v4.35.0), so that a compiled file
   altered after the build, or a declaration added behind the kernel's
   back, is refused. Slow on a development with large imports; off by
   default, on in CI.

No theorem in Lean is of `audit`: there is no model of the elaborator to
prove it against. It is the definition of the hypothesis. What is proved
stays on the other side of the bundle.

It needs neither `c` nor the files. Which axioms a paper permits is the
paper's policy, and `verify` applies it to the axioms the bundle lists;
the audit says only that the list is right.

### What becomes of the commands

- `imprimatur-verify` needs no Lean project, no `lake env`, no `--lib`. It
  can be a subcommand of the splicer's binary, if the replay's code can be
  built without Lean's frontend (risk 2); else it stays the model's.
- `imprimatur audit` takes the bundle and the development, and gains
  checks 1 to 4, then 5.
- `imprimatur replay` stays as the report of what differs.
- `Model.Command.readInputs` goes. What it computed, the export writes.
- Phase I's decision 2 ("`audit` runs `verify` first") is withdrawn: the
  two tools share no input but the bundle, and are run separately.

### Steps

1. **Measure.** What the views read of a `ConstantInfo`; the size of the
   statements and the rules as terms over the table, on the paper and on
   uktax. Decides 1 and 2 of *What the bundle must come to hold*.
2. **The statements in the bundle.** Export writes them; `Bundle.parse`
   reads them; the model's `Stmt` is made of them. `readInputs` still
   builds `base`.
3. **The notation in the bundle.** Likewise for the rules and settings.
4. **`inputsOf`**, and `verify` without `I`. `verify_sound` restated; the
   command loses its loading. The paper's Figures 6 and 7 and its last
   theorem regenerate; the trust-gap paragraph beside Figure 7 goes.
5. **The audit, checks 1 and 2.** These replace what loading did, and
   should land with step 4, so that nothing is tied to the Lean by less
   than before.
6. **The audit, check 3**: the record's questions asked again.
7. **The audit, check 4**: the verdicts recomputed.
8. **The audit, check 5**: the kernel's re-check, behind a flag.
9. **The paper.** Section 6 ends on two tools and the bundle between
   them; the table of artifacts loses the row for `I` as a thing loaded;
   *What is trusted* names the audit as where Lean enters.

10. **The corollary, with the oracle abstract.** A theorem that needs no
   model of Lean: for any host that agrees with the record a bundle
   holds, a view run over that host asks the questions the replay asked
   and prints the text the replay printed. A replay that succeeds found
   every answer it asked for, so agreement on the record is enough.
   `Model.viewReplays_of_export` is near it, of the host the export
   drives. With `verify_sound` it gives *Both tools* (below), from the
   hypothesis that Lean's host agrees with the record, which is what
   check 3 computes.

Steps 1 to 5 are the phase. Steps 6 to 8 each shrink what is trusted and
can follow one at a time. Step 10 depends on none of them and can be
proved now, against today's `verify`.

### Both tools

> **Both tools.** If `verify … c files json = true` and `audit json =
> true` in the environment `E`, then every block of the files that TeX
> typesets, on a key `k` that names a declaration, in a view `v`, with
> text `r`: (1) `E` has a constant `d` of that name; (2) its proof rests
> on the axioms `c` permits and on no `sorry`; (3) `r` is, with the
> authors' text in its slots, what the extractor's view `v` prints of
> `d`'s type when it asks Lean in `E`; (4) in a math, prose or rules
> view, each formula of that rendering has one reading that Lean types in
> `E` and judges to be the part it was printed from.

The bundle and the record are not in the conclusion. (1), (2) and (4) are
`verify_sound`'s conclusions with the audit's checks 1, 3 and 4; (3) is
step 10. The paper states it as a conjecture beside the audit's
(imprimatur-paper, Section 6).

### Risks

1. **The size of the bundle.** With the record it is already 3.5 times
   the plain bundle on the paper. Statements and rules as terms add to it.
   If it is too much for every `build`, the environment and the record are
   written only when the export is asked for them, as the record is now.
2. **The replay imports Lean's frontend**, for `Expr` and the types it
   computes over. A `verify` that asks Lean nothing may still need Lean's
   library to build. That is no trust in a Lean development, but it keeps
   the verifier out of the splicer's toolchain.
3. **The context is not all data.** `Render.Ctx` has cells and, in a
   notation module's own views, code. Those views the model does not
   compute already; `inputsOf` covers the views it does.
4. **Check 1 by comparison of terms.** The bundle's terms are written
   without the numbers Lean gives the names it makes up (phase I found a
   defect of this kind). The comparison must be of what the views read,
   or it will refuse a faithful bundle.
5. **Weaker on its own.** Until step 5 lands, a `verify` without `I`
   says less of the Lean than phase I's does. Steps 4 and 5 go together.

### Decisions needed

1. **Is a proof term ever serialised?** Recommended: no. A statement in
   the bundle is its type and kind; that it is proved is the verdict's
   part, and check 4's.
2. **The environment in every bundle, or on request.** Recommended: on
   request, with the record, under the one flag; `verify` refuses a bundle
   without them.
3. **Where `verify` lives.** The splicer's binary if risk 2 allows,
   else the model's. Recommended: decide after step 4.
4. **The kernel's re-check: which tool.** `Lean.Environment.replay` in
   process, or `lake comparator` as a subprocess. Recommended: try the
   first; it needs no challenge files.

### As built

#### Step 1: the measurement (2026-12-22)

*What the views read of a `ConstantInfo`.* Its name, universe parameters,
type and kind. Of a definition, its value, in three places: the math view
of a definition, the unfolding of a reducible one (`Typing.whnf`), and the
names its author gave its binders (`authorNames`, of the definition and
its matchers). Of an inductive type, its constructors and the number of
its parameters; of a constructor, its type and that number. No view reads
a theorem's value.

*More than the plan listed.* The views do not read the keyed constants
alone. `Render.Ctx.env` is consulted in pure code for every name a view
meets (`find?`, a structure's fields, whether a constant is reducible),
and coercions are looked up by name. None of this is a question the record
holds, so the bundle must hold each constant looked up, and each name
looked up that names nothing.

*Sizes*, of the bundle exported with `--judgements`:

| | paper | uktax |
|---|---|---|
| plain bundle | 1.4 MB | 506,694 B |
| with the record | 5,267,503 B | 1,348,662 B |
| with the record and the environment | 5,865,704 B (+11%) | 1,545,880 B (+15%) |
| entries | 132 | 73 |
| constants looked up | 773 | 199 |
| rules | 551 | 200 |
| nodes added to the table | 7,036 (12,923 → 19,959) | 174 |
| the export | 11.2 s | 1.7 s |

On the paper the 773 names are 376 definitions (267 written with a value,
104 reducible), 136 constructors, 87 inductive types, 67 theorems and 107
names that name nothing. The environment's own JSON is 322 KB, of which
the rules are 182 KB and the statements 14 KB; the nodes it adds to the
table are 269 KB (6,006 under types, 5,391 more under values, 5 under
rules: a rule's patterns are syntax, not terms).

*Decisions.* 1: no proof term is serialised, and none is read; the
measurement supports the recommendation. A definition's value is written
only where a view may read it: of a reducible definition, of one a key or
a display names, and of their matchers. 2: on request, under
`--judgements`; at +11% and +15% on a bundle the record has already made
3.7 and 2.7 times the plain one, the environment is no reason to choose
otherwise, and the record is.

#### Step 10: the oracle abstract (2026-12-22)

`Model/Agree.lean`. A host is the record with another table of answers
(`hostOf E J`); it agrees with the record when it answers the same every
question the record answers (`Agrees`). `run_agrees`: if a program's
replay over a record with no raw judgement ends with no question missed,
its run over any agreeing host has the same end and the same state.
`viewOk_agrees` and `viewOk_agrees_recordOf`: a view the verifier accepted
against the text `t` answers `t` over any such host, from the record's own
world. No axiom beyond Lean's three.

What differs from the plan:

- `Model.viewReplays_of_export` is not near it. That theorem is of the raw
  record the export's own drive leaves (monotonicity over more raw
  answers); this one is of another table of keyed answers. They share a
  shape only.
- *A replay that succeeds found every answer it asked for* was not so.
  The replay logged a missed question and went on with a default, and
  `viewOk` did not look at the log. It now requires the log empty
  (`s'.logs.missing.isEmpty`), and `explain` reports a missed question.
- `ask`, on an answer found, decoded it in the state the question left.
  It now decodes with the judgements withheld (`Env.withoutJudgements`,
  `decoding`), so that decoding an answer asks nothing: without this the
  host's other answers could show through a decode.

#### Steps 2 to 5: the environment, `inputsOf`, the audit's first two checks (2026-12-22)

Done together, in one commit.

- **The bundle** has a third part, `environment`
  (`ImprimaturBundle.EnvironmentData`, the schema's `environment`): the
  settings (width, styles, strip list, imports, packs), the notation
  (rules in the order they are tried, metavariable rules, conventions,
  categories, rule styles and labels), each constant looked up, and what
  each key states. Terms are indices into the bundle's table. Written by
  the export under `--judgements` (`Imprimatur.Environment.encode`,
  `Export.exportEnvironment`), read by `Environment.read`.
- **Which constants** is found by logging: under `--judgements` the
  context's environment and coercion table are wrapped
  (`Imprimatur.Looked`), and each name looked up is noted. The note is a
  side effect behind `implemented_by`; the export is the only code that
  reads it. A name the replay looks up that the bundle lacks is answered
  as naming nothing, so a list too short fails the replay rather than
  passing it (tried: one constant dropped, `verify` false).
- **`inputsOf : FileBundle → Inputs`** (`Model/Inputs.lean`) reads that
  part. A bundle without an environment, or with one that does not read,
  gives inputs under which no key states anything, and is refused.
- **`verify opts extra c files json`** and `verify_sound` are as *The
  theorem to reach* states them. `recordIn`, `worldOf`, `developmentOf`,
  `ItemReads` and `Reads` lost `I`. The proof is the old one at
  `inputsOf b`.
- **The command.** `Model.Command.readInputs` and `stmtOf` are gone;
  `verifyFiles` and `imprimatur-verify`'s `main` are not `unsafe`; the
  executable loses `--lib` and `supportInterpreter`, and runs outside any
  Lean project (examples/semantics: `verify: true` in 0.2 s from a
  directory with no `lakefile`).
- **The audit** (`Audit.environment`, `Audit.runEnvironment`). Checks 1
  and 2 are one comparison: the audit encodes the environment again from
  the Lean, for the keys and the names the bundle lists, over the
  bundle's own table, and compares the two as JSON, part by part. It
  prints `audit: the environment: N statements, N constants, N rules
  compared, N differ`, and each difference. `imprimatur-export --audit`
  needs no `--requests` when the bundle holds an environment (the imports
  and notation files are read from it); `imprimatur audit` takes
  `--bundle FILE`, the splicer's existing flag, to audit a bundle other
  than the last build's, which has no environment.

What differs from the plan, and what is left:

- **Risk 2, decision 3: `verify` stays in the model's package.** It loads
  no development and needs no interpreter, but the replay computes over
  `Lean.Expr`, so the executable links Lean's library. It cannot be a
  subcommand of the splicer's binary without that.
- **Risk 4 was real, in the rules.** A pack rule's sort is a string in
  which Lean's made-up universe names appear (`?_uniq.N`), different at
  each run, so an honest audit differed on 11 rules. The context's rules
  are now canonical in those names (`Validate.canonSorts`). Terms needed
  nothing: the table already writes them without such numbers.
- **The audit checks what the bundle lists.** A constant is compared when
  it is among the bundle's; that the list is all the views read is the
  replay's to enforce (above), not the audit's.
- **Settings are not audited.** The width, strip list, styles and imports
  are choices of the paper's configuration, not facts of the Lean; the
  audit takes them from the bundle. The rules, conventions and
  metavariable rules are compared.
- **Tried by hand** on examples/semantics, each change made to the
  bundle's JSON: no environment, `verify` false; two constructors' types
  swapped, `verify` true and the audit reports 2; a rule's template,
  `verify` false, audit 1; a style flag, `verify` true, audit 1 (the
  styles a notation module declares are compared); two statements
  swapped, `verify` false, audit 2; a reducible flag removed, `verify`
  true, audit 1; the width, `verify` true, audit 0 (above).
- **Tests.** `extract/environment/*` (seven: the round trip through
  `encode` and `read`, and the audit on a faithful and an altered
  bundle). No test in CI yet runs `imprimatur-verify` on a bundle with an
  environment end to end.

#### Step 6: the record, asked again (2026-12-22)

`Audit.record`, run by `imprimatur-export --audit` after checks 1 and 2.

- **How.** Not by decoding each recorded question and putting it to
  Lean: a question's arguments are not all in the record (the `denote`
  question's reading and atoms, a `signature` question's pattern are
  written as text). Instead each view the verifier replays is run again,
  the same program (`Driven.viewAct`) in the same context (the bundle's
  environment, read by `Environment.read` as `inputsOf` reads it), by the
  driver of phase H with Lean answering, from the bundle's own table of
  terms. Lean's answers are recorded as the export records them, so a
  question and its answer are spelt over the same table, and each is
  compared with the bundle's judgement of that question.
- **What it requires.** Lean is asked nothing the record does not hold;
  each answer, with the holes it leaves, is the recorded one; and the
  view prints the bundle's text. That is step 10's hypothesis, computed:
  Lean's host agrees with the record on every question the replay asks.
  The synonym equations of each notation variant, which the context is
  built from, are elaborated again and compared likewise.
- **What it leaves.** A recorded judgement that no such view asks for is
  counted, by kind, and not compared: no replay reads it. These are the
  questions of the views the model does not compute (`lean`, `meta`, the
  indexes, a project's own).
- **The settings a run depends on** went into the environment:
  `openScoped` and `maxHeartbeats`. Each view runs under the export's
  budget.
- **Measured.** The paper: 90 views run again, 215 not covered, 10,638
  questions asked, 0 differ; 385 recorded judgements not asked for
  (`typecode` 117, `module` 109, `doc` 96, and 60 others); the whole
  audit 5.9 s. uktax (against `expected/paper.tex`): 61 views, 1,584
  questions, 0 differ, 301 not asked for. examples/semantics: 25 views,
  754 questions, 0 differ, 90 not asked for. `verify` is true of all
  three bundles (9.2 s on the paper).
- **Tried by hand** on examples/semantics: a recorded `sortkey` answer
  changed, and the synonym equations dropped, each leave `verify` true
  and the audit reports 1; a `print`, `type`, `typed`, `agrees` or `doc`
  answer changed makes `verify` false and the audit reports 1.
- **A defect found in checks 1 and 2**, on the paper: four pack rules
  differed in their sorts. A pack's sorts are derived once and kept
  (`packCache`); elaborating the paper's notation files derives them in
  the elaborator's context, where `Function.comp`'s and three others'
  are found, and the export, which starts afresh, finds `*` for them.
  The audit now starts afresh as the export does. That the derivation
  depends on where it runs is the extractor's, and not this phase's to
  change.
- **Tests.** `extract/environment/record-agrees`,
  `tampered-judgement`, `missing-judgement`, `tampered-text`.

#### Step 7: the verdicts, computed again (2026-12-22)

`Audit.verdicts`. For each key, of what the bundle's environment says it
states, the verdict is computed again in the development and compared
whole with the bundle's: the axioms, whether `sorry` is among them, and
the cone with what is untrusted in it and why. More than the plan asked
(the axioms and `sorry`): the verifier's `Verdict.trusted` reads the cone
too, so the cone is checked with them.

- The export's computation was moved into two functions the audit calls
  as well (`declVerdict`, `groupVerdict`, in `Entry.lean`), so the two
  cannot drift. The goldens are unchanged.
- The cone depends on the trusted prefixes, a setting; `trustedPrefixes`
  went into the environment.
- A `@challenge` key is not computed again: its statement is another
  module's, which the audit does not load.
- On the paper 132 verdicts, on uktax 73, on examples/semantics 33: 0
  differ.
- Tests: `extract/environment/verdicts-agree`, `tampered-sorry`,
  `tampered-axioms`.

#### Step 8: the kernel, again (2026-12-22)

`Audit.recheck`, behind `imprimatur-export --audit … --recheck` and
`imprimatur audit --recheck`. Decision 4 as recommended:
`Lean.Environment.replay`, in process.

- **What is sent.** Every constant the audit's environment took from a
  compiled module outside the trusted prefixes, over an environment
  imported afresh that holds only the trusted modules those modules
  import. One replay of the whole development, not one per module as
  `leanchecker` does: it needs one import, and none of the toolchain's
  functions that changed between the supported versions
  (`importModulesCore`, `finalizeImport`, `readModuleDataParts`).
- **Wider than the plan's wording.** Not the modules the statements come
  from alone, but all the development's: a statement's proof may rest on
  any of them.
- **What it does not check.** The modules under the trusted prefixes
  (Lean's, Mathlib's) are taken as given, as the cone takes them. What a
  notation file declares is elaborated by the audit's own process and is
  not sent again. Unsafe and partial constants are skipped, as
  `leanchecker` skips them. And a forged constant the kernel accepts is
  accepted: the check is of proofs, not of who wrote them.
- **Measured.** The paper: 15,367 constants of 112 modules, none
  refused; the audit takes 26.7 s with it, 5.9 s without. uktax: 9,191
  constants of 58 modules, 9.4 s. examples/semantics: 8,361 of 54, 4.1 s.
  (Each development imports the extractor's library for its notation
  commands, and that is replayed with it.)
- **Compiled under v4.35.0 only.** `Lean.Environment.replay` is a
  deprecated synonym there (`Compat.kernelReplay` silences the warning);
  the other supported toolchains were not tried on this machine.
- **Tests.** `extract/environment/recheck-agrees`; `recheck-forged`, a
  theorem of `False` proved by `True.intro` among the constants, refused.
- **Before Lean v4.30 the kernel is not asked** (found by CI, on
  v4.28.0-rc1). There `Lean.Environment.replay` adds to an elaborator's
  environment, not the kernel's alone: private names two modules share
  collide, the auxiliary recursors of a nested inductive are not found
  again, and an honest development is refused. `--recheck` on such a
  toolchain sends nothing and reports that as a problem, so the audit
  fails and does not pass in silence (`Compat.kernelReplayReliable`).

#### Step 9: the paper (2026-12-22)

On a branch of imprimatur-paper, `two-tools`, built in a scratch copy
against this branch; the paper's pin is not moved.

- **Regenerated.** Theorem 15, Figure 6 (the verifier, without `I`) and
  Figure 7 (the command: three files read, nothing loaded, not `unsafe`);
  the definitions under *What the verifier shows*; the index of notation.
- **A theorem block for step 10**: `run_agrees`, as Theorem 18, after
  Conjecture 17, whose conclusion (3) it gives. Its binders were renamed
  for the paper (`H`, `q`, `prog`): the paper's metavariables `E`, `k` and
  `p` are of other types. `viewOk_agrees_recordOf` is cited by name: its
  statement needs notation for the verifier's per-view check, which the
  paper does not show.
- **By hand.** The trust-gap passage beside Figure 7 is gone; Table 1 has
  a row for the bundle's environment and none says `I` is loaded;
  Conjecture 16's conclusion (5) and Conjecture 17's hypotheses have no
  `I`; the paragraph after them says what `audit` now computes, with this
  paper's numbers; *What is trusted* names the audit as where Lean enters.
- **What the paper's own check found.** `readPat`, which `inputsOf` reads
  rules by, was `partial`: the verifier's cone had an opaque constant in
  it, and `check` said so (`untrusted`). It is by fuel now.
- **The attestations.** Twelve `\leancheck` sites (sixteen keys, the
  splicer's laws and `checkDoc_sound` among them) drifted: `Bundle`
  gained a field, which is in their cone; their statements are as they
  were. Each was read again against its prose and accepted by key. After
  that `check` reports 0 stale, 0 errors, 0 warnings; the replay 133
  entries, 91 views, 0 differ, 0 missing; the audit with `--recheck`
  nothing differing and 15,795 constants of 116 modules through the
  kernel, none refused; and `imprimatur-verify` answers true of the
  paper, in ten seconds (the paper's sentence now says ten).
- **The chart.** `analytics/chart.py` lists `Environment.lean` and
  `Looked.lean` with the extractor's validation. It counts `sorry` after
  stripping strings and miscounted an interpolated string in
  `Audit.showVerdict`, which is written without nested quotes now: 39,183
  lines in 131 files, 0 sorry.
- **The audit as a figure.** The audit of a bundle that holds its
  environment is one function, `Audit.auditFile`, which `main` calls and
  the paper shows as source beside the verifier's command: the bundle
  read, the development loaded from the settings the bundle holds, and one
  line per check. With it, such a bundle's settings are used whatever
  requests are given (the splicer still passes them): before, the modules
  to import and the settings of the formulas' check were the requests'.
  `verify_sound` names the document, `doc = docOf cfg files`, as a
  conclusion of its own, so the theorem has five.
- **As it was.** Figure 5 (`analytics/verified-diagram.py`) still draws
  `audit` dashed, outside the theorems, which it remains.
- **The theorem, of the files.** After the phase, the theorem a paper
  shows is stated of a file system and three paths, not of three strings
  (`Model/Strings.lean`). `FileSystem` is the text at each path;
  `Φ.under root` is the files by their paths from a directory;
  `HoldsConfig`, `HoldsBundle` and `HoldsDoc` say what a file holds, the
  first two that its text parses to the object. `verifyAt opts extra Φ
  root config bundle` is `verify` of the text at those paths, and
  `verifyAt_sound` is `verify_sound` with each string named by the path
  it is read at; `verify` and `verify_sound` are as they were. The
  command reads the files into one `FileSystem` (`readFileSystem`, in
  place of `readFiles` and two `IO.FS.readFile`s) and calls `verifyAt`,
  so which files are read, and at which paths, is inside the theorem;
  what is left to read by eye is that the map is the disk's. No clause
  says that a directory holds a development: that is Lean's. Two things
  met on the way, neither changed here. `FileSystem` is an `abbrev`: as a
  `def` its value is not written to the bundle's environment
  (`Environment.writesValue` writes the reducible definitions and those
  the keys name), the views read it all the same, and the verifier's
  replay then failed to read back every formula with a variable of that
  type, where the extractor's replay, over Lean's own environment,
  passed; the verifier answered false, as it should, but the two replays
  differ there. And a display of `HoldsConfig` is refused as untrusted,
  rightly: `Config.parse` rests on the TOML parser, which is `partial`.
  The cone of `verify`'s own display reaches the same parser and is not
  refused, because its walk gives up at 2,000 members (`Trust.maxCone`)
  before it gets there, and `check` does not report a walk that gave up.
- **One bundle.** The model's bundle and the file's are two instances of
  one structure (`Imprimatur.Bundle σ π`), and `modelOf` takes the file's
  to the model's; but the theorems of the record took a model's bundle
  with a record `R` and the keys' data `E` given apart, so a paper showed
  two kinds of bundle. `Model/Strings.lean` restates them of the one
  bundle a file holds: `replayed ax b` is the replay over the bundle's own
  record and environment, `worldIn`, `developmentIn` and `notationIn` are
  what it presents, and `paper_true_of_bundle` and `block_shows_of_bundle`
  are `paper_true_of_replays` and `block_shows` at those, their hypothesis
  computed. The general forms stay. Two things are not unified. `modelOf`
  holds a rendering as one generated segment, so in the model a block of a
  bundle that replays has no slots, and `r = fill (slots r) r'` says
  `r = r'`; the slots are the code's (`checkDoc_sound`). A view of the
  bundle with the splicer's own slot parser (`Splice.body`) needs
  `ViewReplays` generalised from `r = [.gen t]`. And the documents: the
  model's `SpliceModel.Doc` and the code's `Splice.Doc` have no function
  or theorem between them.
- **One bundle, in the laws and the model's soundness.** The splicer's
  laws and the soundness theorems of an abstract development are of any
  bundle the splicer may hold. `Model/Strings.lean` states them of a
  file's bundle. `build_settles_of_bundle` is `build_settles` at
  `modelOf ax b`: the view has no slot, so it is well formed
  (`wf_modelOf`) and the theorem has no hypothesis; it also says nothing
  of the authors' text in slots, which stays the general forms' to say
  (`build_settles`, `slot_kept`). `bundle_true_of_bundle` and
  `check_sound_of_bundle` are `bundle_true` and `check_sound` with the
  development and the notation read off the bundle too (`developmentIn`,
  `notationIn`), and `paper_true_of_bundle` is the second by the first.
  `extract_true` has no such form: the model's `extract` builds a bare
  bundle, with no environment and no table of terms, which the view of a
  real file never equals. The replay stands where "is the extraction"
  stood.
- **One document.** The model's document (`SpliceModel.Doc`, a list of
  pieces) and the code's (`Splice.Doc`, the files as scanned) are not
  related by a function and a refinement theorem, and this was not built:
  the model's `check` compares a block's body with the bundle's rendering
  for its key and view, where the code compares a region with the
  rendering as set for that item (its alias's template, its label, its
  place in its file), so a map from the code's document to the model's
  that made the two checks agree would have to be given the bundle.
  Instead the theorems of the record are stated of the code's document
  and of the bundle as its file holds it, with no view of either:
  `true_of_replayed`, `checkDoc_sound_of_bundle`, `paper_true_of_files`
  and `item_shows`, with `ItemSet` for "the region is the text as the
  splicer sets it". They are `checkDoc_sound` and `checkDoc_block` at the
  world the bundle presents; `verify_sound` is now `paper_true_of_files`
  with the parses. The model's forms stay (`paper_true_of_bundle`,
  `block_shows_of_bundle`), and `build_settles_of_bundle` is still of the
  model's document: nothing like it is proved of the code's build.

## Phase K: a smaller trusted base for reading back

Planned 2026-12-23. Not built. After phase J the trusted hypothesis is a
computation, the audit, and Lean is the one thing trusted for it. But
"Lean" there is wide. Of a formula's reading back, it is three coarse
questions of the elaborator:

- `denote` (`Denote.run`): the reading's term, by 990 lines of `MetaM`
  that make metavariables, unify, insert coercions, postpone and default
  instances;
- `typed` (`Denote.wellTyped`): `Meta.check`, and the instances found,
  under `approxDefEq`, of a term that may still hold metavariables;
- `agrees` (`Denote.agrees`): `isDefEq` with reducible definitions and
  instances unfolded, under `approxDefEq`, again of a term with holes, so
  a unification problem and not a comparison.

This phase keeps the elaborator to propose and asks it to decide almost
nothing. What is trusted of a validated formula becomes a few checks of a
closed term, the first of them the kernel's.

### Where things stand

- **The questions are explicit** (phase H): `Prog.Op`, answered by Lean in
  `Oracle.ask`, one line each, and kept in the record. There are about
  fifty. Nothing in the type says which bear on a verdict and which are
  bookkeeping (the cells, the logs, the timings).
- **The model's side is a parameter**: `Validator.typed` and
  `Validator.denotes` (`SpliceModel/Validator.lean`), each
  `Part → Reading → Bool`. That they are the oracle's `wellTyped` and
  `agrees` is said in prose and by no theorem.
- **The skeleton is there** (phase E): a pure function of the reading
  gives the term with a hole wherever the text writes nothing, and
  `Skeleton.refines` says a denotation is one of the skeletons with its
  holes assigned, a coercion inserted where a type did not fit, and
  nothing else. The bundle records the skeleton and the denotation, and
  the audit checks the refinement again.
- **The audit asks the elaborator again** (phase J, step 6): each view is
  run again with Lean answering, and each answer compared with the
  record's. So the audit of a reading back is the same three questions,
  put a second time.
- **The kernel is callable on a term**: `Lean.Kernel.check`,
  `Lean.Kernel.isDefEq` and `Lean.Kernel.whnf` take an environment, a
  local context and expressions, and return an `Except`; they are pure.
  Seen in v4.35.0's `Lean/Environment.lean`; the other supported
  toolchains were not looked at.

### The design: a closed witness, checked four ways

When the three questions succeed today, every hole of the denotation has
been assigned, by the elaborator or, in `agrees`, by unifying with the
part. Instantiate them. The result is a closed term `w`: the reading
with all its holes filled. A formula whose `w` still holds a
metavariable is not validated.

Of `w`, four checks, and nothing else, give the verdict "this reading
denotes the part":

1. **`w` refines the skeleton** of the reading (`Skeleton.refines`).
   Pure; it runs today.
2. **`w` type-checks at the part's type**: `Kernel.check` gives its type,
   and `Kernel.isDefEq` that type with the part's.
3. **Each instance hole holds the instance Lean resolves**: for a hole
   the skeleton marks as an instance argument, `synthInstance?` at its
   class, compared with what `w` has there.
4. **`w` is the part, with reducible definitions and instances
   unfolded.** On closed terms nothing is assigned, so `approxDefEq`
   goes, and the question is a conversion check.

`Denote.run` is then a search. If it proposes a wrong `w`, a check
fails; it cannot make a verdict true. The same holds of `wellTyped`'s
`Meta.check` and of the unifier: they leave the trusted base of the
positive claim.

```lean
/-- What stays of the elaborator. -/
structure Oracle where
  /-- the instance Lean resolves at a class -/
  synthInstance : LocalContext → Expr → Option Expr
  /-- equal, with reducible definitions and instances unfolded; of closed terms -/
  defEqRI : LocalContext → Expr → Expr → Bool
  /-- no assignment of a skeleton's holes type-checks -/
  untypable : LocalContext → Expr → Expr → Bool

/-- The reading whose skeleton is `skel` denotes `part`, by the witness `w`. -/
def checkWitness (o : Oracle) (env : Environment) (lctx : LocalContext)
    (skel w part ty : Expr) : Bool :=
  !w.hasMVar
  && Skeleton.refines coe skel w
  && (match Kernel.check env lctx w with
      | .ok t => (Kernel.isDefEq env lctx t ty).toOption == some true
      | .error _ => false)
  && instancesCanonical o lctx skel w
  && o.defEqRI lctx w part
```

A sketch: the names and the arguments are to be settled in step 2.

### Reading back, step by step

Of one formula, say the part `a + b ≤ c` over `ℕ`, printed as
`a + b \le c`.

At the build, with Lean:

1. **Print.** The notation prints the part as TeX. Not trusted: the rest
   checks it.
2. **Parse.** The TeX is tokenized and parsed in the notation's grammar,
   which gives every reading, a tree such as `le[add[a, b], c]`. Proved:
   the readings are exactly the grammar's derivations
   (`readBack_complete`).
3. **The sorts.** Readings whose sorts do not fit are dropped, such as
   `add[a, le[b, c]]`. Proved.
4. **The skeleton.** Pure: the reading as a term with a hole at each
   implicit argument, instance and universe level.
5. **A witness is proposed.** The elaborator fills the holes
   (`Denote.run`, as now) and the result is instantiated to `w`. Not
   trusted.
6. **The witness is checked**: `checkWitness`.
7. **Rivals are ruled out.** If the sorts left another reading, the
   elaborator is asked to fill it, and must fail (`untypable`).
8. **The verdict is recorded**, with the TeX, the reading, the skeleton
   and `w`. The bundle holds the first three and the denotation today.

At the check, without Lean:

9. **Text is compared.** `imprimatur check` finds the paper's TeX to be
   the TeX the bundle records as validated. Unchanged, and proved
   (`checkDoc_sound`).

At the audit:

10. **The witness is checked again**, from the bundle: the TeX parsed,
    the skeleton built, and `checkWitness` at the recorded `w`. The
    elaborator proposes nothing here.

### What stays trusted

| Of | Rests on |
|---|---|
| the readings, the sorts (2, 3) | theorems |
| the skeleton, the refinement (4, 6) | pure code, run again by the audit; no theorem yet |
| typing (6) | the kernel |
| instances (6) | instance resolution: that it returns the instance a reader means, a convention and not a matter of soundness |
| equality (6) | `isDefEq`, reducible and instances, of closed terms; later a normaliser and the kernel (step 7) |
| no other reading (7) | the elaborator's search, where the sorts do not decide |
| text compared (9) | a theorem |

**Uniqueness is the part that cannot be certified.** "Exactly one
reading is well typed" says of the others that no assignment of their
holes type-checks, and a search that fails proves nothing. Two things
bound it. It fails safe for truth: if a rival is wrongly refused, the
formula is ambiguous, but the reading checked still denotes the part.
And it is rare where the sorts do their work: the paper's record
(imprimatur-paper at `cd6b001`) holds 1,141 distinct `denote` questions
against 1,129 `agrees`, so for all but about a dozen formulas the sorts
leave one reading. That is a count of distinct recorded questions, not a
measurement per formula; step 1 makes the measurement.

So the claim of a validated formula comes in two parts, and the paper
should state them apart: the part is a reading of the text (checked, by
the table above), and it is the only one (by the sorts, or else by the
elaborator, with the number of formulas where it was the elaborator).

**What this phase does not touch.** The other questions of a view
(`print`, `instantiate`, `type`, `holes`, `module`, `doc` and the rest)
are asked and audited as now. Step 1 sorts them; narrowing them is not
planned here. Nor is elaboration made a theorem: nothing proves that
`w` is the term a reader takes the text for, beyond the refinement of
the skeleton.

### The trusted code, shown

`checkWitness` is pure, because the kernel's entry points are, so it is a
definition the paper can print as clauses, as it prints the verifier's.
The three oracles are one line of `MetaM` each and are shown as Lean
beside it. The reader then sees what is asked of the kernel (this term,
in this context, at this type) and the whole of what is asked of the
elaborator.

- The block is rendered from the environment the extractor is built
  from, so it is the code that ran; under a `\leancheck` a change to the
  module makes `check` report drift until the prose beside it is read
  again.
- In the model, `Validator.denotes` becomes this definition with the
  oracle its parameter, so the theorem's hypothesis and the code shown
  are one object.
- `Skeleton.refines` is about 500 lines with the skeleton's build: too
  long to show. It is named and given by its specification, and is
  trusted code until it has a theorem.
- The kernel is C++ and is not shown.
- The extractor prints its own trusted checks. The audit runs them again
  from the bundle; the paper should say that this is what stands behind
  the exhibit.

### Steps

1. **Sort the questions, and measure.** In `Prog.Op`, tell the questions
   a verdict depends on from the bookkeeping, in the type. No change of
   behaviour. Measure per formula: the readings after the sorts, and the
   formulas where the elaborator ruled a rival out.
2. **Close the witness.** After `agrees`, instantiate; refuse a formula
   whose witness holds a metavariable; record `w`. Measure how many
   formulas of the paper and the fixtures have no closed witness. The
   nodes that denote no term in particular (a λ over a pattern, a
   `case`: `Ctx.gaps`) are filled from the part as now, and stay
   counted.
3. **The checks, beside the old answers.** Add `checkWitness` and its
   three oracles as questions. For one release keep `typed` and
   `agrees` as well, and report every formula on which the two
   disagree, over the paper and every fixture.
4. **The verdict by the checks.** When step 3 reports none, or each
   disagreement is understood, the verdict is `checkWitness`'s, and
   `typed` and `agrees` go.
5. **The model.** `Validator.denotes` and `Validator.typed` are defined
   over the oracle; the theorems of reading back are restated with the
   oracle as their parameter; what links `Oracle.ask` to the model is a
   statement and not prose.
6. **The audit.** Of the reading-back judgements the audit runs
   `checkWitness` from the bundle and does not ask `denote`. The other
   questions are asked again as in phase J.
7. **The equality, without the elaborator** (only if step 3's numbers
   allow). A pure normaliser that unfolds reducible constants and
   instances, and syntactic comparison of the normal forms, with
   `Kernel.isDefEq` of each term with its normal form. Soundness is then
   the kernel's, and "nothing but reducible unfolding" holds by
   construction; the paper can define "agrees" itself. It will be less
   complete than `isDefEq`: measure before committing to it.
8. **The paper.** The exhibit of `checkWitness`; the claim in its two
   parts; the trusted base as a short list.

### Risks

- **The kernel and `Meta.check` differ.** A term the elaborator accepts
  can fail in the kernel, on universe levels or where reducibility
  matters. Step 3 shows whether it happens.
- **A local context for the kernel.** The part sits under binders the
  extractor has opened as free variables; `Kernel.check` needs them in
  the `LocalContext` it is given. `Oracle.withScope` builds the same
  scope for `MetaM`; that it serves the kernel is to be tried.
- **The other toolchains.** The extractor supports four. The kernel's
  entry points were seen in v4.35.0 only.
- **Time.** A kernel check per formula. The paper builds in 11 s, 1,238
  formulas.
- **The schema.** Recording `w` and dropping two kinds of judgement
  changes the bundle, the goldens, and what every `\leancheck` of the
  paper attests: all drift, and are read again and accepted by key.
- **Step 7 may refuse what agrees today**: literals and `OfNat`, the
  eta of structures, projections of instances, unification hints.

### Decisions needed

1. **Whether to build it**, and whether steps 1 and 2 alone first: they
   are small and say whether every formula has a closed witness.
2. **The audit's change (step 6)** alters what `imprimatur audit` does,
   which the working rules reserve.
3. **Whether a formula with a rival the elaborator refused is validated
   as now**, or validated with a mark the paper can show.
4. **Step 7**, after step 3's measurements.
5. **A second kernel.** With step 6 the reading-back audit needs a
   kernel and no elaborator, so Lean4Lean's could stand in for it or
   beside it. Not planned here; its state and its fit with v4.35.0 were
   not looked at.

### As built

#### Step 1: the questions sorted, and the measurement (2026-12-23)

- **The roles.** `Prog.Op.Role` (`extract/Imprimatur/Prog.lean`) and
  `Op.role` give each of the 52 questions one of five roles:
  - `reading`, 4: `denote`, `wellTyped`, `agrees`, `openHoles`, what a
    formula's verdict is decided from. `openHoles` is the fourth: whether
    the text leaves holes open is judged before `agrees` may fill them,
    and the decision reads it.
  - `lean`, 21: every other question of Lean or the development
    (`instantiate`, `inferType`, `defEqR`, `print`, the matchers, a
    constant's module, docstring and equations, and the rest).
  - `scope`, 3: a local variable's name, type and binder.
  - `cell`, 10: the renderer's own state.
  - `host`, 14: the logs, the clocks, the settings, and `litEq`, which
    compares syntax.
- **Tied to the record.** `Replay.asked_isSome`: the record holds an
  answer to a question exactly when its role is `reading` or `lean`
  (`Op.Role.recorded`). By cases; so a question added later must be given
  a role that agrees with whether it is written down.
- **No change of behaviour.** Nothing reads a role yet. The extractor's
  tests (348) and the model's pass on v4.35.0; the goldens are unchanged.
  The other toolchains were not run.
- **The measurement needed no code.** The validation log
  (`imprimatur check --log`) already holds, for each formula, its
  readings after the grammar and the sorts and which of them are well
  typed. On the paper (imprimatur-paper at `a9a3069`, this repository at
  `f9a0ea5`), 1,236 formulas:

  | readings | well typed | verdict | formulas |
  |---|---|---|---|
  | 1 | 1 | validated | 1,222 |
  | 2 | 1 | validated | 7 |
  | 2 | 2 | ambiguous | 5 |
  | 1 | 0 | misread | 2 |

  So of 1,229 validated formulas, 7 have a rival reading that the
  elaborator, and not the sorts, refused (`untypable`, in the design
  above): two in `SpliceModel.Reads` (rules), two in "The text and its
  atoms", and one each in "Printing prose", "Printing rules" and "The
  production of a rule" (clauses). For the other 1,222 the proved parser
  and sorts leave one reading, and the elaborator is asked only whether
  that one denotes the part. The estimate above ("about a dozen") counted
  the 12 formulas with two readings; 5 of them are not validated at all.
- **Found on the way.** The 7 formulas that are not validated are in two
  blocks of the paper's appendix: 5 ambiguous in `Imprimatur.World`
  (`grammar|display`), where a variable named `Stmt` prints as the
  constant `Stmt` does, and 2 misread in "The prose layout" (`clauses`).
  `check` reports no warning for them, because the appendix is inside
  `\iffull` and the switch is off in the file as checked: the items are
  not live. A build of the full version typesets them. Whether `check`
  is ever run with the switch on was not looked into.
- **`scripts/test-all.sh --only extract` fails on this machine without
  `--toolchain`**: `env[@]: unbound variable` at line 34, an empty array
  under `set -u` in the system's bash 3.2. With `--toolchain v4.35.0` it
  runs. Not changed.
