# Changelog

All notable changes to imprimatur are recorded here, newest first, in the
form of [Keep a Changelog](https://keepachangelog.com/en/1.1.0/). Versions
follow [semantic versioning](https://semver.org/) as DESIGN §13 reads it:
before 1.0, a minor release may break compatibility and a patch release may
not. A release is a section `## [X.Y.Z] - date`, opening with an *Upgrading*
paragraph when a change is breaking and with the toolchain range it
supports; the GitHub release of the tag `vX.Y.Z` carries the section as its
notes ([docs/releasing.md](docs/releasing.md)). Versions 0.1 to 0.4 (DESIGN
§17) were milestones merged without tags; their changes are part of the
first release.

## Unreleased

<!-- Entries are written in changes/, one file to a pull request (changes/README.md). -->

## [0.5.1] - 2026-12-29

A patch release: newer Lean toolchains join the supported range.

*Upgrading:* nothing to do on the toolchain you have. A paper that moves to
Lean v4.36 or v4.37 may see `check` report drift: the first entry says why,
and what to do.

Toolchains: v4.28.0-rc1 to v4.37.1

- **Lean v4.36 and v4.37 are supported**, up to v4.37.1 (#219). CI tests
  v4.37.1. A newer Lean can elaborate the same source to another term, so a
  paper that moves to one of these toolchains may see `check` report drift
  though nothing in it has changed: re-read those statements, then run
  `imprimatur accept`. Hashes on the toolchains supported before are
  unchanged. The axioms listed for a result can change too, since Lean's own
  proofs do.

- **Fixed: `examples/riemann` failed its own `check`.** Six formulas with π in
  them did not read back: the notation module wrote the complex π by a
  `synonym` rule, which hid the cast at every level, so that `2 · π · i` was
  read as a cast of the real `2 · π`. The rule is gone, and the cast is shown,
  `(π : ℂ)`, where a formula needs it.

## [0.5.0] - 2026-12-27

The first tagged release. It holds every change since the repository began,
newest first.

*Upgrading:* there is no earlier release to upgrade from. A paper that
pinned a commit of `main` should read the entries marked *Upgrading* below:
the record is now called the transcript (#210), and `imprimatur-splice` is
removed, with one bundle file in place of two (#211).

Toolchains: v4.28.0-rc1 to v4.35.0

- **Fixed: `imprimatur toolchain install` built the extractor from nothing
  each time.** Since the shared modules became a package (#189), clearing
  an install's old sources also removed its two build directories, so every
  install was a full build, half a minute to some minutes, where it should
  have been incremental. The build directories now stay: an install whose
  sources have not changed takes a fraction of a second.

- **The record is the transcript** (#210). What a bundle keeps of Lean's
  answers, each question the extractor asked with the answer, is called
  the transcript throughout: "record" could be any structure. *Upgrading:*
  a paper that names these in its notation module or cites them must follow.
  - In the model: `Model.Record` is `Model.Transcript` (and its file
    `Model/Transcript.lean`), `recordIn` is `transcriptIn`, `recordOf` is
    `transcriptOf`, `Validator.ofRecord` and `Notation.ofRecord` are
    `ofTranscript`, and `viewOk_agrees_recordOf` is
    `viewOk_agrees_transcriptOf`.
  - In the audit: `Audit.record`, `RecordReport` and `runRecord` are
    `Audit.transcript`, `TranscriptReport` and `runTranscript`, and the
    report's line reads `audit: the transcript: ...`.
  - Messages: `no judgement in the transcript for ...` for `no judgement
    on record for ...`, and likewise elsewhere.
  - Docstrings and the docs say "the transcript" for the noun. The verb
    stays (the extractor records an answer), as do a formula's record in
    the bundle and the extractor's `Imprimatur.Record`, which interns the
    terms those records hold.
- **One bundle file** (#211). *Upgrading:* `imprimatur-splice` is removed;
  write `imprimatur` in its place, with the same arguments. Nothing writes
  `.imprimatur/replay.json`; give `.imprimatur/bundle.json` where a script
  named it, or nothing at all.
  - `imprimatur build`, `check`, `accept` and `show` export the bundle with
    its transcript of Lean's answers and its environment, as `imprimatur
    replay` did to a second file. `.imprimatur/bundle.json` is now the
    bundle `audit`, `replay` and `imprimatur-verify` read. It is three to
    four times the size, and the export takes 11% to 15% longer.
  - `imprimatur replay` exports nothing: it replays the last bundle, or
    the one `--bundle` names, and is for finding what differs.
  - `imprimatur audit` refuses a bundle without its transcript (exit code
    2). Of such a bundle it used to judge the formulas again, skip the
    rest of the audit, and exit clean.
  - `imprimatur-verify` needs no `--bundle`: it takes
    `.imprimatur/bundle.json` under `--root`.
  - `imprimatur certify [--no-build] [--recheck] [--macro NAME]...` runs
    `build`, `check`, `audit` and `imprimatur-verify` in order, stops at
    the first that fails, and gives one verdict; for a release. The
    verifier is found in `model/` beside imprimatur's sources, or by
    `IMPRIMATUR_VERIFY`.
  - The `imprimatur-splice` executable is removed: `imprimatur` runs the
    same commands (`scan`, `apply`, `check`, `strip`, `migrate-slots`,
    `accept`, each on a bundle given), and `imprimatur --help` lists them.
    The Lake package is still `imprimatur-splice`.
- The `informath` packs are generated from mathlib-informath at d088057,
  which has 30 corrections suggested from imprimatur's use of the lexicon
  ([mathlib-informath#1](https://github.com/GrammaticalFramework/mathlib-informath/pull/1)):
  wordings derived from names (`IsSymm` as "is inverse", `IsRefl` as "is a
  identity", `IsAdjMatrix` as "adjoint matrix"), and "an" before a vowel
  throughout; 118 rules change. `scripts/gen-informath-pack.py` takes each
  constant's entry from the lexicon's symbol tables, as its
  `synopsis-data.js` lags them, and the packs' notice names "Aarne Ranta and
  the mathlib-informath contributors", as the lexicon's LICENSE does.
- `examples/informath`: a note stating fourteen of Mathlib's own theorems
  with the `informath` packs. It shows formulas and propositions in words
  that the default packs leave bare, and the note's own rules where the
  packs' screen left a rule out or a rule reads back but says the wrong
  thing (`\det M` without brackets). It runs in the end-to-end tests
  with `E2E_MATHLIB=1`. `imprimatur.sty` maps `ℵ`, `𝕜` and `ᵀ`, which
  Mathlib's types and docstrings print.
- The export is about a third faster on a Mathlib corpus, and the
  `informath` pack no longer slows it: on 559 statements of
  formal-conjectures, 304 s → 197 s, and with `informath` 529 s → 214 s,
  bundles byte-identical. Found with `perf`: module names were rebuilt from
  the environment's header once per constant; the record's table, kept in a
  global reference whose contents Lean's runtime never updates in place,
  was copied whole for each node added (now persistent structures, and
  `Record.Host.modifyTable`); the grammar and the synonyms' template
  readings were computed for every view; a formula's best text was read
  back a second time only to be reported on; and every denotation parsed
  every rule's template to find the coercions.
- `informath` and `informath-words` notation packs, not selected by default:
  rules for Mathlib constants from Aarne Ranta's symbol table for Informath
  (github.com/GrammaticalFramework/mathlib-informath), about 570 formulas
  and 2,200 propositions in words, generated by
  `scripts/gen-informath-pack.py`. When the packs are assembled their rules
  are screened against the project's and the other packs': a constant
  another rule writes for any arguments, an arity not Lean's, a template the
  read-back cannot parse, one with the tokens of a rule kept or a built-in
  form, or one the rules kept already read (`Entry.composes`), is left out
  (docs/notation.md, "Packs"). On 559 statements of formal-conjectures,
  `informath` leaves 26% fewer constants bare, and 9 more of 1,118 views
  not validated, none misread. The table is under the BSD 3-Clause
  License: the generated file carries its notice, conditions and
  disclaimer in its header, and `LICENSES/mathlib-informath.txt`, among
  the root package's `licenseFiles`, has it in full.
- The coercion functions the skeleton's refinement consults are a table
  built once per view (`Skeleton.coercionTable`, `Render.Ctx.coe`). They were
  a `let` under a lambda, which Lean compiles as a function of three
  arguments, so every lookup, at every node of every formula's denotation,
  scanned the notation's rules again with an environment lookup each. On the
  paper's own displays of `Layout` and `SpliceModel` (45 equations each)
  the refinement check took 36 s of a 95 s export; it takes 5 ms now, and
  the export 54 s (the paper's nightly timing of 2026-12-15 raised the alarm).
- The export's run is the replay's (docs/verified-extraction.md, phase H).
  The views the theorem covers are now run by a driver (`Imprimatur.Drive`)
  that interprets each view's computation as syntax (`Imprimatur.Prog`),
  asks Lean only the questions the record lacks (`Imprimatur.Oracle`), and
  returns with the run a certificate, checked by Lean's type checker, that
  it is the pure host's run over the record it grew (`Imprimatur.Runs`:
  sound and stable). The model (`model/`) is restated over these programs,
  and each view the export writes is proved to replay over the export's
  own record (`Model.viewReplays_of_export`), so that `paper_true_of_replays`
  and `block_shows` hold of the export's run without a replay hypothesis.
  Every example's bundle is unchanged; `IMPRIMATUR_DRIVE=0` runs the views
  in Lean's host as before, and `imprimatur-export --drive` compares the two.
  Changes in behaviour: a timing event's spans are measured by the host
  between marks the renderer sets (`Host.mark`); an entry's options
  (`latex_entry … with …`) no longer set `names` in the views the theorem
  covers; the replay passes a `clauses` view its `include` and `exclude`;
  and a problem said once per view (a notation convention, Lean's own text
  for a subterm) is deduplicated where a view's problems are collected, as
  Lean's host did, which the pure host did not inside an isolated
  computation.

- The supported toolchains are enforced (#33, DESIGN §13): the range,
  v4.28.0-rc1 to v4.35.0, is declared once in `ImprimaturBundle.Toolchain`;
  `imprimatur toolchain install` refuses to build an extractor for a
  toolchain outside it, before it copies or builds anything, and
  `imprimatur-export` refuses to run when built with one, each naming the
  range; `IMPRIMATUR_ANY_TOOLCHAIN=1` in the environment lets either try.
  `imprimatur --version` and `imprimatur-export --version` name the range.
- A contributions policy (README, *Contributions*): code contributions are
  likely not useful; issues are welcome, and the more detailed and precise
  they are, the more likely an agent is let work on them. CONTRIBUTING.md,
  AUTHORS and the issue and pull request templates say so too.
- A versioning policy (DESIGN §13): releases are annotated tags `vX.Y.Z` on
  `main`, each a GitHub release whose notes are the version's section of
  this file; before 1.0 a minor release may break compatibility and a patch
  release may not; the compatibility surface is named (the commands and
  configuration, the TeX surface, the notation DSL, the statement hash and
  checksum normalisation, the package names, the bundle schema's major
  version), and renderings are not on it; the first tag is v0.5.0, versions
  0.1 to 0.4 are not tagged after the fact; a toolchain joins the range in
  a patch release and leaves it in a minor one, with no per-toolchain tags.
  `lint/version` (`scripts/check-version.py`) keeps the version fields of
  the five shipped packages, both `Version.lean` and `tex/imprimatur.sty`
  equal, sets them for a release (`--set`), and prints a version's section
  of this file (`--notes`); `.github/workflows/release.yml` turns a pushed
  tag into the GitHub release after checking the tag is on `main` and
  matches the code. The procedure is docs/releasing.md.
- The paper quotes the theorem (imprimatur-paper, phase G): the about paper's
  Lean requires the `model/` package too, and its blocks for the two
  conjectures are generated from `paper_true_of_replays` and `block_shows`.
  For the theorems' dependency cones to be trusted, the last `partial`
  definitions in them are total: `Pat`'s equality and printer and
  `Reading`'s printer are written out in the derived format, to the
  character (the record keys its judgements by that text), `Pat.shape` and
  `TeX.markdown` take fuel, and `Record.term` interns a term by its
  structure, with gas for the types of its holes, instantiating
  metavariables once at the top. Nothing emitted changes. For the paper's
  notation, the notation per view is `SpliceModel.Notations`, `ReadsAs`
  dispatches through `ReadsAsBase` on the view's base, so that the clauses
  view shows it, and the model's binder for what the exporter says of the
  keys is `E`.
- A paper that checks clean against a bundle the record replays is true of
  Lean (`model/Model/Document.lean`, `paper_true_of_replays`): what
  `imprimatur replay` checks of a bundle (`Bundle.Replays`: each view of
  each entry, rendered again over the pure host in the view's context,
  answers the bundle's text and logs no problem where the bundle records
  none) makes the bundle true of the world the record presents
  (`bundle_true`), for the `math`, `prose` and `rules` views of a
  declaration, the `rules` view of a group, and the `clauses` and
  `grammar` views (computed over the record, nothing claimed of their
  reading back), the remaining views (`lean`, the index views, custom
  views) taken as the exporter wrote them; the splicer's `check_sound`
  then gives the document true and Pollack-consistent, and `block_shows`
  says it of one block. The `clauses` and
  `grammar` views run isolated (`Host.isolated`), which changes nothing in
  Lean's host. 388 model theorems on the standard axioms
  (docs/verified-extraction.md, phase F, step 5).
- A formula that prints as nothing, or in which two free variables print
  alike, is not validated: `Render.decide` names the problem
  (`Problem.empty`, `Problem.alike`), where before the first was answered
  without a decision and the second skipped with no problem (a pair
  printing as `\_` not even noted; such a pair is no longer alike, since
  nothing uses the variables). So a view that reports no problem has every
  formula read back, with no side condition: the model's `Readable`
  hypothesis is gone (`accepts_of_clean`, `math_accepts`, `prose_accepts`,
  `rules_accepts`). Goldens and the replay are unchanged.
- A rendering reads back in its view (`bundle/`, `splice/SpliceModel`,
  `model/`): `World.Reads` takes the view, so a bundle is faithful view by
  view, as the extractor validates (`Image.Of.faithful`, `Piece.True`); the
  development's world reads a rendering back when the validator accepts
  what the notation prints of the statement in that view
  (`Development.AcceptsView`, in place of `AcceptsAll`, which asked it of
  every view at once). The model dispatches a view on its parsed base as
  the extractor does (`parseViewSpec`, now in the bundle package):
  `prose|items=list` is a prose view, `rules|include=…` a rules view,
  `math|def=` a math view, and `Development.gather` and `ctors` take the
  view for its options; a view of any other base (`grammar`, `clauses`, a
  custom view) renders as the development's `other` says, and nothing is
  claimed of its reading back. `Development.ofEnv` reads a prose view's
  `items=list` and `unfold` and selects a rules view's constructors as
  `ReplayRun.renderView` does (`rulesCtors`), so `prose_adequate`,
  `rules_adequate`, `prose_accepts` and `rules_accepts` hold for every
  prose and rules view, where they excluded the options. The notation is
  the view's: a view names a variant of the rules and may print with no
  namespace stripped (`names=full`), so the development's world takes a
  notation per view (`N : View → Notation`), the anatomy is per view
  (`Anatomy.Sound` of a family), and in `model/` the record at a view
  (`Record.view`, `viewCtx`) is the record in the context
  `ReplayRun.renderView` builds for the view, in which `Notation.ofRules R
  V v` prints, `Validator.ofRules R v` reads, and `ofEnv` gathers; the
  adequacy and acceptance theorems hold at that context, `names=full` no
  longer apart. The model's statements are a sum (`Model.Stmt`): a
  declaration, a group of rules or a display, as a key names one
  (`Kind.group`), and the rules view of a group is adequate and accepted as
  an inductive's is. Nothing rendered or reported changes
  (docs/verified-extraction.md, phase F, step 5).
  prose and rules view, where they excluded the options. Nothing rendered
  or reported changes (docs/verified-extraction.md, phase F, step 5).
- Reading a formula back, a coercion rule whose pattern has fixed parts is
  applied as its pattern: a one-element list written as its element
  (`latex_notation List.cons (α := Prog) h List.nil => "#h"`) reads back
  through that rule, the head applied to the element and to the pattern's
  constants, where a coercion was applied as its head applied to the
  element alone (`Imprimatur.Denote`).
- `include=` and `exclude=` on a `clauses` block select a definition's
  equations by the constants of their left-hand sides, so a display can show
  some cases of a definition by cases (`[include=randomized,noInterference]`
  on the meaning of the assumptions), as they select the rules of a `rules`
  figure.
- The formula's grammar reads as the notation's
  (`splice/SpliceModel/GrammarPruning.lean`, `model/`): the validator reads a
  formula in a grammar of its own tokens (`Validate.formulaGrammar`: the
  notation's productions whose tokens all occur in it, then its atoms,
  compiled afresh), and a formula it accepts reads back as its part in the
  notation's grammar with the atoms too
  (`Validator.accepts_readsPart_unpruned`, `Model.readsPart_unpruned`). The
  proof is a simulation of the reading relation under the renumbering of
  productions and lists that pruning makes (`Reads.prune`), and that the
  two grammars are so related, by induction on the productions compiled
  (`prunes_formulaGrammar`). It asks of the notation's productions that none
  names a variable and that a coercion is one hole, which
  `prunable_notationGrammar` proves of the notation grammar of any rules;
  `Validate.ofRule` builds its production through `ruleProd`, the same
  production as before, so that what its `coercion` flag means is a lemma.
- A view that reports no problem is one the record's validator accepts
  (`model/`, `Model.Clean`, `Model.Accepted`): `math_accepts`,
  `prose_accepts` and `rules_accepts` say that when the extractor's `math`,
  `prose` or `rules` view of a declaration answers over the pure host with
  no problem logged, every part the model's development says the view shows
  is accepted by the validator read off the record as the text the model's
  notation prints, and the sentence or rules are plain: the three clauses of
  the splicer's `AcceptsAll`, for the view run (the parts' texts having
  tokens and no two free variables printing alike; `names=full`,
  `items=list` and `unfold` apart). For this the renderer's host gains
  `framed`, which runs a computation as one that keeps the problems (in
  Lean the computation itself; in the pure host, the problems after it are
  those before, then what it added), around the rendering of a formula and
  its reading back; `Render.checked` carries a text's atoms as data, not as
  a cell. Nothing rendered or reported changes (docs/verified-extraction.md,
  phase F, step 4). 332 model theorems on the standard axioms.
- The report on a formula read back is four functions (`Render.report`,
  `reportDebug`, `pushDecision`, `reportRest`, with the log's event
  `logFormula`), and the replay host interns terms on the world alone
  (`Replay.WorldM`, `onWorld`), so that the model can say what keeps the
  problems a view reports: `Model.Frame` proves every operation of the
  pure host keeps them (`Keeps`), the decision's push adds one (`Grows`),
  and `report_grows`: for a text with tokens, when `Render.decide` names a
  problem, the report logs one more problem than there were. Nothing
  rendered or reported changes (docs/verified-extraction.md, phase F,
  step 4).
- Reading a formula back is data first, then a decision: `Render.readFormula`
  gathers what was read (`Render.Read`: the text, its atoms, the grammar and
  sort it was read in, the parser's readings and flags, each reading judged
  well typed, agreeing, with gaps or open holes, and whether two free
  variables print alike), `Render.decide` is a pure function of it
  (`Decision`: the verdict, the problem if any, the agreement), and
  `Render.report` says the problem, logs, records and checks the categories
  as before; the retry over the levels of explicitness is a function
  (`Render.checked`), and `renderTop` returns the text with what was read.
  Nothing rendered or reported changes. The model reads the splicer's
  validator off this (`model/`, `Validator.ofRecord`: a part's grammar,
  sort and judgements are its reading's) and proves the decision sound
  (`accepts_of_decide`): when the decision on a part's printing finds no
  problem and no two free variables print alike, the model's validator
  accepts the text as the part. The model's validator reads a part's
  formula in a grammar of the part (`Validator.grammar`, the notation's
  productions and the part's atoms) in place of one grammar for all; the
  pure host's `withLocal` and `withRenamed` have no early return
  (docs/verified-extraction.md, phase F, step 4). 139 model theorems on
  the standard axioms.
- The model of the extractor (`model/`, not shipped) reads the splicer's
  model's development and notation off the extractor's own functions run
  over the pure host (`Model.Record`: `Development.ofEnv`, with the parts a
  view shows as `proseParts`, `mathPartsWith` and `rulesParts` run from the
  record's own world, and `Notation.ofRules`, with a part printed as
  `printPart` run the same way), and proves the extractor adequate to it
  (`Model.Adequacy`): whatever the `math`, `prose` or `rules` view of a
  declaration answers, run over the pure host from any state, is the
  model's rendering of that declaration in that view (`math_adequate`,
  `prose_adequate`, `rules_adequate`), for a `math` view without
  `names=full`, a `prose` view without `items=list` or `unfold`, and a
  `rules` view whose names are all constructors. The proofs rest on the
  standard axioms (`lint/axioms` now runs on the model too). For this, the
  rules figure gathers its items before printing (`rulesParts`), the math
  view's options are read by its gatherer (`mathPartsWith`), and `unfold`
  is applied inside the gatherers rather than before the view. Nothing
  rendered changes (docs/verified-extraction.md, phase F, step 4).
- The host that answers from the record (`Imprimatur.Replay`) is pure:
  `ReaderT Env (ExceptT String (StateM State))`, with no `IO`, so that
  running it is a function of the record (`Replay.run`). Its state is a
  world (the locals, the fresh names, the holes' types, the table) and
  logs (the rules used, the problems, a formula's atoms, the records, the
  index's events), and the host has one operation more, `isolated`: a
  computation run in the record's own world from empty logs, its logs
  appended after. A part's printing and a view's gathering run isolated,
  so that in the pure host each is a function of the record and its
  argument alone; in Lean's host `isolated` is the computation itself. The
  renderer's cells are typed (`atomsCell`, `openedCell`), slots of the
  logs in the pure host. `imprimatur replay` runs over this host; nothing
  rendered changes (docs/verified-extraction.md, phase F, step 4).
- The `math`, `prose` and `rules` views say what a statement shows as parts
  first, then print each (`Views.Part`: a term over the binders the view
  had opened, which printing opens again, with the conventions' renderings
  of its variables), as the splicer's model has them. Two things the views
  print change with it: the witness of *there is x such that* in a prose
  conclusion is a part, read back like the rest (it was the variable's
  name alone); and a definition shown in prose is what the math view says
  of it (`Layout.Prose` has the definition's kind as a second type). The
  math view's hypotheses are read back before its conclusion. The paper's
  text is unchanged; the bundles' records gain the witnesses and reorder
  (docs/verified-extraction.md, phase F, step 4).
- What the `math` view says of a declaration is data of the shared layout
  module (`Layout.Math`: hypotheses over a conclusion, a definition's
  arguments and body, `name : type`, one formula, a rule, equations), set
  out by `Layout.mathLayout`; the extractor's view builds the data and
  calls the layout, as the prose and rules views do. The splicer's model
  gives every view but prose and rules this shape (`Development.math`, the
  notation printing a part as a document, `Anatomy.Math`), and
  `document_pollack_math` says of such a block that it is the math layout
  of the parts the view says and that each part's formula reads back as
  the part (docs/verified-extraction.md, phase F, step 3). Nothing rendered
  changes.
- Every function on the formula path is total: the renderer and its
  mutual block, `normalise`, the telescopes, the readings (`Gather`,
  `Typing`), the pattern matcher, the pattern's structure, the synonym
  templates, the skeleton and its refinement, and the views' recursions
  take fuel (`Gather.maxFuel`, a million steps, more than any term spends),
  with structural recursion on it, in place of `partial`. The public names
  keep their signatures; the fuelled functions carry an `F` suffix where a
  wrapper supplies the fuel. Nothing rendered changes
  (docs/verified-extraction.md, phase F, step 2).
- `imprimatur replay`: the extractor exports the document's bundle with
  every judgement Lean answered recorded (`imprimatur-export
  --judgements`), then renders every entry's views again over a host that
  answers only from that record (`Imprimatur.Replay`, `imprimatur-export
  --replay`), with the development's constants and the notation rules as
  the export had them, and requires each view's text, its verdicts and its
  formula records to come out the same. The views that are Lean's text or
  the document's index, and a project's custom views, are not replayed. On
  the uktax example 61 views are rendered again and none differ: the
  bundle is a function of the development, the rules and the recorded
  judgements, the running form of the adequacy phase F proves
  (docs/verified-extraction.md, decision 5).
- Whether an argument is a proof, which the renderer asks of every argument
  it writes, is read off the term (`Render.proofOracle`: the argument's
  type by `Typing.typeOf`, a proposition by `Gather.isProp?`), with Lean's
  judgement as the fallback; `IMPRIMATUR_GATHER_DEBUG=1` counts the reads
  under `proof` (docs/verified-extraction.md, phase F).
- The modules the extractor and the splicer share are one Lake package,
  `bundle/` (`imprimatur-bundle`: the bundle's type, the views' layouts and
  the reader's grammar), which both shipped packages require by path in
  place of the byte-identical copies they carried (`lint/bundle-copies` goes;
  `lint/no-deps` allows this one dependency, which has none of its own). A
  project that requires `extract` or `splice` from this repository gets the
  bundle package with it. The module names change from `Imprimatur.Bundle`,
  `Imprimatur.Layout` and `Imprimatur.ReadBack` to `ImprimaturBundle.*`
  (the namespaces inside are `Imprimatur.*` as before), since a Lake
  library owns every submodule of its root. External mode's installer copies
  both packages into its cache, side by side, and stamps both; a cache from
  before is rebuilt once. The change is for the model of the extractor
  (docs/verified-extraction.md, phase F), which imports both shipped
  packages and could not while each shipped its own copy.
- The renderer is written over a host (`Render.Host`, `RenderIn m`): what
  rendering asks of Lean is a class of operations, the judgements the
  readings fall back to, the locals it opens, its printer and matcher, the
  elaboration of a reading for validation, the record for the audit, and
  the extractor's logs and clocks, with Lean's instance in the extractor
  (`RenderM` is `RenderIn MetaM`). The context's references become cells
  of the host (`Render.Cell`); the printer and the matcher move from the
  context's fields to the host; the synonym equations are elaborated once
  per notation (`Imprimatur.Synonyms`) and handed to the renderer as data
  (`Render.Ctx.synonyms`), as the grammar categories are. The views are
  written over the same host: a docstring, a definition's equation lemmas,
  a rule's signature, a type as Lean prints it and the like are the host's
  metadata, the notation module's conventions, styles and labels are the
  context's data, and a view's error is the host's `fail`; an equation
  lemma's binders are named over the term's own binders. Nothing rendered
  changes (docs/verified-extraction.md, phase D, the monad).
- The pattern matcher is a function of its host (`MatchHost`): the
  environment's view, how a binder pattern's local is opened, how a
  `case`'s pattern variables are renamed, how a `match` on a variable is
  destructured, and how a literal pattern's term is compared; written over
  any monad, with Lean's host (`leanMatchHost`) in the extractor. A
  constant's explicit arguments are read off the environment's view
  (docs/verified-extraction.md, phase D, the monad).
- The renderer's context carries what the rendering asks of Lean: the
  environment's view, the coercion functions, Lean's printer (for a
  subterm nothing renders and a tooltip's type) and Lean's matcher (for a
  `case`), as fields (`Render.Ctx.env`, `coe`; `printer` and `matcher`,
  since moved to the host); the
  readings of types and propositions consult the view, with the scope's
  variables, rather than Lean's state. A category's type unfolds by the
  view's `whnfR`. Nothing rendered changes (docs/verified-extraction.md,
  phase D, last part).
- The renderer keeps its own scope: the binders it has opened, each
  variable's name and type as data (`Render.Ctx.scope`), from which it
  reads what it needs of a variable; Lean's local context is opened
  alongside for validation's judgements and Lean's printer. A rule's
  pattern binders and a `case`'s pattern variables enter the scope through
  the matcher's opener (`Opener`). `IMPRIMATUR_GATHER_DEBUG=1` counts the
  reads under `scope` (docs/verified-extraction.md, phase D, second part).
- The formula as the notation reads it (`Render.normalise`) is computed
  over the term's own bound variables, a function of the term with the
  readings and Lean's judgement for what they leave undecided, and
  `imprimatur audit` computes it again for every recorded formula and
  requires the recorded term (docs/verified-extraction.md, phase E, second
  part).
- A reading's skeleton: the term it denotes before Lean elaborates it, a
  hole at every position the text does not write, computed as a pure
  function of the reading, the rules and the atoms (`Imprimatur.Skeleton`,
  every choice the elaborator could make). The denotation refines one of
  them: holes filled, a coercion inserted where a type did not fit, a value
  wrapped as a function from a proof. The bundle records the skeleton the
  denotation refines (`skeleton`, per formula) and `imprimatur audit`
  checks the refinement again (docs/verified-extraction.md, phase E, first
  part).
- The renderer reads what it needs of a term's type off the term
  (`Imprimatur.Typing`): the sort of a subterm for the grammar's holes, a
  chain's operands' types, the target of a cast it shows, a projection's
  type, with reducible definitions unfolded by the environment's view
  under fuel; and a rule's literal pattern matches the same term, not one
  definitionally equal. Lean's `inferType` and `isDefEq` are asked only
  where the reading is undecided. `IMPRIMATUR_GATHER_DEBUG=1` compares
  every reading with Lean's and counts them by kind
  (`Imprimatur.ReadCheck`). Nothing rendered changes
  (docs/verified-extraction.md, phase D, first part).
- What a view shows of a statement is gathered by a function of the term
  (`Imprimatur.Gather`): the binders sorted into
  variables, hypotheses and instance binders, the conclusion's shape, a
  constructor's premises, a structure's fields' types. Whether a binder's
  type is a proposition is decided from the syntax where the head's type
  says, and left to Lean where only unfolding would tell;
  `IMPRIMATUR_GATHER_DEBUG=1` compares each decision with Lean's and
  counts them. Nothing rendered changes (docs/verified-extraction.md,
  phase C).
- The bundle records what Lean judged of each formula read back, as terms
  of a table it carries (`terms`): the term the formula was rendered from,
  that term as the notation reads it, the one well-typed reading's
  denotation, and whether the two are definitionally equal, with the
  variables in scope and the holes left open; and each entry's statement
  as a term (`stmt`, `levels`). `imprimatur audit` loads the development
  and asks Lean again, for the last bundle, reporting what disagrees; the
  end-to-end tests audit every example (DESIGN §8, §18.4,
  docs/verified-extraction.md, phase B). Golden bundles grow by their
  tables.
- A cast the notation hides is shown, as Lean's own `(x : τ)`, where hiding
  it would make a formula's text denote another term than the formula
  (`n = m` for `(↑n : ℝ) = ↑m`), and an `∃` or `λ` binder's type where the
  text leaves it open; the casts of numerals only where the others do not
  suffice. The least explicit text that denotes the formula is printed
  and read back. A reading agrees with the formula by definitional
  equality alone, with reducible definitions and instances unfolded, the
  instances the text leaves open given Lean's default instances; the
  comparison of skeletons is gone. A λ over a pattern or a case analysis
  that unifies with nothing is reported as not validated rather than
  misread. The validation log records the level of explicitness
  (`explicit`) (docs/verified-extraction.md, phase A).
- `prose|items=list` sets a conclusion's conjuncts as a `LeanItems` list,
  one under another, with the labels the sentence would number them by;
  the sentence is read back and validated as before (docs/prose-items.md).
- In a grammar, a constructor's argument that is a list of a category is
  written as the category's elements with dots, `name[rd_1, …, rd_n]`,
  read back as one leaf; `latex_style grammar_lists := overline` writes
  `\overline{rd}`, and `names` the binder's name as before.
- A paper's Lean can quote the validator's objects (docs/quoting.md):
  `imprimatur_production% C`, `imprimatur_productions% NS`,
  `imprimatur_builtins%`, `imprimatur_tex% STMT` and `imprimatur_atoms%
  STMT` elaborate to the production of a rule, a namespace's rules'
  productions, the built-in forms, and a conclusion's TeX and atoms; the
  validator's recipe is in the shared module as `atomProd`, `present` and
  `formulaGrammar`; `Sym`, `Prod` and `Grammar` are decidably equal, and
  `leanSorts` computes by `decide`; a constant a notation file defines has
  its source there and a row in the index with the project's.
- `grammar` and `grammar|display` take `include=` and `exclude=`, by a
  constructor's or a field's last name, as `rules` does; the core pack
  writes `xs[i]?` and `xs[i]` as `xs[i]`; `STerm.arrow`'s binders carry
  subscripts; a tooltip's type says the paper's word alone when it is
  Lean's name.
- Under the `tooltips` option a constant's symbols are one annotation,
  pdfcomment's tooltip widget with a GoTo action to the index's row, and
  no link beside it: Acrobat gives a link the mouse whichever annotation
  is on top, so the tooltips of constants never showed there (spike S3's
  addendum). The widget comes before the symbols, so a subscript stays
  attached to them, where the link's end had detached it (`∫_{(0,∞)}`,
  `f_P^0`, a display sum's limits); without the option the link is as
  before, with that defect still (#173).
- `tex/imprimatur.sty.ltxml`: a LaTeXML binding, so that a paper converts
  to HTML as arXiv converts submissions: the `lean` view's names link to
  the index's rows with the type as their tooltip, and a formula's symbols
  carry their links as MathML attributes, which Firefox shows and Chrome
  does not (docs/spikes/S4-latexml.md). A hover on a symbol in a formula
  waits on LaTeXML's schema and on the browsers. Two runs, as LaTeX: the
  index's types pass through `paper.leantypes`, which is ignored by git.
- A variable's type where the reader meets it (#168, docs/variable-types.md).
  The extractor wraps a variable's name in `\LeanVar{type}{name}`, the type
  as Lean prints it, wherever it writes one: free variables, binders, the
  folded lists of binders, pattern binders, the metavariables of rules
  figures, and the prose view's *Let* and *there is*. `imprimatur.sty`
  shows the type as a tooltip under the `tooltips` option and sets the
  name alone otherwise; the readback drops the wrapper. `latex_style
  variable_types := off` writes the names alone, and so does `links := off`.
  A grammar's category letter, on the left of `::=` and in a display's
  header, carries its type the same way.
  A type the notation writes as one word is named by that word in a
  tooltip's text, with Lean's name in brackets (`Context (Ctx)`), on
  variables and in the index's rows alike.
- A notation pack's symbols link to the index of notation, and show their
  type as a tooltip, when an index of the document lists the packs
  (`vocabulary|…|packs=true`); the examples' indexes do, and every example
  paper asks for the `tooltips` option, after hyperref where it gives it
  options.
- `imprimatur build` warns of two notation rules that print alike at
  compatible sorts, neither a synonym (#99; docs/notation-types.md,
  property 4): the same tokens with holes at the same places, and the
  result's sort and each hole's compatible under the sort algebra, so
  every formula either prints is ambiguous. Once per export, over the
  project's rules and the packs' (`Validate.alikeRules`).
- The laws of the sort algebra, proved (#160, docs/notation-types.md,
  property 3): `SpliceModel.Sorts` proves of `STerm` that a sort cut at a
  depth is below the sort and no deeper than asked, that a sort within its
  depth is its own cut, and that compatibility is monotone under the
  order, so a sort compatible with another stays so when either is cut.
  `extract/test/ExtractTest/SortLaws.lean` keeps testing what passes
  through text: that a sort parses back, and the laws of `bind` and
  `expected`.
- Each rule that fires is checked against what it says of itself when
  `IMPRIMATUR_CHECK_SIGNATURES` is set (#160, docs/notation-types.md,
  properties 1 and 2): its signature holds of the match, and its fillers
  and result are of the sorts the parser will read them at. What fails is
  a warning of `imprimatur build`. Nothing fails on the examples (330 rule
  firings on `semantics`), so the check is a measurement for now.
- One signature per notation rule (#160, docs/notation-types.md). A rule's
  pattern is elaborated once (`Pat.withSignature`); the sorts the validator
  reads it at are read off that signature, and the index of notation and
  the tooltips show it, for a binder's rule too (`∃ x, p` has
  `{α : Sort u} → (α → Prop) → Prop`, so its links are keyed `Exists/hash`).
  A pack rule's sorts come from Lean's type of its constant where the pack
  leaves them unknown, and `imprimatur build` warns of a stated sort that
  Lean's type contradicts. Renderings and validation are unchanged.
- A constant's type where the reader meets it (#157, docs/constant-types.md).
  The index of notation (the `vocabulary` view) gains a column with each
  constant's type as Lean prints it (`types=false` leaves it out), and each
  constant's first row is a target: the extractor wraps a notation's own
  symbols in `\LeanRef{constant}{…}`, and `imprimatur.sty` links them, with
  `\LeanConst` in the `lean` view and `\LeanMathConst`, to the row when
  hyperref is loaded and the row exists. `\usepackage[tooltips]{imprimatur}`
  also shows the type when the pointer rests on them, in Acrobat and the
  poppler viewers (not the browsers' built-in viewers; spike S3). The
  reader's tokenizer drops the wrappers, so nothing read back changes.
  `latex_style links := off` writes the symbols alone. The wrapper is new
  spliced content: `check` reports every block with notation as stale once.
  The table with the types is the `LeanVocabulary` environment, with the
  columns `\LeanVocabularyColumns` for a document to renew; in the table a
  constant's name breaks after its dots. A symbol that a hole's subscript
  or superscript follows (`\mathsf{flagged}_{#A}`) is wrapped before it. A
  notation that is more than its constant applied to variables shows its
  own signature, in the index and as its tooltip (`\LeanRuleType`), its
  links keyed `constant/hash`.
- In the `grammar` and `grammar|display` views of a structure, a field's
  type names the structure's earlier fields plainly: `plan : Fin self.n →
  Row` is set as `plan : ℕ_{<n} → Row`, where it was set with the notation
  of `n` applied to the instance (`n_{self}`, or `n_s` under a category).
- The `clauses` view states a definition's type on request: with `types`
  on the block (`[types]`, or `[types=f,g]` for some of a display's
  definitions), a row `f(x, y) ∈ T` precedes the definition's equations,
  with the binders' types as its text, `for x ∈ A, y ∈ B`.
- `validate = "error"` in `imprimatur.toml` makes a rendering that does not
  read back as its statement an error of `check`, not a warning; the
  semantics and riemann examples, whose PDFs the site serves, set it, so a
  misread fails their builds. A binder rule whose template shows the bound
  variable twice (`#s \ne -2(#n + 1) \text{ for every } #n`) was read with
  its parts misassigned, so the clause misread in prose; the two readings
  of a repeated variable are now one, or `?` when they differ.
- Under the `url` profile, a dependency's declarations link into their own
  repository: the bundle records a declaration's Lake package, and the
  splicer takes the package's link template from the Lean project's
  `lake-manifest.json` (a package on GitHub needs no configuration) or from
  the profile's `packages` table (`mathlib = "…/{rev}/{path}#L{line}"`).
  The index views' rows name the package, and `srcbase=` carries one base
  per package. Until now a Mathlib definition's link pointed into the host
  project's directory.
- The riemann example's note is self-contained: a section of preliminaries
  pulls the definitions behind the five claims in from Mathlib, as their
  equations (`[def]`), from the bottom up: Jacobi's theta function, the
  theta kernels, the Mellin transform, `Γ`, the Hurwitz zeta functions and
  then `riemannZeta`; the `L`-functions and primitivity; with the lemmas
  that characterise Mathlib's irreducible definitions shown as facts. `imprimatur.sty` maps `∫`, `√` and `⧸`, which
  Mathlib's docstrings use, for pdfLaTeX.
- The denotation of a reading puts off a fit that a sibling may decide
  (DESIGN §18.4): an operand of known type where the type expected is
  still open (`"and" :: y`, where `y` fixes the element type and `"and"`
  then goes through the rule that hides `Tok.kw`), and a bound variable
  at a use where a hidden constructor could take it to the type expected
  (`stmt(k) = S` for `W.stmt k = some S`, with `S` a statement by its next
  use); a variable so used at several types takes the one at which its
  other uses fit. The holes of an operator whose class has a default
  instance are brought to one type as that instance has it (`a ++ b`, as
  Lean's `binop%` does), so `xs ++ [".}"]` reads with the literal's
  element coerced. The about paper, whose notation hides `Option.some`
  and the token constructors, had 47 formulas reported for these; it now
  checks clean.
- `imprimatur build --log` (and `check`, `accept`, `show`) writes what
  translation validation made of each formula to
  `.imprimatur/validation.jsonl`: one JSON line each, with its key, view
  and TeX, the readings the parser found, the well-typed ones and what they
  denote, the term it was rendered from (and the term as the notation reads
  it, when that differs), the verdict (`validated`, `misread`, `ambiguous`,
  `not validated` or `skipped`) with its reason, and the time it took; the
  run ends with the counts. Until now a validated formula left no trace,
  and the one per-formula log was on the extractor's stderr, which the
  splicer does not show.
- Translation validation compares Lean terms (#144). A reading of a
  formula's TeX now *denotes* a term (`Imprimatur.Denote`): each rule's
  pattern instantiated at its children, metavariables where the notation
  writes nothing, Lean's coercions where types require them. A formula is
  faithful when exactly one of its readings is well typed at the formula's
  type and that reading denotes the formula, up to reducible unfolding and
  what the notation declares invisible (synonyms, coercions, instance
  binders, proofs). The renderer's description of its own output
  (`Render.Expect`, the `⁇` wildcard, `Reading.matches`) is gone, and with
  it #41: `∀`, `match`, chains, folded binders and synonyms are checked
  like everything else. A reading the type checker rejects no longer counts
  as an ambiguity (`|S\,n|` as a set's cardinality when `S\,n` is a
  finset). The model's `Validator` takes `typed` and `denotes` in place of
  `expect`; `SpliceModel.pollack` and `validated_sound` are replaced by
  `Validator.accepts_readsPart`. Found by the new check: in a `flatten`
  rule for `∃`, folding ran through a binder over a proof and lost the
  hypothesis (`∃ n, ∃ _ : 0 < n, p` was written `∃ n, x.\, p`); `∃ h : p, q`
  is now `p ∧ q` before any rule for `∃` applies, and a fold stops at a
  proof. `IMPRIMATUR_VALIDATE_DEBUG=1` reports why a reading has no
  denotation or is ill typed, and what a misread denotes;
  `IMPRIMATUR_DENOTE_TRACE=1` prints each step. The whole reading is fit
  to the formula's type as an argument is, so `x` for `Tm.var x` passes
  through the rule that hides the constructor; and a reading ill typed as
  read is read again with each synonym's template as its pattern, so `v
  \in \mathit{Val}` for a predicate `IsValue v` is what the synonym says,
  not a membership no instance types. `scripts/e2e.sh` now compares what
  `check` says of each example with `expected/check.txt`, so a verdict that
  changes is seen. On the project C paper (345
  formulas) denotation takes 3.8 s in all, 6 ms a formula at the median,
  and reports four formulas: three where the text hides both `EvalResult.ok`
  and `LabelledValue.toExpr` around one variable, whose type a reader cannot
  then recover, and one rule over a λ with a constrained pattern that the
  denotation does not cover yet.

- The nightly CI checks out con-leche at the commit `papers/con-leche` is
  written against (7cb7a45, its README's), where before it cloned `master`,
  which on 2026-11-20 deleted two of the theorems the paper cites and so
  failed the `e2e/con-leche` test. `CON_LECHE_REV` now takes a commit as
  well as a branch or a tag.

- Three defects the sweep's judge of equivalence found (imprimatur-paper
  `sweep/judge.py`), each a rendering the read-back cannot fault, since its
  grammar is the renderer's own, but a reader would: an instance binder
  `[Fintype V]`, `[Group G]` or `[Field k]` left out of the prose, which
  generalises the statement; `(\log N)^{-c}` printed as `\log N^{-c}`; and an
  `∃` over a proof printed as a vacuous "there is h". Now: the `mathlib` pack
  writes the common classes as sentences ("V is finite", "G is a group", "M
  is an R-module", …) and `core` writes `Nonempty`, so their instance
  binders are hypotheses; an instance binder whose class is in `Prop` with
  one field and no rule is that field's statement (`[NeZero n]` as `n ≠ 0`,
  `[Fact p]` as `p`), where before it was left out; the pack's prefix
  functions (`\log`, `\exp`, `\sin`, `\cos`, `\log_b`, `\Re`, `\Im`,
  `\deg`) are at precedence 72, below `^`, so `(\log N)^{2}` keeps its
  parentheses; `∃ h : p, q`, over a proof the body does not mention, is
  `p ∧ q`, in the prose view's "there is … such that" too; and division of
  natural numbers, which rounds down, is written `⌊a/b⌋` with the fraction
  stacked, where before `n^2 / 4` read as a fraction (a `different` verdict
  of the judge); stacked, so that it is not also read as the floor of a real
  division, `⌊a / b⌋`, which a cast operand would allow. For the read-back,
  the arithmetic rules are homogeneous in sort (`a + b` is of its operands'
  sort). Also from the judge's second round, over 500 statements: the base
  of a power keeps its parentheses, so `(-1)^{k}` is not `-1^{k}` (a hole is
  last in a template only if no hole follows it, braced ones included,
  which also ends the `a^{-b^{c}}` ambiguity); an instance binder the
  statement depends on through implicit arguments (`[Field k]` under
  `MvPolynomial ι k`) is stated as a non-dependent one is; a cast into
  `ZMod n` is written as the residue class `[a]_n`, since `↑u = 0` there is
  a congruence (a constrained pattern binds its constraints' variables, the
  `n` of `@Nat.cast (ZMod n) a`); and `ChartedSpace H M` is "M is modelled
  on H".

- A `mathlib` notation pack (#36), on by default with the other four, from
  a sweep of the 4,907 statements of google-deepmind/formal-conjectures
  through the `math` and `prose` views (2026-11-21): the Mathlib constants
  left bare most often that a rule can write without a choice the paper
  would want to make, and without a pun in the read-back. `ℝ`, `ℂ`,
  `ℤ/nℤ`; coercions from bundled functions and from `ℚ`, `ℝ≥0`, `ℕ+`, `ℝ`
  to `EReal`, not shown; `log`, `exp`, `√`, `π`, trigonometry, `ℜ`, `ℑ`,
  absolute value and norm, factorials, binomials, `φ`, `π(n)`, floors and
  ceilings; cardinalities; sentences for primality, parity, irrationality,
  finiteness, monotonicity, coprimality, connectedness; congruences of
  integers; intervals, set-builder notation, filtered finsets; sums,
  products and series; limits and "for all sufficiently large" along
  `atTop`; graph invariants; polynomial evaluation and degree. The `core`
  pack gains `ℚ`, `∣`, gcd and lcm, injective and surjective; `sets` gains
  `{a, b}` and `insert a s` as `{a} ∪ s`. A pack rule whose constant the
  environment lacks is dropped when the rules are assembled, so the packs
  cost a project nothing it does not use. The `MathlibPack` fixture stubs
  the constants, so every rule has a golden use with no Mathlib. For the
  read-back, a pack rule may give a hole or a result the sort `!`, any
  datum: neither a universe nor a function type (DESIGN §18.3). The sides
  of `∣` are data, so `{p ∣ q}` does not also read as the singleton of `p`
  dividing the proposition `q`.
- A key with a component that is not an identifier, written `«…»` as Lean
  writes it (`Arxiv.«0805.3777».isMaxRank_three`, `ErdosProblems.«1000»`),
  is read as Lean reads it. Before, the key was split at every dot, and the
  extractor reported no declaration of that name; 124 statements of
  formal-conjectures were lost so.
- A λ whose body is a `match` on its own variable with one alternative,
  `fun p => match p with | (a, b) => e`, is written with the pattern for its
  binder, `\lambda (a, b).\, e`, in the notation in scope, under either
  `pattern_matching` style; before, it fell back to Lean's text (all 84
  fallbacks of the sweep were of this shape). The read-back's λ form takes
  a term for its binder as well as a name, so the pattern reads as the pair
  it is; the same pattern under a rule's binder (`{(a, b) | e}` for
  `Set.ofPred fun p => match p with | (a, b) => e`) is written so too. A
  variable a rule's pattern binds (`∑_{i ∈ s} f`) reads back as an atom, a
  name or a parenthesised pattern, not as an expression such as `n ∈ s`.
- An applied constant reads back with the sort of its application, a
  function from its shown arguments' sorts to its result's, where before its
  sort was unknown (#90): `|E(G)|` is the cardinality of the finset `E(G)`
  is, not of a set it might be. Each formula is read in the grammar of the
  productions whose tokens all occur in it, so a large notation costs a
  formula only what it could read as.

- A first example on a Mathlib host, `examples/riemann` (#137): a note that
  states the five theorems the Lean archive of 2026-11-20 claims (the Riemann
  Hypothesis and its generalisation) from a file that restates them over
  Mathlib with `sorry` for every proof. Three things it needed: the `unfold`
  modifier, which shows a theorem whose statement is a named proposition
  (Mathlib's `RiemannHypothesis`) as the proposition rather than its name;
  an instance binder (`[NeZero N]`) stated as a hypothesis when the notation
  module writes its class, where before every instance binder was left out;
  and the `claim` option on a block, inline item or `\leancheck`, under
  which `check` reports a `sorry` as a warning instead of an error, for a
  result stated but proved elsewhere. The example's end-to-end test runs
  only with `E2E_MATHLIB=1`, since Mathlib's cache is several gigabytes.
- A `let` or `have` in a statement is unfolded before rendering (#135), so
  the `math` and `prose` views write what it stands for in the paper's
  notation, with the metavariable names, and a conclusion under a `let`
  still comes apart into its conjuncts. Before, the whole subterm fell back
  to Lean's text. A formula that still falls back to Lean's text, a `match`
  under the default `pattern_matching := code` say, is now reported by
  `check` as not validated, naming the text, since the paper's notation does
  not apply in it and the read-back accepts it unread.
- `check` no longer warns that `\LeanSourceRef`, which the index views use
  for their source links, is an undefined macro: the splicer's list of the
  macros `imprimatur.sty` defines is regenerated, and the `lint` CI job now
  fails when the list lacks a macro of `imprimatur.sty`
  (`scripts/check-std-macros.py`).
- The site's code blocks have a copy button (`_includes/head-custom.html`,
  which the primer theme puts in every page's head), so README's "Try it"
  block can be copied from the site as from GitHub.
- External mode rebuilds a cached extractor that was built from other
  sources than the running imprimatur (#86): `toolchain install` stamps the
  cache with a digest of the sources, and `build`, `check` and `show`
  compare it with the sources at hand, rebuilding (incrementally: the
  build directory is kept) and saying so, or warning under `--no-install`.
  A cache shared by several checkouts no longer serves one checkout's
  renderings to another.
- Source links (#122): under a profile with `source_links = "url"`, every
  block, inline item and `\leancheck` carries its declaration's permalink as
  `src=`, and `imprimatur.sty` typesets it as a hyperlink when the paper
  loads hyperref: a theorem's title becomes the link, and anything else gets
  a small `↗` after it (`\LeanSourceTitle`, `\LeanSourceMark`,
  `\LeanSourceLine`, redefinable). `src=` follows the commit like
  `\leanref`: `apply` regenerates it, `check` never reports it stale, and the
  other profiles remove it. The index views link row by row: the
  `vocabulary` table's project constants and the `provenance` table's
  locations are written `\LeanSourceRef{path}{line}{text}`, and the block
  gets `srcbase=`, the template with the commit, from which each becomes a
  link. The semantics example has a `public` profile, and the PDF on the
  site is built with it, so each of its blocks, and each row of its index of
  notation, links to the Lean on GitHub.
- examples/semantics has two or three worked examples in each section,
  Lean theorems about particular terms (`host/Stlc/Examples.lean`) shown as
  sentences in an `example` environment: α-equivalent terms, a substitution
  that avoids capture, a typing derivation and an ill-typed term, a
  β-reduction and call by value, equivariance at work, a step that preserves
  the type, and a well-typed open term that is stuck. The fixed names are set
  in typewriter, since a name written like a metavariable makes every rule
  ambiguous when read back.
- In external mode, `build`, `check` and `show` build the extractor for the
  host's toolchain when none is cached, saying so on stderr, so a first run
  needs no `imprimatur toolchain install` (#119); `--no-install` fails
  instead, for CI that must not compile what it did not ask for. The
  install is not counted in the export phase `--timing` reports. README's
  Try it block and the Pages workflow lose the install line.
- README opens with "Try it in two minutes": one block of commands from
  `git clone` to the PDF of examples/semantics, ending with `git diff`
  of the generated TeX. The Pages workflow runs the block and publishes the
  PDF at examples/semantics/paper.pdf on the site, so the block is tested
  on every push to main. The `require` block and the modes moved to "Using
  it in your own paper".
- The repository is a Lake package at its root: the extractor,
  `extract/lakefile.toml` read from `extract/`, with the metadata Reservoir
  shows (description, keywords, homepage, licence, README). Reservoir
  indexes root packages only, and a `require` of the repository without a
  `subDir` now gets the extractor. `lint/root-package` keeps the root
  lakefile equal to `extract/`'s. Release binaries of the splicer are no
  longer part of v0.5.0: it is built from source under its pinned
  toolchain, and binaries may follow as a convenience (#34, #54).
- CI keeps a chart of imprimatur's run time (docs/ci-timing.md): every
  end-to-end build runs with `--timing`, `scripts/timing-fold.py` folds the
  files to one line per paper, the nightly appends it to the `timing`
  branch and redraws `chart.svg` there, every run's summary shows the
  numbers against the nightly medians, and the nightly fails when a paper
  takes twice its median. `e2e/con-leche` builds papers/con-leche for its
  time. The summary shows the parts of each build: the extractor's phases,
  the stages inside `entries` (cone, axioms, the views), the checker's two
  halves, and the five slowest entries, views and formulas.
- `--timing`'s checker event carries `leanexport_ms` and `check_ms`, the
  two halves of a verified check that was not kept, and the console
  summary prints them.
- The bundle records the validator's verdict on every view it read back,
  an empty list when nothing was wrong, where before a clean view left no
  trace and could not be told from one never read back (`lean`, `meta`,
  or any view under `validate = false`, which still have no entry). The
  paper about imprimatur's Figure 1 showed a bundle entry with no verdict
  in it. `check` is unchanged. DESIGN §18.4.
- The model keeps the extractor's two inputs apart: the development `L`
  (what each key states and proves, and which subterms each view shows)
  and the notation `N` (how a part is printed, and the grammar it is read
  back in), `SpliceModel.Development` and `Notation`, in place of
  `Validated`; the world they present renders by definition as the anatomy
  says. The one assumption the top-level theorems made of the extractor,
  `Validated.Prints`, is gone: its layout clauses hold by definition, and
  its plainness clauses are now checked by the extractor, which decides
  before writing a `prose` sentence or a `rules` figure that it is plain
  (`Layout.Prose.plain`, `Rule.plain`, proved to decide the model's
  `Plain`) and otherwise reports it as not validated
  (`unfaithful-rendering`: "not plain"). `Development.check_sound` and
  `paper_true` have no hypothesis about the extractor, and
  Pollack-consistency now covers the views that show one formula too
  (`document_pollack_formula`). docs/notation.md, DESIGN §18.4.
- `\usepackage[colour]{imprimatur}` colours the `lean` view's tokens as the
  Lean 4 VS Code theme does, by restyling the semantic macros the view
  already wraps every token in (docs/views.md).
- `papers/con-leche`: con-leche's README as a paper whose Lean statements
  imprimatur generates, every theorem and definition the README names shown
  from the built development (external mode), with con-leche checking its
  own development through `[trust] checker`. The experiment found two
  extractor faults, fixed: the extractor's own library came first on the
  module search path, so a host's `Main` module (its executable) was
  shadowed by the extractor's, and a paper citing the host's `main` got the
  extractor's (a host directory that holds the shared modules, an
  `Imprimatur/` with no `Imprimatur.olean`, as the paper about imprimatur's
  does, still goes after the extractor's own, so as not to shadow its
  library); and the `lean` view wrote `structure` for a class (now
  `class`, and `class inductive`).
- `[trust] checker = "con-leche"` has the development checked by con-leche,
  the external checker the Lean toolchain ships from v4.35, verified in
  Lean to accept only developments that have a set-theoretic model. `build`
  exports the modules with `leanexport` and runs the checker alongside the
  extractor; the bundle records the verdict (`checker`, at the top level,
  since it is on the development as a whole); and `check` reports
  `unchecked` unless the verdict is *accepted*, with the checker's own line
  when it declined (a `sorry` anywhere, an axiom beyond Lean's three) or
  rejected. The verdict is kept in `.imprimatur/checker.json` with a
  fingerprint of the toolchain, the modules and the `.olean` files, so only
  a changed development is checked again; `--no-checker` skips it for a
  run, and the default is off (DESIGN §7.8, docs/trust.md).
- The model proves that building settles (`SpliceModel.build_settles`):
  after `apply`, `check` reports what it reported before less *stale*, so a
  build answers exactly the stale blocks and leaves what is the bundle's or
  the authors' to answer (`check_apply`); and a document `check` passes is
  one `apply` leaves alone (`apply_of_check_nil`). With locality and the
  fixed point these are the laws of a well-behaved lens, the paper's
  outline its constant complement.
- The paper about imprimatur, `about/`, moves to its own repository, which
  requires the splice package from this one by git at a pinned revision;
  the model it presents, `splice/SpliceModel`, stays here. `e2e/about` goes
  with it, and the scanner's timing gate runs on the semantics example.
- The dependency cone and the axioms are computed once per constant for a
  whole export, not once per entry: a cone's members are memoised as nodes
  (their canonical text and what the walk follows from them, trusted
  constants left out), a group's cones are united by a set, and the axioms
  a constant depends on are kept across entries. Project C's paper exports in
  21 s instead of 112 s, with the same bundle. The axioms are now walked by
  imprimatur rather than by Lean's `collectAxioms`, whose per-module table
  can hold a partial answer for a constant in a cycle (an inductive type
  whose constructor's type depends on an axiom reported none, while its
  constructor reported it); the walk keeps no answer that met a cycle in
  progress, so such a constant now reports its axioms. A custom view that
  needs a constant's axioms should call `Imprimatur.Axioms.collect`.
- `imprimatur build --timing` (and `check`, `accept`, `show`) records where
  the time goes, in `.imprimatur/timing.jsonl`, and ends with a summary: the
  splicer's phases; the extractor's load, entries and write; each entry's
  stages; each view, with the time its context and grammar took; and, when
  formulas are validated, each formula with its tokens and the parser's
  steps. The summary names the slowest entries, views and formulas, so that
  the first thing to make faster is on the console (#85).
- A premise that `latex_metavar_convention` hides is no longer lost: the
  `prose` view binds the variable it names in the predicate, `Let
  $\val \in \mathit{Val}$` for a hidden `IsValue v`, instead of in its
  type, and the `conventions` table lists the convention's metavariable
  with the predicate and the block that shows it. The about paper's
  Theorem 1.1 read as a stronger theorem than the one proved; it now reads
  "Let $V \in \mathit{Val}$ and $M \in \mathit{Term}$" (#77).
- The about paper's introduction states its results at the top level, each
  generated from a theorem of the model (`SpliceModel.Summary`): the bundle
  the extractor writes is true; building rewrites only blocks, once, and
  leaves nothing stale; and a paper that checks clean against the extracted
  bundle is true of the development and Pollack-consistent, every block
  reading only as its key's statement.
- A type that is a function type by definition (`Matrix R C α`, `Set α`)
  is read back as that function type, and a named or applied type is no
  longer taken for a function. So `Γ(i)` no longer reads as an application
  of a context, and with typed applications, `\sum_u f(u) \le 1` reads at
  the one type `f` returns (#90, part 2). A fixture built with an earlier
  extractor keeps its rules' old sorts until it is rebuilt.
- Reading formulas back types applications: `f(a)` and `f\,a` have the
  function's codomain for their sort when its sort is a function type,
  where before every application was of unknown sort. A function of a named
  type or of unknown sort applies as before (#90, part 1).
- The paper's model proves what the chain rule costs and why it is there
  (`SpliceModel.ReadBackChains`): every reading in the parser's grammar is
  one in the grammar of chains of any length, and the counterexample of
  docs/coercion-chains.md is a theorem, under a toy algebra: the unbounded
  grammar reads `g ( x )` two ways, the parser's grammar one.
- The renderer and the reader of formulas share one rule for chains of
  hidden coercions (docs/coercion-chains.md, route A): a chain never
  stacks two coercions with the same argument sort, nor a cast below a
  cast, and where the renderer would hide a coercion the rule forbids it
  now shows it, as a constant applied (`\LeanMathConst{Option.some}\,x`).
  So a validated formula has no reading but its statement in the grammar
  of what the renderer prints; before, `g(some(some(some x)))` could print
  as `g(x)` and validate as another statement. The depth cap and growth
  budget of route B are gone, and with them its cost: reading back is
  affordable again on large papers (`IMPRIMATUR_CHAIN_DEPTH` is removed).
- Reading formulas back is one total module, `bundle/ReadBack.lean`
  (tokens, the grammar's symbols, readings as trees, the chart parser, the
  matcher), with the algebra of sorts as a parameter, and the paper's model
  proves it sound and complete: every reading the parser returns is a
  reading in the notation's grammar, every reading in the grammar is among
  those it returns unless it says it gave up, and so a validated formula
  has no reading in the grammar but the one it was rendered from
  (Pollack-consistency, formula by formula and of a document that checks
  clean; docs/verified-validator.md, docs/pollack-consistency.md). Where
  the parser gives up is explicit and reported as "not validated": the
  budget, a reading past the variant cap (now 256; 32 was exceeded silently
  by formulas of the paper itself), a third reading of a sub-formula
  dropped, which could before let an ambiguous formula pass as having one
  reading, a question that comes round to itself, and a list of the
  notation that takes no token; an ambiguity is reported before any of
  these. A chain of coercions applies each argument sort once and has no
  cast below a cast, so a cycle of coercions no longer cuts the search, and the
  readings a cut lost are found.
- The extractor's prose and rules layouts, its formula emitter and the
  precedence policy of a notation rule's holes are one pure, total module,
  `bundle/Layout.lean`, copied into both packages (`lint/bundle-copies`),
  checked by `lint/verified`, and proved of in the paper's model
  (docs/verified-extractor.md): the prose parser undoes the prose layout,
  for the whole sentence the extractor writes (labels, *be a type*,
  numbered conjuncts, *if and only if*, nested *there is*); the figure
  parser undoes the rules layout; and a prose or rules rendering that reads
  back shows its statement part by part, where before the rules view was
  assumed to. The renderer and the validator's grammar call one
  `Doc.holeNeeds`, so the grammar demands of an argument what the renderer
  gives it by construction, not by mirroring. `proseView` and `rulesView`
  now gather what the view says, then lay it out; their output is
  unchanged.
- The splicer's laws and Theorem 1 are proved of the splicer's own code, not
  only of a model (docs/verified-splicer.md). The scanner, the slot finder
  and the text kernel are rewritten as total, tail-recursive functions on
  characters, proved lossless; an ordinary slot merge is the model's `fill`;
  `apply` rewrites items in place and checks its own output before writing
  (`unstable-output`, `not-fixed-point`), which fixed a bug where a
  rendering holding an alias's `\begin` was written and the file could no
  longer be scanned; and `imprimatur check` is one function, `checkDoc`, of
  which Theorem 1 is proved. The model moves into the splice package. New
  checks: `lint/verified` and `lint/axioms`. The audit's trust check now
  skips only the blueprint `\lean`, not any item named `lean`.
- Slots that the authors never edited now follow their defaults. A block
  with slots records a digest of its slots' default texts in `dflt=`; while
  its slots still match it, `apply` gives them the new defaults when a
  docstring changes. Once a slot of the block is edited, all keep their
  text, and a changed default is reported once (`slot-default`). The first
  `apply` after upgrading adds `dflt=` to every block with slots.
- The bundle is a Lean type, `bundle/Bundle.lean`, of which the file is the
  JSON: `Bundle (Image TeX) Verdict`, an entry being what a key names, the
  images of its statement (hashes and views) and the verdict on its proof.
  Both executables and the paper's model use it (a copy each;
  `lint/bundle-copies`), and the
  module says when a bundle is true of a development. The model of the
  splicer is built on it, and proves that a document which checks clean
  against a true bundle is true: every block shows a statement Lean proved,
  rendered, and reads back as it; every `\leancheck` names one by its hash.
  The about paper presents this, in the PACMPL format, with a running
  example: a small simply typed λ-calculus, shown as the paper's reader
  sees it, as its bundle entry, as its world, and under three edits. A group's or display's entry now has a
  statement hash and a cone, from its members, so `\leancheck{Title}`
  works.
- Fixed: an alias's template no longer rewrites `{key}`, `{label}` or
  `{title}` inside the generated content (a structure field named `key`
  became the block's key). The `grammar` view heads a structure without a
  category by its type's notation, not its constant's name.
- Displays (#73): the `clauses` view sets definitions as `lhs ≜ rhs` rows,
  and `grammar|display` sets inductive types as grammar rows, each with its
  description as a slot, for one declaration or a `latex_display "Title" :=
  […]`. `imprimatur.sty` gains `LeanDisplay`, `LeanDisplayBox`,
  `LeanRulesBox`, `\deq` and `\defeqq`. Text after a box with no blank line
  before it continues the paragraph, unindented.
- `latex_notation … break` lets a long rendering break the line before each
  of a rule's operators. A constant applied only to implicit arguments is no
  longer reported as a misread. The provenance table wraps long source paths,
  and `imprimatur.sty` maps `↪` and `↠` and loads `array`.

- `imprimatur show KEY [--view VIEW]…` prints one key's renderings, with the
  problems translation validation found in each, without touching the paper:
  for working on notation (#32).
- `check` warns (`undefined-macro`) when generated content uses a macro that
  nothing defines: not the document's files, the paper's own packages, the
  standard set (TeX, LaTeX, amsmath, amssymb, mathpartir, imprimatur.sty), or
  `known_macros` in `imprimatur.toml` (#27).

- Repository layout, build settings, test harness and CI skeleton (M0).
- `imprimatur-splice`, the splicer (M1): `scan`, `apply`, `check` (with
  `--diff`), `strip` and `migrate-slots`. It supports blocks, aliases,
  `\leaninline`, `\leanref`, `\leancheck`, slots in both forms, checksums
  that ignore line endings and trailing whitespace, multi-file documents, and
  `imprimatur.toml`. See [docs/blocks.md](docs/blocks.md).
- `imprimatur-export`, the extractor (M2). It renders the `lean` view
  (the signature, with semantic token macros) and the `meta` view (source
  location, axioms, `sorry` status, docstring). It imports at the `private`
  level, so a `sorry` hidden in a `module` file's private proof is found.
  Bundles are byte-identical across toolchains v4.28.0-rc1 to v4.35.0. See
  [docs/views.md](docs/views.md).
- `imprimatur build` and `imprimatur check` run the whole flow in in-project
  and sidecar modes. `tex/imprimatur.sty` typesets the result with pdfLaTeX
  or LuaLaTeX. `examples/minimal` and `examples/sidecar` show both modes.
- Trust checks (M3):
  - dependency cones, `stmtHash` and `sigHash`, the same on every toolchain;
  - `\leancheck[stmt=…, sig=…]` with drift detection, and `imprimatur accept`;
  - comparator manifests, with `KEY@challenge` entries;
  - blueprint `\lean{…}` and `\leanok`.

  See [docs/trust.md](docs/trust.md).
- External mode: `imprimatur toolchain install VERSION`, then
  `mode = "external"` reads a host project without changing it.
  `examples/external` shows it.
- Notation and typeset mathematics (M4):
  - `latex_notation`, with `prec`, `width`, `hide`, `variant`, `flatten` and
    typed `@` patterns, and `latex_metavar`;
  - the notation packs `core`, `logic`, `sets` and `order`;
  - the `math` and `prose` views.

  Notation modules work in every mode. In external mode they are given as
  files and elaborated by the extractor. See [docs/notation.md](docs/notation.md).
- Rules, grammars and the migration of project A (M5):
  - the `rules` view (mathpartir), with `latex_rules`, `latex_rule_label`,
    `latex_group`, premise conventions (`latex_metavar_convention`,
    `latex_hide_premise`), `include`/`exclude`, and the `grammar` view;
  - theorem modifiers `rule`, `forall`, `def` and `names=full`;
  - custom views through `@[latex_view]`, with the document's inventory;
  - `latex_entry` for keys that are titles, and `latex_style` for a paper's
    conventions (`names := raw`, `applied_variables := call`);
  - binder patterns in `latex_notation` (`∃ x, p`, `∑' x, f`, `fun x => e`,
    `p → q`), partial applications, `flatten` of binder chains with `sep`,
    `assoc`, `when` guards, `latex_metavar … decorated`, and Greek letters
    as macros;
  - several notation files in external mode;
  - `examples/semantics`, a paper on a name-carrying λ-calculus (swapping,
    α-equivalence and substitution after Pitts, with preservation and
    progress proved) whose grammar, rules and results are generated, next to hand-written statements checked with
    `\leancheck`; the `def` view shows equation lemmas with the definition's
    own variable names; the prose view labels a hypothesis only where the
    paper refers to it, with `\leanhypref{key}{h}`;
  - alias options `label`, `repeat_suffix`, `template` and `comment`;
  - the scanner records which blocks are typeset, reading `\iffalse` and
    `\newif` switches; blocks that are not are still maintained; and a
    command being defined (`\NewDocumentCommand\leancheck…`) is not a use;
  - the parity gate of DESIGN §16 passed byte for byte; project A now
    builds its papers with imprimatur, keeps the port in its own
    repository, and has deleted its old exporter; and project B's analysis
    rules are generated.

  See [docs/views.md](docs/views.md), [docs/notation.md](docs/notation.md)
  and [docs/blocks.md](docs/blocks.md).
- Correctness (DESIGN §18): what `check` guarantees, and faithful rendering.
  The extractor reads back every formula it renders, in the grammar of the
  notation module, with sorts from Lean's types. `imprimatur check` warns
  (`unfaithful-rendering`) where a typeset formula is ambiguous, showing
  both readings, or does not read back. A template that drops a pattern
  variable is a warning. `validate = false` turns the reading back off.
  Lean's warnings about notation files now reach the user in external mode,
  at the files' own line numbers. See
  [docs/notation.md](docs/notation.md#reading-back).
- Reading back is typed more precisely, and found three rendering bugs on
  project B's paper. Sorts carry type arguments (`Option(Label)`); coercions
  are read with the sorts they make; `latex_notation … synonym` declares
  two notations for equal things; application is one reading however
  written. The bugs: an atomic template's edge hole (`#e(#c)`, `#n!`) got no
  parentheses; an applied variable with a subscript printed `k_{1}_{x}`; and
  `imprimatur.sty` loaded `amssymb` under acmart, which defines its symbols.
  Quantifiers may break after their comma, a definition's long right-hand
  side breaks within its alignment, and a structure's description spans the
  grammar. A line break after `,\ ` no longer leaves a lone backslash that
  escapes what follows. A category letter may stand for several types.
- Translation validation also reports a variable that prints as another
  type's category letter (`latex_category`), as `s ::= gen(s)` did in the
  paper about imprimatur, where `s` was both a segment and a string.
- Definitions by cases, as a paper writes them, and fixes found by rendering
  every definition of project B's development:
  - `latex_style pattern_matching := cases` writes a `match` as
    `case d of p ⇒ e | …`, and `lists := literal` writes a list literal as
    `[a, b]`;
  - a `case` inside another no longer shows two variables as one (the
    patterns of `elab(nest D₁ D₂)` printed `nest(d₂, d₂)`): pattern
    variables take the names the alternative gives them, renamed when in
    scope, and a λ's binder is renamed likewise (no more `λx.\,λx.`);
  - an unused binder Lean named is `_`; a λ that binds a proof is not shown,
    so `if h : c then a else b` is `if c then a else b`;
  - a constructor a rule writes as its bare argument (`Sum.inl i` as `i`)
    is shown in a pattern, on the left of an equation or in a `case`;
  - the generic binders of an equation lemma (`a`, `x✝`) are named after
    their categories (`latex_category`), or after the definition's own
    parameters (`R`, `C`, not `T₁`, `T₂`); an author's `a` or `x` is kept;
  - reading back tells a type from a value: a universe that may be `Prop`
    is `Sort*`, a type such as `Fin n` written `[n]` is not read as a
    one-element list, and a pair is of sort `Prod`.
- `about/imprimatur-paper.tex`, a paper about imprimatur built with
  imprimatur. Its theorems, the splicer's laws and Theorem 1, are proved in
  `about/lean`, a model of the splicer. CI rebuilds and checks it.
- `latex_category T A … => "m"` names the category of a type with
  parameters, and the category check compares such a type at its parameters
  (#15).
- Views that index the document (#16, #18), rendered after every other
  block so they see the whole document:
  - `conventions`: each metavariable, the type it ranges over, and where the
    document first shows it;
  - `vocabulary`: the notation the document uses, with its Lean constant and
    a gloss, by default the library's; `scope=project` lists the project's
    own and `scope=all` both, an index of notation;
  - `provenance`: each result with its kind, number, source and axioms.

  Descriptions and glosses are slots. See [docs/views.md](docs/views.md).
- `latex_style categories := loose | unique | strict` (#17). Under `unique`
  a metavariable stands for one type; under `strict` a variable of a
  category's type is also written with the category's letter and its own
  subscripts and primes, and variables that then print alike are errors.
  `imprimatur check` reports these as `error[category]`. See
  [docs/notation.md](docs/notation.md#metavariables).
- Misreads (#19): the renderer builds the reading each formula should have,
  and a formula whose one reading differs, because the emitter left out
  parentheses a reader needs, say, is reported as `unfaithful-rendering`.
- The paper about imprimatur states what translation validation guarantees
  and what is trusted, uses strict metavariables, and ends with a generated
  index of its notation (#20). `examples/semantics` has one too.
- `PLAN.md` is retired: remaining work is tracked as GitHub issues, the
  principles and definition of done are in `CONTRIBUTING.md`, and the test
  architecture is in `docs/TESTING.md` (#59).
