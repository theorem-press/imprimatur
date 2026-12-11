/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Imprimatur
import SpliceModel.Summary

/-!
# The development and the notation, as the record gives them

The splicer's model states what a bundle must be for a clean paper to be
true, of a `Development` (what each statement shows, as parts) in a
`Notation` (how a part is printed). This module reads both off the
extractor's own functions, run over the pure host that answers from the
record (`Imprimatur.Replay`): a part's printing is `Views.printPart` run
from the record's own world, and what a view shows is its gatherer
(`proseParts`, `mathPartsWith`, `rulesParts`) run the same way. Each is a
function of the record and its argument (`eval`), since the computations
run isolated (`Render.Host.isolated`).

`Development.ofEnv` and `Notation.ofRules` are the model's development and
notation for a record; `Model.Adequacy` proves the extractor's views, run
over the same host from any state, print what they say
(docs/verified-extraction.md, phase F, step 4).
-/

namespace Imprimatur.Model

open Lean Render Views Replay

/-- What the model's functions are functions of: the record, and the
renderer's context (the notation rules, the notation module's data, the
settings; its cells are the host's own logs). -/
structure Record where
  /-- The record: the judgements and the bundle's table of terms. -/
  env : Replay.Env
  /-- The renderer's context. -/
  ctx : Render.Ctx ReplayM

/-- A computation of the renderer, as a function of the record: run from
the record's own world with nothing logged, its answer. -/
def eval {α : Type} (R : Record) (x : RenderIn ReplayM α) : Except String α :=
  (Replay.run R.env (Replay.initial R.env) (x.run R.ctx)).1

/-- What a computation logs, run the same way. -/
def logs {α : Type} (R : Record) (x : RenderIn ReplayM α) : Replay.Logs :=
  (Replay.run R.env (Replay.initial R.env) (x.run R.ctx)).2.logs

/-- The renderer's context for a view, as `ReplayRun.runView` builds it
from the base context the record holds: the view's variant and name, the
problems cell, the notation grammar at the variant, the variant's synonyms
as the record answers them and their templates, no atoms; and, for a view
with `names=full`, no namespace stripped (as `Views.mathViewWith` sets it
for its run, which is then the identity on this context). -/
def viewCtx (R : Record) (v : View) : Render.Ctx ReplayM :=
  let spec := parseViewSpec v
  let c := R.ctx
  let g := Validate.notationGrammar c.rules spec.variant c.callVars c.subscriptVars c.casesMatch c.listLiterals
  { c with variant := spec.variant, view := v, problems := some problemsCell, atoms := none, grammar := some g,
           synonyms := ((Replay.run R.env (Replay.initial R.env) (synonyms c.rules spec.variant)).1).toOption.getD #[],
           synonymTemplates := Synonyms.synonymTemplates c.rules spec.variant g,
           strip := if spec.opts.any (· == ("names", "full")) then #[] else c.strip }

/-- The record at a view: the same judgements, in the view's context. -/
def Record.view (R : Record) (v : View) : Record := { R with ctx := viewCtx R v }

theorem view_env (R : Record) (v : View) : (R.view v).env = R.env := rfl

theorem view_problems (R : Record) (v : View) : (R.view v).ctx.problems = some problemsCell := rfl

theorem view_atoms (R : Record) (v : View) : (R.view v).ctx.atoms = none := rfl

/-- A part printed, as a function of the record; the empty document when
the printing fails (the view then fails, and the model has no rendering
to be true of). -/
def print (R : Record) (p : Part) : Layout.Doc :=
  (eval R (printPart p)).toOption.getD default

/-- The notation a record gives: the validator as the notation module
states it, and each part printed by the renderer in the record's context. -/
def Notation.ofRecord (R : Record) (V : SpliceModel.Validator Part) : SpliceModel.Notation Part :=
  { V with print := print R }

/-- The notation the record gives at each view: the validator at the view,
and each part printed by the renderer in the view's context. -/
def Notation.ofRules (R : Record) (V : View → SpliceModel.Validator Part) : View → SpliceModel.Notation Part :=
  fun v => Notation.ofRecord (R.view v) (V v)

/-- What a key states: a declaration, by its constant; a group of rules
(`latex_group`), by the constructors it collects under its title; or a
display (`latex_display`), by the declarations it shows as clauses or as a
grammar. A group or a display states what its members state, and the
extractor hashes them together (`Entry.groupEntry`). -/
inductive Stmt where
  /-- a declaration -/
  | decl (c : ConstantInfo)
  /-- a group of rules, under a title -/
  | group (g : RuleGroup)
  /-- a display of declarations, under a title -/
  | display (ds : Array Name)

/-- What the development says of its keys beyond their statements: what a
key names and states, whether its proof is trusted, and the hashes
(`Imprimatur.Entry` computes them; the model takes them as given). -/
structure Meta where
  /-- what a key names -/
  kind : Key → Kind
  /-- what a key states, if it is declared or is a title -/
  stmt : Key → Option Stmt
  /-- whether a key's proof is trusted -/
  trusted : Key → Bool
  /-- the hash of a statement's meaning -/
  hash : Stmt → Hash
  /-- the hash of a statement as written -/
  sig : Stmt → Hash
  /-- the renderings of the views the model does not compute (`lean`, the
  index views, a notation module's custom views), as the exporter writes
  them: nothing is claimed of a block in such a view but that it is the
  exporter's rendering -/
  others : View → Stmt → Option SpliceModel.Body

/-- The rules of a figure whose items are all rules. -/
def rulesOf : List (Layout.Item Part) → Option (List (Layout.Rule Part))
  | [] => some []
  | .rule ru :: items => (rulesOf items).map (ru :: ·)
  | .missing _ :: _ => none

/-- What the `math` view says of a declaration under a view's options
(`mathPartsWith`, with the view's options parsed). -/
def mathOf (v : View) (c : ConstantInfo) : RenderIn ReplayM (Layout.Math Part) :=
  mathPartsWith c (parseViewSpec v).opts

/-- What the `prose` view says of a declaration under a view's options
(`proseParts`, with `items=list` and `unfold` read off the view as
`Views.proseView` reads them). -/
def proseOf (v : View) (c : ConstantInfo) : RenderIn ReplayM (Layout.Prose Part (Layout.Math Part)) :=
  proseParts c ((parseViewSpec v).opts.any (· == ("items", "list"))) ((parseViewSpec v).opts.any (·.1 == "unfold"))

/-- Constructors selected by a view's `include` and `exclude`. -/
def selectedCtors (v : View) (cs : Array Name) : Array Name :=
  selectCtors cs ((parseViewSpec v).opt "include") ((parseViewSpec v).opt "exclude")

/-- The constructors a `rules` view of a statement shows, selected as the
extractor selects them (`ReplayRun.renderView`, `Entry.groupEntry`): an
inductive's constructors, a constructor on its own, or a group's, under the
view's `include` and `exclude`; none of an inductive without constructors,
of any other declaration, or of a display. -/
def rulesCtors (v : View) : Stmt → Option (Array Name)
  | .decl (.inductInfo i) => if i.ctors.isEmpty then none else some (selectedCtors v i.ctors.toArray)
  | .decl (.ctorInfo ci) => some (selectedCtors v #[ci.name])
  | .decl _ => none
  | .group g => some (selectedCtors v g.ctors)
  | .display _ => none

/-- The computation the extractor runs for a view outside the model's
anatomy that the record answers (`ReplayRun.renderView`,
`Entry.groupEntry`): the `clauses` view of a declaration or of a display,
and the `grammar` view of a declaration (of its type, or with `display` of
the declaration as a display's member) or of a display. Each runs isolated
(`Host.isolated`), so its answer is a function of the record. None for any
other view, or for a group. -/
def otherRun (v : View) : Stmt → Option (RenderIn ReplayM String)
  | .decl c =>
    match (parseViewSpec v).base with
    | "clauses" => some (clausesView #[c.name] (parseViewSpec v).types)
    | "grammar" =>
      if (parseViewSpec v).opts.any (·.1 == "display") then
        some (displayGrammarView #[c.name] ((parseViewSpec v).opt "include") ((parseViewSpec v).opt "exclude"))
      else some (grammarView c ((parseViewSpec v).opt "include") ((parseViewSpec v).opt "exclude"))
    | _ => none
  | .display ds =>
    match (parseViewSpec v).base with
    | "clauses" => some (clausesView ds (parseViewSpec v).types)
    | "grammar" => some (displayGrammarView ds ((parseViewSpec v).opt "include") ((parseViewSpec v).opt "exclude"))
    | _ => none
  | .group _ => none

/-- The bases of the views the model computes over the record: the three the
anatomy reads, and the two `otherRun` renders. -/
def modelled : List String := ["math", "prose", "rules", "clauses", "grammar"]

/-- The development the record gives: the statements are Lean's constants,
and the titles' groups and displays, and what each view says of one is the
extractor's gatherer run over the record in the view's context, under the
view's options: the prose and math views say nothing of a title, the rules
view shows a group's constructors. A view outside the anatomy renders as
the extractor's own view run over the record (`otherRun`: `clauses`,
`grammar`), or, for the views the model does not compute, as the exporter
wrote it (`Meta.others`). -/
def Development.ofEnv (E : Meta) (R : Record) (width : Nat) : SpliceModel.Development :=
  { Stmt := Stmt, kind := E.kind, stmt := E.stmt, trusted := E.trusted, hash := E.hash, sig := E.sig,
    Part := Part,
    gather := fun v S => match S with
      | .decl c => (eval (R.view v) (proseOf v c)).toOption
      | _ => none,
    ctors := fun v S => (rulesCtors v S).bind fun cs => (eval (R.view v) (rulesParts cs)).toOption.bind rulesOf,
    math := fun v S => match S with
      | .decl c => (eval (R.view v) (mathOf v c)).toOption
      | _ => none,
    width,
    other := fun v S => match otherRun v S with
      | some x => (eval (R.view v) x).toOption.map fun t => [.gen t]
      | none => if (parseViewSpec v).base ∈ (["clauses", "grammar"] : List String) then none else E.others v S }

end Imprimatur.Model
