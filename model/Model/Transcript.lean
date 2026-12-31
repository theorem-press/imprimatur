/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Model.ProgReplay
import Model.Host
import SpliceModel.Summary

/-!
# The development and the notation, as the transcript gives them, over programs

Over the views' computations as syntax (`Imprimatur.Prog`,
docs/verified-extraction.md, phase H): a computation is a program run by
the interpreter over the pure host (`Prog.run`), and the context each view
runs in is the export's own, which the transcript holds as data (`ctxAt`), so
that the model is of the run the driver makes.

The splicer's model states what a bundle must be for a clean paper to be
true, of a `Development` (what each statement shows, as parts) in a
`Notation` (how a part is printed). This module reads both off the
extractor's own functions, run over the pure host that answers from the
transcript (`Imprimatur.Replay`): a part's printing is `Views.printPart` run
from the transcript's own world, and what a view shows is its gatherer
(`proseParts`, `mathPartsWith`, `rulesParts`) run the same way. Each is a
function of the transcript and its argument (`eval`), since the computations
run isolated (`Render.Host.isolated`).

`Development.ofEnv` and `Notation.ofRules` are the model's development and
notation for a transcript; `Model.Adequacy` proves the extractor's views, run
over the same host from any state, print what they say
(docs/verified-extraction.md, phase F, step 4).
-/

namespace Imprimatur.Model

open Lean Render Views Replay Prog

/-- What the model's functions are functions of: the transcript, and the
renderer's context (the notation rules, the notation module's data, the
settings; its cells are the host's own logs). -/
structure Transcript where
  /-- The transcript: the judgements and the bundle's table of terms. -/
  env : Replay.Env
  /-- The renderer's context. -/
  ctx : Render.Ctx Prog
  /-- The context the export ran each view in: data of the run (the
  notation, its grammar and synonyms, the settings), with the syntax's own
  cells. -/
  ctxAt : View → Render.Ctx Prog
  /-- A view's problems are the syntax's cell. -/
  ctxAt_problems : ∀ v, (ctxAt v).problems = some Prog.problemsCell
  /-- A view starts with no atoms. -/
  ctxAt_atoms : ∀ v, (ctxAt v).atoms = none
  /-- A view validates in the notation grammar of its rules at its variant
  (`Entry.validatingCtx`), or not at all. -/
  ctxAt_grammar : ∀ v, (ctxAt v).grammar = none ∨
    (ctxAt v).grammar = some (Validate.notationGrammar (ctxAt v).rules (ctxAt v).variant (ctxAt v).callVars
      (ctxAt v).subscriptVars (ctxAt v).casesMatch (ctxAt v).listLiterals)

/-- A computation of the renderer, as a function of the transcript: its
program run over the pure host from the transcript's own world with nothing
logged, its answer. -/
def eval {α : Type} (R : Transcript) (x : RenderIn Prog α) : Except String α :=
  (Replay.run R.env (Replay.initial R.env) (Prog.run (x.run R.ctx))).1

/-- What a computation logs, run the same way. -/
def logs {α : Type} (R : Transcript) (x : RenderIn Prog α) : Replay.Logs :=
  (Replay.run R.env (Replay.initial R.env) (Prog.run (x.run R.ctx))).2.logs

/-- The renderer's context for a view: the export's, and, for a math view
with `names=full`, no namespace stripped (as `Views.mathViewWith` sets it
for its run, which is then the identity on this context). -/
def viewCtx (R : Transcript) (v : View) : Render.Ctx Prog :=
  let c := R.ctxAt v
  { c with strip := if (parseViewSpec v).base == "math" && (parseViewSpec v).opts.any (· == ("names", "full")) then #[]
      else c.strip }

/-- The transcript at a view: the same judgements, in the view's context. -/
def Transcript.view (R : Transcript) (v : View) : Transcript := { R with ctx := viewCtx R v }

theorem view_env (R : Transcript) (v : View) : (R.view v).env = R.env := rfl

theorem view_problems (R : Transcript) (v : View) : (R.view v).ctx.problems = some Prog.problemsCell :=
  R.ctxAt_problems v

theorem view_atoms (R : Transcript) (v : View) : (R.view v).ctx.atoms = none := R.ctxAt_atoms v

/-- A part printed, as a function of the transcript; the empty document when
the printing fails (the view then fails, and the model has no rendering
to be true of). -/
def print (R : Transcript) (p : Part) : Layout.Doc :=
  (eval R (printPart p)).toOption.getD default

/-- The notation a transcript gives: the validator as the notation module
states it, each part printed by the renderer in the transcript's context, and the series
comma as the context has it. -/
def Notation.ofTranscript (R : Transcript) (V : SpliceModel.Validator Part) : SpliceModel.Notation Part :=
  { V with print := print R, series := R.ctx.seriesComma }

/-- The notation the transcript gives at each view: the validator at the view,
and each part printed by the renderer in the view's context. -/
def Notation.ofRules (R : Transcript) (V : View → SpliceModel.Validator Part) : View → SpliceModel.Notation Part :=
  fun v => Notation.ofTranscript (R.view v) (V v)

/-- What a key states: a declaration, by its constant; a group of rules
(`latex_group`), by the constructors it collects under its title; or a
display (`latex_display`), by the declarations it shows as clauses or as a
grammar. A group or a display states what its members state, and the
extractor hashes them together (`Entry.groupEntry`). -/
inductive Stmt where
  /-- a declaration, with the options its entry adds to every view of it
  (`latex_entry … with …`, `projectEntries`) -/
  | decl (c : ConstantInfo) (extra : Array (String × String))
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

/-- A view's spec as the export reads it for a statement: the view's own
options, then those its entry adds but `names`, which is the view's alone
(`Driven.viewAct`), so that the context a view prints in is the view's
(`viewCtx`). -/
def specOf (v : View) (extra : Array (String × String)) : ViewSpec :=
  let sp := parseViewSpec v
  { sp with opts := sp.opts ++ extra.filter (·.1 != "names") }

/-- An entry's options leave `names` as the view sets it. -/
theorem specOf_names (v : View) (extra : Array (String × String)) :
    (specOf v extra).opts.any (· == ("names", "full")) = (parseViewSpec v).opts.any (· == ("names", "full")) := by
  simp only [specOf, Array.any_append]
  have : (extra.filter (·.1 != "names")).any (· == ("names", "full")) = false := by
    rw [Array.any_eq_false]
    intro i hi
    have hm := Array.getElem_mem hi
    rw [Array.mem_filter] at hm
    simp only [bne_iff_ne, ne_eq] at hm
    simp only [beq_iff_eq]
    intro h
    exact hm.2 (by rw [h])
  rw [this, Bool.or_false]

/-- The options an entry adds to its views. -/
def Stmt.extra : Stmt → Array (String × String)
  | .decl _ extra => extra
  | _ => #[]

/-- A view's spec for a statement. -/
def Stmt.spec (S : Stmt) (v : View) : ViewSpec := specOf v S.extra

/-- What the `math` view says of a declaration under a view's options
(`mathPartsWith`, with the view's options parsed). -/
def mathOf (v : View) (c : ConstantInfo) (extra : Array (String × String)) : RenderIn Prog (Layout.Math Part) :=
  mathPartsWith c (specOf v extra).opts

/-- What the `prose` view says of a declaration under a view's options
(`proseParts`, with `items=list` and `unfold` read off the options as
`Views.proseView` reads them). -/
def proseOf (v : View) (c : ConstantInfo) (extra : Array (String × String)) :
    RenderIn Prog (Layout.Prose Part (Layout.Math Part)) :=
  proseParts c ((specOf v extra).opts.any (· == ("items", "list"))) ((specOf v extra).opts.any (·.1 == "unfold"))

/-- Constructors selected by a spec's `include` and `exclude`. -/
def selectedCtors (sp : ViewSpec) (cs : Array Name) : Array Name :=
  selectCtors cs (sp.opt "include") (sp.opt "exclude")

/-- The constructors a `rules` view of a statement shows, selected as the
extractor selects them (`Driven.viewAct`): an inductive's constructors, a
constructor on its own, or a group's, under the view's `include` and
`exclude`; none of an inductive without constructors, of any other
declaration, or of a display. -/
def rulesCtors (v : View) : Stmt → Option (Array Name)
  | .decl (.inductInfo i) extra => if i.ctors.isEmpty then none else some (selectedCtors (specOf v extra) i.ctors.toArray)
  | .decl (.ctorInfo ci) extra => some (selectedCtors (specOf v extra) #[ci.name])
  | .decl _ _ => none
  | .group g => some (selectedCtors (specOf v #[]) g.ctors)
  | .display _ => none

/-- The computation the extractor runs for a view outside the model's
anatomy that the transcript answers (`Driven.viewAct`): the `clauses` view of
a declaration or of a display, and the `grammar` view of a declaration (of
its type, or with `display` of the declaration as a display's member) or
of a display. Each runs isolated (`Host.isolated`), so its answer is a
function of the record. None for any other view, or for a group. -/
def otherRun (v : View) : Stmt → Option (RenderIn Prog String)
  | .decl c extra =>
    match (parseViewSpec v).base with
    | "clauses" =>
      some (clausesView #[c.name] (specOf v extra).types ((specOf v extra).opt "include") ((specOf v extra).opt "exclude"))
    | "grammar" =>
      if (specOf v extra).opts.any (·.1 == "display") then
        some (displayGrammarView #[c.name] ((specOf v extra).opt "include") ((specOf v extra).opt "exclude"))
      else some (grammarView c ((specOf v extra).opt "include") ((specOf v extra).opt "exclude"))
    | _ => none
  | .display ds =>
    match (parseViewSpec v).base with
    | "clauses" => some (clausesView ds (specOf v #[]).types ((specOf v #[]).opt "include") ((specOf v #[]).opt "exclude"))
    | "grammar" => some (displayGrammarView ds ((specOf v #[]).opt "include") ((specOf v #[]).opt "exclude"))
    | _ => none
  | .group _ => none

/-- What the `clauses` view says of a statement under a view's options
(`clausesParts`, with the view's options read as `otherRun` reads them): of
a declaration, or of a display's declarations; nothing of a group. -/
def clausesOf (v : View) : Stmt → Option (RenderIn Prog (List (Layout.Clause Part)))
  | .decl c extra =>
    some (clausesParts #[c.name] (specOf v extra).types ((specOf v extra).opt "include") ((specOf v extra).opt "exclude"))
  | .display ds =>
    some (clausesParts ds (specOf v #[]).types ((specOf v #[]).opt "include") ((specOf v #[]).opt "exclude"))
  | .group _ => none

/-- What the `grammar|display` view says of a statement under a view's
options (`displayGrammarParts`, with the view's options read as `otherRun`
reads them): of a declaration shown with `display`, or of a display's
types; nothing of a declaration in the plain `grammar` view, or of a group. -/
def grammarOf (v : View) : Stmt → Option (RenderIn Prog (List (Layout.Production Part)))
  | .decl c extra =>
    if (specOf v extra).opts.any (·.1 == "display") then
      some (displayGrammarParts #[c.name] ((specOf v extra).opt "include") ((specOf v extra).opt "exclude"))
    else none
  | .display ds => some (displayGrammarParts ds ((specOf v #[]).opt "include") ((specOf v #[]).opt "exclude"))
  | .group _ => none

/-- The bases of the views the model computes over the transcript: the five the
anatomy reads (`otherRun` runs the `clauses` and `grammar` views, of which
`clausesOf` and `grammarOf` say the parts; the plain `grammar` view has
none, and `otherRun` renders it). -/
def modelled : List String := ["math", "prose", "rules", "clauses", "grammar"]

/-- The development the transcript gives: the statements are Lean's constants,
and the titles' groups and displays, and what each view says of one is the
extractor's gatherer run over the transcript in the view's context, under the
view's options: the prose and math views say nothing of a title, the rules
view shows a group's constructors, the clauses view a declaration's
equations or a display's (`clausesOf`), the `grammar|display` view a
type's rows or a display's (`grammarOf`). A view outside the anatomy renders as
the extractor's own view run over the transcript (`otherRun`: the plain
`grammar` view), or, for the views the model does not compute, as the exporter
wrote it (`Meta.others`). -/
def Development.ofEnv (E : Meta) (R : Transcript) (width : Nat) : SpliceModel.Development :=
  { Stmt := Stmt, kind := E.kind, stmt := E.stmt, trusted := E.trusted, hash := E.hash, sig := E.sig,
    Part := Part,
    gather := fun v S => match S with
      | .decl c extra => (eval (R.view v) (proseOf v c extra)).toOption
      | _ => none,
    ctors := fun v S => (rulesCtors v S).bind fun cs => (eval (R.view v) (rulesParts cs)).toOption.bind rulesOf,
    math := fun v S => match S with
      | .decl c extra => (eval (R.view v) (mathOf v c extra)).toOption
      | _ => none,
    clauses := fun v S => (clausesOf v S).bind fun x => (eval (R.view v) x).toOption,
    grammar := fun v S => (grammarOf v S).bind fun x => (eval (R.view v) x).toOption,
    width,
    other := fun v S => match otherRun v S with
      | some x => (eval (R.view v) x).toOption.map fun t => [.gen t]
      | none => if (parseViewSpec v).base ∈ (["clauses", "grammar"] : List String) then none else E.others v S }

end Imprimatur.Model
