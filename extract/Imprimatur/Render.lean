/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean
import Imprimatur.Timing
import Imprimatur.ValidationLog
import Imprimatur.Doc
import Imprimatur.Trust
import Imprimatur.TeX
import Imprimatur.Notation
import Imprimatur.Commands
import Imprimatur.Compat
import Imprimatur.Views.Lean
import Imprimatur.Requests
import Imprimatur.Validate
import Imprimatur.Denote
import Imprimatur.Record
import Imprimatur.Gather
import Imprimatur.Typing
import Imprimatur.Skeleton
import Imprimatur.ReadCheck
import Imprimatur.Synonyms
import Imprimatur.Judgements

/-!
# Rendering expressions as mathematics

`render` turns an expression into a `Doc` (DESIGN §7.1, §7.2):

1. **A notation rule,** if one matches. The rules tried, in order:
   - rules of the requested variant;
   - the project's rules;
   - the packs' rules.

   Within each group, the most specific pattern wins, and declaration order
   breaks ties. A rule's template is filled with the renderings of its
   variables. A variable inside braces needs no parentheses; one at the top
   level needs the rule's precedence (following its associativity).
2. **Built-in forms:**
   - `∀` (bounded `∀ x ∈ s` when it can), `∃`, implication and `λ`;
   - a constant applied to arguments, rendered as a named function of its
     explicit arguments, so notation still applies inside them;
   - variables, under the paper's metavariable names (`latex_metavar`, and
     subscripts for trailing digits);
   - literals and sorts.
3. **Lean's delaborator,** for anything else (`match`, `let`, …), in monospace.

When the context asks for it (`problems`), each formula a view renders is
read back (DESIGN §18.4, `Imprimatur.Validate`): the renderer logs the atoms
it writes (variables, literals, constants without notation), and the
formula must parse, in the grammar of the notation in scope, as exactly one
expression. Two variables that print alike are reported too.

Rendering is written over a host (`Host`, docs/verified-extraction.md,
phase D): what it asks of Lean is a class of operations, Lean's judgements
and its local context among them, and `RenderIn m` is the renderer's monad
over any host `m`. The extractor renders in `RenderM`, over `MetaM`, whose
instance is at the end of this module; a model renders over a pure host,
with the judgements as its parameters.
-/

namespace Imprimatur.Render

open Lean Meta

/-- What a view rendered, for the views that index the document: a notation
rule that fired, a category's metavariable that appeared, or a declaration a
view displayed (a grammar's type, a definition). Each is tagged with the key
of the block. -/
inductive IndexEvent where
  /-- A notation rule fired. -/
  | rule (key : String) (r : NotationRule)
  /-- A variable printed as the metavariable of the category of `ty`. -/
  | category (key : String) (ty : Name)
  /-- The block displays the declaration `n`. -/
  | shows (key : String) (n : Name)
  /-- A metavariable convention hid a premise of predicate `pred`, and
  printed the variable it constrains as `tex` (DESIGN §7.6). -/
  | convention (key : String) (pred : Name) (tex : String)
  deriving Inhabited

/-- The events of an export, in the order the blocks were rendered. The
views that index the document are rendered after all the others. -/
initialize indexEvents : IO.Ref (Array IndexEvent) ← IO.mkRef #[]

/-- No invisible coercion above. -/
def noChain : Validate.Chain := { visited := [], cast := false, count := none }

/-- A rule's production as an invisible coercion, with its hole's sort:
what the reader's chain rule is decided by (`Validate.Chain.allows`). -/
def coercionOf (r : NotationRule) : Option (Validate.Prod × String) :=
  match Validate.ofRule r with
  | some p => if p.coercion then match p.syms with | [.hole s' _] => some (p, s') | _ => none else none
  | none => none

/-- A mutable cell of the host: a reference in Lean (`Cell.ofRef`), a slot of
the state in a pure host. The renderer's logs (the rules used, a formula's
atoms, the problems found) live in cells, so that the context is data of
the host's monad and nothing else. -/
structure Cell (m : Type → Type) (α : Type) where
  /-- Its contents. -/
  get : m α
  /-- Update its contents. -/
  modify : (α → α) → m Unit

/-- A host's cell, seen from a reader over the host. -/
def Cell.lift {m : Type → Type} {ρ α : Type} (c : Cell m α) : Cell (ReaderT ρ m) α :=
  { get := fun _ => c.get, modify := fun f _ => c.modify f }

/-- A cell over a reference. -/
def Cell.ofRef {m : Type → Type} [MonadLiftT IO m] {α : Type} (r : IO.Ref α) : Cell m α :=
  { get := monadLift (r.get : IO α), modify := fun f => monadLift (r.modify f : IO Unit) }

/-- A matcher's application, as the renderer reads a `case`: what Lean's
`MatcherApp` says of it that the rendering uses. -/
structure Matcher where
  /-- The matcher's parameters. -/
  params : Array Expr
  /-- The discriminants. -/
  discrs : Array Expr
  /-- The alternatives, each a λ over its pattern's variables. -/
  alts : Array Expr
  /-- The arguments after the alternatives. -/
  remaining : Array Expr
  deriving Inhabited

/-- What rendering asks of its host (docs/verified-extraction.md, phase D):
Lean's local context, for the judgements and its printer (the renderer's
own scope is the context's); the judgements themselves, `E ⊢ t : Prop`,
`E ⊢ e : τ` and `E ⊢ a ≡ b`, which the readings off the term fall back
to; the elaboration of a reading (`denote`, `wellTyped`, `agrees`), which
validation asks of; Lean's printer and matcher; and the extractor's logs
and clocks. Lean's host is `instHostMetaM`, at the end of this module; a
model's host answers the judgements from its parameters and keeps the
logs as state. -/
class Host (m : Type → Type) [Monad m] where
  /-- A fresh cell for a formula's atoms. -/
  atomsCell : m (Cell m (Array Atom))
  /-- A fresh cell for the binders a matcher opens. -/
  openedCell : m (Cell m (Array (FVarId × Name × Expr)))
  /-- Run a computation on its own: in a pure host, in the transcript's own
  world from empty logs, its logs appended after, so that what it returns
  is a function of the transcript and the computation alone; in Lean, the
  computation itself. -/
  isolated {α : Type} : m α → m α
  /-- Run a computation as one that keeps the problems: in Lean, the
  computation itself; in a pure host, the computation, with the problems
  after it taken as those before it, then those it added, after them, which
  is what the computation leaves when it only adds problems, as the
  renderer does. The problems before a framed computation are a prefix of
  those after by definition. -/
  framed {α : Type} : m α → m α
  /-- Open a local of type `t` and continue under it. -/
  withLocal {α : Type} : Name → BinderInfo → Expr → (Expr → m α) → m α
  /-- Rename locals and continue. -/
  withRenamed {α : Type} : Array (FVarId × Name) → m α → m α
  /-- A local's name, when the host has it. -/
  localName? : FVarId → m (Option Name)
  /-- A local's type, likewise. -/
  localType? : FVarId → m (Option Expr)
  /-- A local's binder info, likewise. -/
  localBinderInfo? : FVarId → m (Option BinderInfo)
  /-- A term with its metavariables instantiated. -/
  instantiate : Expr → m Expr
  /-- Run; `none` on failure. -/
  attempt {α : Type} : m α → m (Option α)
  /-- Run under the budget a formula has (Lean's heartbeats and recursion
  depth); the error on failure. -/
  guard {α : Type} : m α → m (Except String α)
  /-- The judgement `E ⊢ t : Prop`. -/
  isProp : Expr → m Bool
  /-- The judgement `E ⊢ e : τ`: the type inferred. -/
  inferType : Expr → m Expr
  /-- The judgement `E ⊢ a ≡ b`, with reducible definitions unfolded. -/
  defEqR : Expr → Expr → m Bool
  /-- Whether a term is a proof. -/
  isProof : Expr → m Bool
  /-- The sort key of a type (`Notation.sortKey`), by elaboration. -/
  typeKey : Expr → m String
  /-- The printer, for a subterm nothing renders and a tooltip's type, with
  the namespaces given stripped, as text broken at `width` (Lean's default
  width, as `toString` of a `Format` breaks); `explicit` shows what is
  implicit (debug output). -/
  print : Array Name → Expr → (explicit : Bool := false) → (width : Nat := 120) → m String
  /-- The matcher, for a `case`: the application and the types of its
  equations, which the branches are read from. -/
  matcher : Expr → m (Option (Matcher × Array Expr))
  /-- Whether a term is a matcher's application. -/
  isMatcherApp : Expr → m Bool
  /-- The module a constant is declared in. -/
  moduleOf? : Name → m (Option Name)
  /-- Whether a subterm is a literal pattern's term (`MatchHost.lit`). -/
  litEq : Expr → Expr → m Bool
  /-- A rule's signature against a match (`Pat.signatureMismatch`,
  docs/notation-types.md): what fails, by the types inferred. -/
  signatureMismatch : Pat → Array (Name × Expr) → Expr → m (Option String)
  /-- A synonym's equation (`Imprimatur.Synonyms`) opened afresh and applied. -/
  applyEquation : AbstractMVarsResult → Array Expr → m Expr
  /-- A reading's denotation at the type expected (`Denote.run`). -/
  denote : Array NotationRule → Array Atom → Validate.Reading → Option Expr → m (Except String Denote.Denotation)
  /-- Whether a denotation is well typed at the type expected (`Denote.wellTyped`). -/
  wellTyped : Expr → Array MVarId → Option Expr → m Bool
  /-- Whether a denotation is the formula, up to what the notation leaves
  implicit (`Denote.agrees`). -/
  agrees : Expr → Denote.Denotation → m Bool
  /-- The holes of a denotation the text left open (`openHoles`). -/
  openHoles : Expr → m (Array MVarId)
  /-- A metavariable's type. -/
  mvarType? : MVarId → m (Option Expr)
  /-- Record a formula for the audit (`Record.record`): its TeX, how much
  is shown, the verdict, the part and the part as read, the denotation,
  whether it agrees, and the skeleton. -/
  record : String → Nat → String → Expr → Expr → Option Expr → Bool → Option Expr → m (Except String Unit)
  /-- An event for the views that index the document. -/
  event : IndexEvent → m Unit
  /-- The clock, in milliseconds, for the timing log. -/
  now : m Nat
  /-- The heartbeats so far, for the statistics. -/
  heartbeats : m Nat
  /-- Whether a debug variable (`IMPRIMATUR_VALIDATE_DEBUG`) is set to `1`. -/
  flag : String → m Bool
  /-- Debug output. -/
  eprintln : String → m Unit
  /-- A step of a denotation, traced under `IMPRIMATUR_DENOTE_TRACE`. -/
  trace : m String → m Unit
  /-- Whether the readings are compared with the judgements (`ReadCheck.on`). -/
  checking : m Bool
  /-- Count a reading: its kind, whether it was decided from the term,
  whether against the judgement, and what (`ReadCheck.note`). -/
  note : String → Bool → Bool → String → m Unit
  /-- Mark the time under a name, for the timing and validation logs: the
  host keeps the clock, so that no reading of it reaches the computation,
  whose answer is then a function of the transcript alone (docs/verified-extraction.md,
  phase H). -/
  mark : String → m Unit
  /-- A timing event, when timing is on (`Timing.event`): its time since the
  mark `since`, and each span `(field, from, to)` the time between two
  marks (`now` the time of the event), added to the fields by the host. -/
  timing : String → String → List (String × String × String) → List (String × Json) → m Unit
  /-- Whether the validation log is on (`ValidationLog.on`). -/
  logging : m Bool
  /-- A validation log event (`ValidationLog.event`), with the spans as
  `timing` adds them. -/
  log : List (String × String × String) → List (String × Json) → m Unit
  -- The development's metadata, which the views ask for: data in a model.
  /-- A constant's docstring. -/
  docString? : Name → m (Option String)
  /-- The types of a definition's equation lemmas (`getEqnsFor?`), which
  Lean generates on demand. -/
  eqnTypes? : Name → m (Option (Array Expr))
  /-- Whether a definition is recursive, or a helper the elaborator
  generates (`Trust.isRecursive`, `Trust.isAux`). -/
  auxiliary : Name → m Bool
  /-- A term with its head definition unfolded once (`Meta.delta?`). -/
  delta? : Expr → m (Option Expr)
  /-- Whether a type ends in `Prop`, with definitions unfolded. -/
  endsInProp : Expr → m Bool
  /-- A rule's signature (`Pat.signature`): the type its pattern
  elaborates to, with its universe parameters. -/
  signature : Pat → m (Option (Expr × Array Name))
  /-- A type as Lean prints it, as code (`Views.renderLines`) and as one
  line of text, with the namespaces given stripped and the names given
  bound. -/
  typeCode : Array Name → Expr → Array String → m (String × String)
  /-- The constants a notation file declares (`Compat.notationSources`),
  which no module holds. -/
  notationConsts : m (Array Name)
  /-- The events so far, for the views that index the document (`event`). -/
  events : m (Array IndexEvent)
  /-- Fail with a message: a view's error. -/
  fail {α : Type} : String → m α

/-- What rendering needs: data, and the host's cells for its logs. -/
structure Ctx (m : Type → Type) where
  /-- The rules, project first, then packs. -/
  rules : Array NotationRule
  /-- Metavariable names. -/
  metavars : Array MetavarRule
  /-- The notation variant asked for. -/
  variant : Option String := none
  /-- Namespaces left out of constant names. -/
  strip : Array Name := #[]
  /-- The rules used so far, by `origin: template` (for tests). -/
  used : Cell m (Array String)
  /-- Renderings of particular variables, from metavariable conventions. -/
  overrides : Array (FVarId × String) := #[]
  /-- The variables a metavariable convention names, each with the predicate
  its hidden premise puts it in (`IsValue` for `IsValue v`): the prose view
  binds such a variable in the predicate, not in its type, so that the
  premise the convention hides is still said (DESIGN §7.6). -/
  ranges : Array (FVarId × Expr) := #[]
  /-- `latex_style names := raw`: binder names are written as they are. -/
  rawVars : Bool := false
  /-- `latex_style applied_variables := call`: `f(a)(b)` for an applied variable. -/
  callVars : Bool := false
  /-- `latex_style applied_variables := subscript`: `f_{a, b}` for an applied variable. -/
  subscriptVars : Bool := false
  /-- `latex_style pattern_matching := cases`: a `match` as a case analysis. -/
  casesMatch : Bool := false
  /-- `latex_style lists := literal`: a list literal is written `[a, b]`. -/
  listLiterals : Bool := false
  /-- `latex_style grammar_lists`: how a grammar writes a constructor's
  argument that is a list of a category: `dots` (`rd_1, \dots, rd_n`),
  `overline` (`\overline{rd}`) or `names` (the binder's name). -/
  grammarLists : String := "dots"
  /-- `latex_style series_comma := on`: a sentence's list of three or more has
  a comma before its last item, `x, y, and z`. -/
  seriesComma : Bool := false
  /-- Rendering a `case`'s patterns: a constructor a rule writes as its bare
  argument (`Sum.inl i` as `i`) is shown, since it is what the case tests. -/
  inPattern : Bool := false
  /-- Whether a rule's own text is wrapped in `\LeanRef{constant}{…}`, which
  `imprimatur.sty` links to the constant's row in the index of notation
  (docs/constant-types.md). Off under `latex_style links := off`, and for
  the views that index the document, whose rows are the targets. -/
  links : Bool := true
  /-- Whether a variable's name is wrapped in `\LeanVar{type}{name}`, its
  type the tooltip (docs/variable-types.md). Off under `latex_style
  variable_types := off`, and with `links`. -/
  variableTypes : Bool := true
  /-- The document's index of notation lists the packs' rules too
  (`packs=true`), so a pack rule's symbols have a row to link to. -/
  packLinks : Bool := false
  /-- The document's blocks and labels, for views that index it. -/
  document : DocumentInfo := {}
  /-- The key being rendered, as the document writes it. -/
  key : String := ""
  /-- The view being rendered (`math`, `rules`, …), for the timing log. -/
  view : String := ""
  /-- The project's root, for source locations. -/
  root : System.FilePath := "."
  /-- The modules the document imports: the project's, whose first
  components tell its constants from the library's. -/
  imports : Array Name := #[]
  /-- Where to report formulas that do not read back faithfully, when they
  are to be checked (DESIGN §18.4). -/
  problems : Option (Cell m (Array String)) := none
  /-- Check each rule that fires against its signature and its sorts
  (docs/notation-types.md, properties 1 and 2), reporting what fails. -/
  checkSignatures : Bool := false
  /-- The atoms written in the formula being rendered. -/
  atoms : Option (Cell m (Array Atom)) := none
  /-- The binders the renderer has opened, outermost first: each variable's
  id, its name as the text writes it, and its type. The renderer's view of
  the local context (docs/verified-extraction.md, phase D): what it reads
  of a variable comes from here; Lean's local context, opened alongside,
  serves validation's judgements and Lean's printer. -/
  scope : Array (FVarId × Name × Expr) := #[]
  /-- The environment's view (`Imprimatur.Gather.Env`), taken once: what the
  readings of types and propositions consult. -/
  env : Gather.Env := { find? := fun _ => none }
  /-- The coercion functions, Lean's and the notation's (`Skeleton.coercions`). -/
  coe : Name → Option (Nat × Nat) := fun _ => none
  /-- The grammar categories (`latex_category`): each type with its metavariable. -/
  categories : Array (Name × String) := #[]
  /-- How strictly the categories' metavariables are read (`latex_style
  categories`): `loose`, `unique` (a metavariable stands for one type) or
  `strict` (and a variable of a category's type is written with its
  metavariable). -/
  categoriesStyle : String := "loose"
  /-- The synonym rules' equations (`Imprimatur.Synonyms`), computed once
  per notation by the host and applied by `normalise`. -/
  synonyms : Array (NotationRule × AbstractMVarsResult) := #[]
  /-- The synonym rules' templates read back (`Imprimatur.Synonyms`), for a
  reading that is ill typed as read. -/
  synonymTemplates : Array (NotationRule × Validate.Reading) := #[]
  /-- The premise conventions (`latex_convention`, DESIGN §7.6). -/
  conventions : Array PremiseConvention := #[]
  /-- The styles of the `rules` views (`latex_rules_style`). -/
  rulesStyles : Array RulesStyle := #[]
  /-- The rules' labels (`latex_rule_label`). -/
  ruleLabels : Array (Name × String) := #[]
  /-- The arguments a category's type is shown applied to (`latex_category T A => "m"`). -/
  categoryArgs : Array (Name × Array Name) := #[]
  /-- Record each formula read back for the audit (`Imprimatur.Record`). -/
  record : Bool := true
  /-- The grammar of the notation in scope (`Validate.notationGrammar`),
  built once for the formulas a view renders. -/
  grammar : Option Validate.Grammar := none
  /-- The chain of invisible coercions above the term being rendered: a
  coercion is hidden only when the reader's chain rule allows it there, so
  that every chain the renderer hides is one the reader reads
  (docs/coercion-chains.md, route A). Any other form starts a new chain. -/
  chain : Validate.Chain := noChain
  /-- How much of what the notation hides is shown, for a formula whose
  text with it hidden denoted another term than the formula (`validate`;
  docs/verified-extraction.md, phase A): at 1, a cast as `(x : τ)` where
  `x` is no numeral, and an `∃` binder with its type; at 2, the casts of
  numerals too. -/
  explicit : Nat := 0

/-- The renderer's monad over a host: a reader of its context. -/
abbrev RenderIn (m : Type → Type) := ReaderT (Ctx m) m

/-- The renderer's monad in the extractor: over Lean's host (`instHostMetaM`). -/
abbrev RenderM := RenderIn MetaM

instance instNonemptyMonad {m : Type → Type} [Monad m] {α : Type} [Nonempty α] : Nonempty (m α) :=
  ⟨pure Classical.ofNonempty⟩

instance {m : Type → Type} [Monad m] {α : Type} [Nonempty α] : Nonempty (RenderIn m α) :=
  ⟨fun _ => pure Classical.ofNonempty⟩

/-- A reader over a host is a host: each operation runs in the host, with
the context passed along, so that the renderer's code asks the host
directly. -/
instance {m : Type → Type} [Monad m] [Host m] : Host (RenderIn m) where
  atomsCell := fun _ => do return Cell.lift (← Host.atomsCell)
  openedCell := fun _ => do return Cell.lift (← Host.openedCell)
  isolated x := fun c => Host.isolated (x c)
  framed x := fun c => Host.framed (x c)
  withLocal n bi t k := fun c => Host.withLocal n bi t fun x => k x c
  withRenamed rs k := fun c => Host.withRenamed rs (k c)
  localName? f := fun _ => Host.localName? f
  localType? f := fun _ => Host.localType? f
  localBinderInfo? f := fun _ => Host.localBinderInfo? f
  instantiate e := fun _ => Host.instantiate e
  attempt x := fun c => Host.attempt (x c)
  guard x := fun c => Host.guard (x c)
  isProp t := fun _ => Host.isProp t
  inferType e := fun _ => Host.inferType e
  defEqR a b := fun _ => Host.defEqR a b
  isProof e := fun _ => Host.isProof e
  typeKey t := fun _ => Host.typeKey t
  print strip e explicit width := fun _ => Host.print strip e explicit width
  matcher e := fun _ => Host.matcher e
  isMatcherApp e := fun _ => Host.isMatcherApp e
  moduleOf? n := fun _ => Host.moduleOf? n
  litEq e v := fun _ => Host.litEq e v
  signatureMismatch p bs e := fun _ => Host.signatureMismatch p bs e
  applyEquation ab args := fun _ => Host.applyEquation ab args
  denote rules atoms r τ := fun _ => Host.denote rules atoms r τ
  wellTyped e insts τ := fun _ => Host.wellTyped e insts τ
  agrees e d := fun _ => Host.agrees e d
  openHoles e := fun _ => Host.openHoles e
  mvarType? h := fun _ => Host.mvarType? h
  record tex explicit verdict e e' den agreed skeleton := fun _ =>
    Host.record tex explicit verdict e e' den agreed skeleton
  event ev := fun _ => Host.event ev
  now := fun _ => Host.now
  heartbeats := fun _ => Host.heartbeats
  flag name := fun _ => Host.flag name
  eprintln s := fun _ => Host.eprintln s
  trace msg := fun c => Host.trace (msg c)
  checking := fun _ => Host.checking
  note kind decided against what := fun _ => Host.note kind decided against what
  mark name := fun _ => Host.mark name
  timing kind since spans fields := fun _ => Host.timing kind since spans fields
  logging := fun _ => Host.logging
  log spans fields := fun _ => Host.log spans fields
  docString? n := fun _ => Host.docString? n
  eqnTypes? n := fun _ => Host.eqnTypes? n
  auxiliary n := fun _ => Host.auxiliary n
  delta? e := fun _ => Host.delta? e
  endsInProp t := fun _ => Host.endsInProp t
  signature p := fun _ => Host.signature p
  typeCode strip ty params := fun _ => Host.typeCode strip ty params
  notationConsts := fun _ => Host.notationConsts
  events := fun _ => Host.events
  fail msg := fun _ => Host.fail msg

variable {m : Type → Type} [Monad m] [Host m]

/-- Run; `none` on failure (`Host.attempt`). -/
def attempt {α : Type} (x : RenderIn m α) : RenderIn m (Option α) := fun c => Host.attempt (x c)

/-- Run under a formula's budget (`Host.guard`). -/
def budgeted {α : Type} (x : RenderIn m α) : RenderIn m (Except String α) := fun c => Host.guard (x c)

/-- Count a reading, as `ReadCheck.note` does, through the host. -/
def noteRead (kind : String) (decided : Bool) (against : Bool := false) (what : String := "") : m Unit :=
  Host.note kind decided against what

/-- A constant's declaration, from the environment's view; a view's error
when there is none. -/
def constInfo (n : Name) : RenderIn m ConstantInfo := do
  match (← read).env.find? n with
  | some ci => return ci
  | none => Host.fail s!"unknown constant '{n}'"

/-- The environment's view as the renderer has it (`Ctx.env`), with the
scope's variables' types (`Ctx.scope`). -/
def ctxEnv : RenderIn m Gather.Env := do
  let c ← read
  return { c.env with fvarType? := fun f => (c.scope.find? (·.1 == f)).map (·.2.2) }

/-- A variable's name, from the scope. A variable the scope does not hold
(one Lean opened: a matcher's pattern variable) is read from the local
context, and counted as left to Lean. -/
def scopeName (f : FVarId) : RenderIn m Name := do
  match (← read).scope.find? (·.1 == f) with
  | some (_, n, _) => noteRead "scope" true; return n
  | none =>
    noteRead "scope" false
    if ← Host.checking then Host.eprintln s!"read: scope: the name of {mkFVar f} left to Lean, in {(← read).key} ({(← read).view})"
    return (← Host.localName? f).getD f.name

/-- A variable's type, from the scope, likewise. -/
def scopeType (f : FVarId) : RenderIn m Expr := do
  match (← read).scope.find? (·.1 == f) with
  | some (_, _, t) => noteRead "scope" true; return t
  | none =>
    noteRead "scope" false
    if ← Host.checking then Host.eprintln s!"read: scope: the type of {mkFVar f} left to Lean, in {(← read).key} ({(← read).view})"
    return (← Host.localType? f).getD (mkSort .zero)

/-- The names a `case` alternative's variables take (`patternNames`, over
the scope): the alternative's own, where it has one, made distinct from the
names in scope; a variable the branch does not use is `_`. -/
def patternRenames (alt : Expr) (xs : Array Expr) : RenderIn m (Array (FVarId × Name)) := do
  let scope := (← read).scope
  let mut out : Array (FVarId × Name) := #[]
  let mut body := alt
  for x in xs do
    let suggested := if body.isLambda then body.bindingName! else .anonymous
    let unused := body.isLambda && !body.bindingBody!.hasLooseBVar 0
    if body.isLambda then body := body.bindingBody!
    let .fvar id := x | continue
    if unused then
      out := out.push (id, `_)
      continue
    let current ← scopeName id
    let base :=
      if suggested.isAnonymous || suggested.hasMacroScopes || suggested.isInaccessibleUserName
      then current.eraseMacroScopes else suggested
    let taken (n : Name) : Bool :=
      scope.any (fun (f, m, _) => f != id && m == n && !(out.any (·.1 == f))) ||
        out.any (fun (f, m) => f != id && m == n)
    let mut name := base
    let mut i := 1
    while taken name do
      name := base.appendAfter s!"_{i}"
      i := i + 1
    out := out.push (id, name)
  return out

/-- `match y with | pat => rhs`, with `y` a variable: the pattern and the
right-hand side of the one equation of the matcher's application
(`Host.matcher`), continued on with the pattern's variables opened through
`binder`, named as the alternative names them (`patternRenames`, over the
scope and the binders opened so far, `scopeNow`), and renamed through
`rename`. `none` for any other expression. Lean's `leanDestructure`, over
the host. -/
def destructureWith {α : Type} (ctx : Ctx m) (scopeNow : m (Array (FVarId × Name × Expr)))
    (binder : Name → BinderInfo → Expr → (Expr → m (Option α)) → m (Option α))
    (rename : Array (FVarId × Name) → m (Option α) → m (Option α))
    (y e : Expr) (k : Expr → Expr → m (Option α)) : m (Option α) := do
  let some (app, eqnTypes) ← Host.matcher e | return none
  let .fvar yid := y | return none
  unless app.discrs == #[y] && app.alts.size == 1 && app.remaining.isEmpty do return none
  if (app.alts[0]!).containsFVar yid || app.params.any (·.containsFVar yid) then return none
  let some eqn := eqnTypes[0]? | return none
  let nParams := app.params.size
  let opened : Cell m (Array (FVarId × Name × Expr)) ← Host.openedCell
  let binder' : Name → BinderInfo → Expr → (Expr → m (Option α)) → m (Option α) :=
    fun n bi t k' => binder n bi t fun x => do
      opened.modify (·.push (x.fvarId!, n, t))
      k' x
  openTelescope binder' eqn fun body => do
    let some (_, lhs, rhs) := body.eq? | return none
    let args := lhs.getAppArgs
    let some pat := args[nParams + 1]? | return none
    unless rhs.getAppFn == args[nParams + 2]! do return none
    let rhsBody := (app.alts[0]!).beta rhs.getAppArgs
    let scope := ctx.scope ++ (← scopeNow) ++ (← opened.get)
    let renames ← (patternRenames (app.alts[0]!) rhs.getAppArgs).run { ctx with scope }
    rename renames (k pat rhsBody)

/-- The matcher's host for the renderer (`MatchHost`), over the context's
view, with the hooks given for opening and renaming binders, and
`scopeNow`, the binders those hooks have opened so far: a destructuring
through the host's matcher, and the host's literals. -/
def matchHostWith {α : Type} (binder : Name → BinderInfo → Expr → (Expr → m (Option α)) → m (Option α))
    (rename : Array (FVarId × Name) → m (Option α) → m (Option α))
    (scopeNow : m (Array (FVarId × Name × Expr)) := pure #[]) : RenderIn m (MatchHost m α) := do
  let ctx ← read
  return { env := ← ctxEnv, binder, rename, destructure := destructureWith ctx scopeNow binder rename,
           lit := Host.litEq }

/-- The matcher's host for the renderer, its binders opened as the host
opens them. -/
def matchHost {α : Type} : RenderIn m (MatchHost m α) :=
  matchHostWith (fun n bi t k => Host.withLocal n bi t k) (fun rs k => Host.withRenamed rs k)

/-- Record that the block being rendered displays the declaration `n`: a
grammar's type, or a definition. The table of conventions says where each
category's type is shown. -/
def noteShown (n : Name) : RenderIn m Unit := do
  Host.event (.shows (← read).key n)

/-- Unicode subscript digits, and their values. -/
def subscripts : List (Char × Char) :=
  [('₀', '0'), ('₁', '1'), ('₂', '2'), ('₃', '3'), ('₄', '4'), ('₅', '5'), ('₆', '6'), ('₇', '7'),
   ('₈', '8'), ('₉', '9')]

/-- Greek letters, and their macros. -/
def greek : List (String × String) :=
  [("α", "\\alpha"), ("β", "\\beta"), ("γ", "\\gamma"), ("δ", "\\delta"), ("ε", "\\varepsilon"),
   ("ζ", "\\zeta"), ("η", "\\eta"), ("θ", "\\theta"), ("ι", "\\iota"), ("κ", "\\kappa"),
   ("λ", "\\lambda"), ("μ", "\\mu"), ("ν", "\\nu"), ("ξ", "\\xi"), ("π", "\\pi"), ("ρ", "\\rho"),
   ("σ", "\\sigma"), ("τ", "\\tau"), ("υ", "\\upsilon"), ("φ", "\\varphi"), ("χ", "\\chi"),
   ("ψ", "\\psi"), ("ω", "\\omega"), ("Γ", "\\Gamma"), ("Δ", "\\Delta"), ("Θ", "\\Theta"),
   ("Λ", "\\Lambda"), ("Ξ", "\\Xi"), ("Π", "\\Pi"), ("Σ", "\\Sigma"), ("Φ", "\\Phi"),
   ("Ψ", "\\Psi"), ("Ω", "\\Omega"), ("ℓ", "\\ell")]

/-- The TeX of a variable named `n` (DESIGN §7.5, metavariables): a
`latex_metavar` name, or the name with trailing digits as a subscript; a
Greek letter becomes its macro; a name longer than one letter is set in
`\mathit` and escaped, unless `raw` (`latex_style variables := raw`), when
names are written as they are. -/
def varTeX (metavars : Array MetavarRule) (n : Name) (raw : Bool := false) : String :=
  let s := (n.eraseMacroScopes.toString.replace "✝" "")
  -- `_`, a variable nothing uses, is TeX's subscript in any style.
  if s == "_" then "\\_" else
  match metavars.find? (·.name.toString == s) with
  | some m => m.tex
  | none =>
    let cs := s.toList
    let primes := (cs.reverse.takeWhile (· == '\'')).length
    let cs := cs.take (cs.length - primes)
    let digitsRev := cs.reverse.takeWhile fun c => c.isDigit || subscripts.any (·.1 == c)
    let base := String.ofList (cs.take (cs.length - digitsRev.length))
    -- Lean's `a_1`: the underscore only separates the number.
    let base := if !digitsRev.isEmpty && base.endsWith "_" && base.length > 1 then
      (base.dropEnd 1).toString else base
    let digits := String.ofList (digitsRev.reverse.map fun c =>
      ((subscripts.find? (·.1 == c)).map (·.2)).getD c)
    let baseTeX := match metavars.find? (fun m => m.decorated && m.name.toString == base), greek.find? (·.1 == base) with
      | some m, _ => m.tex
      | none, some (_, m) => m
      | none, none =>
        if raw then base
        else if base.length ≤ 1 then TeX.escape base else s!"\\mathit\{{TeX.escape base}}"
    let sub := if digits.isEmpty then "" else s!"_\{{digits}}"
    baseTeX ++ sub ++ String.ofList (List.replicate primes '\'')

/-- The TeX of a variable, under the style in force. -/
def varName (n : Name) : RenderIn m String := do
  let ctx ← read
  return varTeX ctx.metavars n ctx.rawVars

/-- How strictly the categories' metavariables are read
(`latex_style categories`): `loose`, `unique` (a metavariable stands for one
type) or `strict` (and a variable of a category's type is written with its
metavariable). -/
def categoriesStyle : RenderIn m String := return (← read).categoriesStyle

/-- The metavariable of the category a type belongs to: its head's, or, for a
type that unfolds (`abbrev`), the head's of what it unfolds to. -/
def categoryLetter? (ty : Expr) : RenderIn m (Option String) := do
  let cats := (← read).categories
  let of (t : Expr) : Option String := match t.getAppFn with
    | .const h _ => (cats.find? (·.1 == h)).map (·.2)
    | _ => none
  let ty ← Host.instantiate ty
  if let some letter := of ty then return some letter
  -- A type that unfolds (`abbrev`): read with the view, not Lean's `whnfR`.
  return (Typing.whnfR (← ctxEnv) ty).bind of

/-- The decorations of a variable's name: its subscript (from trailing
digits) and its primes, as TeX. -/
def nameDecorations (n : Name) : String :=
  let s := n.eraseMacroScopes.toString.replace "✝" ""
  let cs := s.toList
  let primes := (cs.reverse.takeWhile (· == '\'')).length
  let cs := cs.take (cs.length - primes)
  let digitsRev := cs.reverse.takeWhile fun c => c.isDigit || subscripts.any (·.1 == c)
  let digits := String.ofList (digitsRev.reverse.map fun c =>
    ((subscripts.find? (·.1 == c)).map (·.2)).getD c)
  (if digits.isEmpty then "" else s!"_\{{digits}}") ++ String.ofList (List.replicate primes '\'')

/-- The TeX of a variable of type `ty`. With `latex_style categories :=
strict`, a variable of a category's type is written with the category's
metavariable and its own decorations (`t : Ty` as $\tau$, `t₁` as
$\tau_{1}$), so the reader knows its type from its letter. -/
def varNameT (n : Name) (ty : Expr) : RenderIn m String := do
  if (← categoriesStyle) == "strict" then
    if let some m ← categoryLetter? ty then
      return m ++ nameDecorations n
  varName n

/-- The word a notation template is, when it is one: `\mathit{Context}`,
`\mathsf{Name}`, `\textit{Term}`, or a bare word. -/
def templateWord (t : String) : Option String := Id.run do
  let t := t.trimAscii.toString
  let isWord (w : String) : Bool := !w.isEmpty && w.all fun c => c.isAlphanum || c == ' '
  if isWord t then return some t
  for m in ["\\mathit{", "\\mathrm{", "\\mathsf{", "\\mathbf{", "\\textit{", "\\texttt{", "\\operatorname{"] do
    if t.startsWith m && t.endsWith "}" then
      let w := (t.drop m.length).dropEnd 1 |>.toString
      if isWord w then return some w
  return none

/-- The types the notation writes as one word (`Ctx` as `\mathit{Context}`):
each constant as the document names it, with its word. A tooltip's text is
plain, so it can say the paper's word where the type is one. -/
def wordNotations : RenderIn m (Array (String × String)) := do
  let strip := (← read).strip
  return (← read).rules.filterMap fun r =>
    match r.pat with
    | .app c #[] => (templateWord r.template).map fun w => ((Views.stripName strip c).toString, w)
    | _ => none

/-- Lean's text with each name the notation writes as one word given that
word, and the name in brackets: `Context (Ctx) → Term (Tm) → Prop`, or the
word alone when it is the name (`Bundle`, not `Bundle (Bundle)`). A name
is a maximal run of identifier characters, so `Ty.base` is not `Ty`. -/
def withWords (line : String) (words : Array (String × String)) : String := Id.run do
  if words.isEmpty then return line
  let isId (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.' || c == '\'' || c == '?' || c == '!' ||
    c == '₀' || c == '₁' || c == '₂' || c == '₃' || c == '₄' || c == '₅' || c == '₆' || c == '₇' || c == '₈' || c == '₉'
  let mut out := ""
  let mut run := ""
  for c in line.toList ++ [' '] do
    if isId c then run := run.push c
    else
      unless run.isEmpty do
        out := out ++ match words.find? (·.1 == run) with
          | some (n, w) => if w == n then w else s!"{w} ({n})"
          | none => run
        run := ""
      out := out.push c
  return (out.dropEnd 1).toString

/-- A type as text for a tooltip: Lean's pretty-printing on one line, with
the document's namespaces stripped, the paper's word for a type the
notation writes as one (`withWords`), escaped for TeX. -/
def typeText (ty : Expr) : RenderIn m String := do
  let strip := (← read).strip
  let text ← Host.print strip ty false 100000
  let line := " ".intercalate ((text.splitOn "\n").map (·.trimAscii.toString))
  return TeX.escape (withWords line (← wordNotations))

/-- A variable's name with its type, `\LeanVar{type}{name}`, under
`variable_types` (docs/variable-types.md); the name alone otherwise. -/
def wrapVar (t : String) (ty : Expr) : RenderIn m String := do
  unless (← read).variableTypes do return t
  return s!"\\LeanVar\{{← typeText ty}}\{{t}}"

/-- A variable's name as a document, wrapped (`wrapVar`), at the width of
the name: the wrapper and the type set nothing. -/
def varDoc (t : String) (ty : Expr) : RenderIn m Doc := do
  return .text (← wrapVar t ty) (texWidth t)

/-- The TeX of a constant without notation. -/
def constTeX (strip : Array Name) (n : Name) : String :=
  s!"\\LeanMathConst\{{TeX.escape (Views.stripName strip n).toString}}"

/-- The rules that could render an application of `head`, best first. -/
def candidates (head : Name) : RenderIn m (Array NotationRule) := do
  let ctx ← read
  let rs := ctx.rules.filter (·.head == head)
  -- A stable sort: variant first, then project before packs (already in
  -- order), then specificity.
  let key (r : NotationRule) : Nat × Nat :=
    ((if r.variant.isSome && r.variant == ctx.variant then 0 else if r.variant.isNone then 1 else 2),
     1000 - r.specificity)
  let le (a b : NotationRule) : Bool :=
    let (x1, y1) := key a
    let (x2, y2) := key b
    x1 < x2 || (x1 == x2 && y1 ≤ y2)
  return (rs.toList.mergeSort le).toArray.filter fun r => r.variant.isNone || r.variant == ctx.variant

/-- Whether a notation rule in scope writes `e`: what earns an instance
binder a place among the hypotheses (DESIGN §7.6). -/
def hasRule (e : Expr) : RenderIn m Bool := do
  let .const head _ := e.getAppFn | return false
  for r in ← candidates head do
    if (← (r.tryMatch (← matchHost) e : m _)).isSome then return true
  return false

/-- The fuel the renderer runs with: each step of rendering a term spends
one, and a term's rendering takes a few steps per subterm. The renderer's
functions are total over the fuel (docs/verified-extraction.md, phase F),
and this is more than any term a development states will spend. -/
def maxFuel : Nat := Gather.maxFuel

/-- `k` under local variables of the types `ctx`, each over those before it. -/
def withBinderTypes {α : Type} (ctx : List Expr) (xs : Array Expr) (k : Array Expr → m α) : m α :=
  match ctx with
  | [] => k xs
  | d :: rest => Host.withLocal `x .default (d.instantiateRev xs) fun x => withBinderTypes rest (xs.push x) k

/-- Whether the type `t`, over the binder types `ctx`, is a proposition: the
gatherer's oracle (`Imprimatur.Gather`). Decided from the syntax where that
can be (`Gather.isProp?`), else by Lean's `isProp`, the judgement `E ⊢ t :
Prop`; the counts go to `ReadCheck` under `prop`. -/
def propOracle (env : Gather.Env) (ctx : Array Expr) (t : Expr) : m Bool := do
  let lean : m Bool := withBinderTypes ctx.toList #[] fun xs => Host.isProp (t.instantiateRev xs)
  match Gather.isProp? env ctx t with
  | some b =>
    if ← Host.checking then
      let b' ← lean
      noteRead "prop" true (b != b') s!"the syntax says {b} and Lean says {b'} of {t}"
    else noteRead "prop" true
    return b
  | none =>
    noteRead "prop" false
    if ← Host.checking then Host.eprintln s!"read: prop: left to Lean: {t}"
    lean

/-- The type of `e`, over the binder types `ctx` (outermost first, for a
term under binders it is not instantiated into), read off the term
(`Typing.typeOf`), else Lean's `inferType` under locals of those types; the
counts go to `ReadCheck` under `type`. -/
def typeOracle (env : Gather.Env) (e : Expr) (ctx : Array Expr := #[]) : m Expr := do
  let lean : m Expr := withBinderTypes ctx.toList #[] fun xs => do
    let t ← Host.inferType (e.instantiateRev xs)
    return t.abstract xs
  match Typing.typeOf env ctx e with
  | some t =>
    if ← Host.checking then
      let t' ← lean
      let same ← withBinderTypes ctx.toList #[] fun xs =>
        Host.defEqR (t.instantiateRev xs) (t'.instantiateRev xs)
      noteRead "type" true (!same) s!"the term says {t} and Lean says {t'} of {e}"
    else noteRead "type" true
    return t
  | none =>
    noteRead "type" false
    if ← Host.checking then Host.eprintln s!"read: type: left to Lean: {e}"
    lean

/-- The sort of `e` (`sortKey`), read off the term (`Typing.sortKey` of
`Typing.typeOf`), else by Lean's `inferType`; the counts go to `ReadCheck`
under `sort`. -/
def sortOracle (env : Gather.Env) (e : Expr) : m String := do
  let lean : m String := do return (← Host.attempt (do Host.typeKey (← Host.inferType e))).getD "*"
  match Typing.typeOf env #[] e >>= Typing.sortKey env #[] with
  | some k =>
    if ← Host.checking then
      let k' ← lean
      noteRead "sort" true (k != k') s!"the term says {k} and Lean says {k'} of {e}"
    else noteRead "sort" true
    return k
  | none =>
    noteRead "sort" false
    if ← Host.checking then Host.eprintln s!"read: sort: left to Lean: {e}"
    lean

/-- Whether `e` is a proof: its type, read off the term (`Typing.typeOf`), is
a proposition by its syntax (`Gather.isProp?`); else the host's judgement
(`Host.isProof`). The counts go to `ReadCheck` under `proof`. A proof is
never written, so every argument of an application is asked. -/
def proofOracle (env : Gather.Env) (e : Expr) : m Bool := do
  match Typing.typeOf env #[] e >>= Gather.isProp? env #[] with
  | some b =>
    if ← Host.checking then
      let b' ← Host.isProof e
      noteRead "proof" true (b != b') s!"the term says {b} and Lean says {b'} of {e}"
    else noteRead "proof" true
    return b
  | none =>
    noteRead "proof" false
    if ← Host.checking then Host.eprintln s!"read: proof: left to Lean: {e}"
    Host.isProof e

/-- Whether a chain's operands all have the chain's type, with reducible
definitions unfolded: read off the terms (`Typing.typeOf`, `Typing.whnfR`),
else by Lean's `isDefEq` of the types it infers; the counts go to
`ReadCheck` under `chain`. -/
def chainHomogeneous (env : Gather.Env) (ops : Array Expr) (e : Expr) (ctx : Array Expr := #[]) :
    m Bool := do
  let lean : m Bool := withBinderTypes ctx.toList #[] fun xs => do
    let ty ← Host.inferType (e.instantiateRev xs)
    ops.allM fun o => do Host.defEqR (← Host.inferType (o.instantiateRev xs)) ty
  let read : Option Bool := do
    let ty ← Typing.typeOf env ctx e >>= Typing.whnfR env
    let tys ← ops.mapM fun o => Typing.typeOf env ctx o >>= Typing.whnfR env
    return tys.all (· == ty)
  match read with
  | some b =>
    if ← Host.checking then
      let b' ← lean
      noteRead "chain" true (b != b') s!"the terms say {b} and Lean says {b'} of {e}"
    else noteRead "chain" true
    return b
  | none =>
    noteRead "chain" false
    if ← Host.checking then Host.eprintln s!"read: chain: left to Lean: {e}"
    lean

/-- The hypothesis an instance binder `[C a]` states, if any (DESIGN §7.6):
the class itself when a notation rule writes it (`[Fintype V]` as "V is
finite"); otherwise, for a class in `Prop` with one field and nothing else,
that field's statement (`[NeZero n]` as `n ≠ 0`, `[Fact p]` as `p`), since
the instance is that statement and no more. Any other instance binder,
which fixes structure a paper does not state, is `none`: left out. -/
def instanceHypothesis? (t : Expr) (ctx : Array Expr := #[]) : RenderIn m (Option Expr) := do
  if ← hasRule t then return some t
  let .const c us := t.getAppFn | return none
  -- A structure's one field, and its projection, `C.field`.
  let #[field] := (← read).env.fields c | return none
  let proj := c ++ field
  unless ← propOracle (← ctxEnv) ctx t do return none
  let some projTy ← attempt (typeOracle (← ctxEnv) (mkAppN (mkConst proj us) t.getAppArgs) ctx) | return none
  let projTy := (Typing.whnfR (← ctxEnv) projTy).getD projTy
  let .forallE _ _ body _ := projTy | return none
  -- The statement must not mention the instance itself; the term's outer
  -- binders it may (they are loose variables here).
  if body.hasLooseBVar 0 then return none
  let body := body.lowerLooseBVars 1 1
  return if ← propOracle (← ctxEnv) ctx body then some body else none

/-- Open a binder to render under it: the host's local (validation's
judgements and its printer), and the scope's entry for the renderer. -/
def withBinder {α : Type} (n : Name) (bi : BinderInfo) (t : Expr) (k : Expr → RenderIn m α) : RenderIn m α :=
  fun c => Host.withLocal n bi t fun x => k x { c with scope := c.scope.push (x.fvarId!, n, t) }

/-- Open the binders of a `∀` type, up to `max` of them, each as
`withBinder` does, and continue with the variables and the body
(`forallTelescope`). -/
def withTelescope {α : Type} (ty : Expr) (max : Option Nat) (k : Array Expr → Expr → RenderIn m α)
    (xs : Array Expr := #[]) (fuel : Nat := maxFuel) : RenderIn m α :=
  match fuel with
  | 0 => k xs ty
  | fuel + 1 => do
    if max == some xs.size then return ← k xs ty
    match ty with
    | .forallE n t b bi => withBinder n bi t fun x => withTelescope (b.instantiate1 x) max k (xs.push x) fuel
    | .mdata _ e => withTelescope e max k xs fuel
    | _ => k xs ty

/-- Open the binders of a λ, each as `withBinder` does, and continue with
the variables and the body (`lambdaTelescope`). -/
def withLambdaTelescope {α : Type} (e : Expr) (k : Array Expr → Expr → RenderIn m α)
    (xs : Array Expr := #[]) (fuel : Nat := maxFuel) : RenderIn m α :=
  match fuel with
  | 0 => k xs e
  | fuel + 1 =>
    match e with
    | .lam n t b bi => withBinder n bi t fun x => withLambdaTelescope (b.instantiate1 x) k (xs.push x) fuel
    | .mdata _ e => withLambdaTelescope e k xs fuel
    | _ => k xs e

/-- Rename variables in the scope, and in the host's local context for its
printer. -/
def withRenames {α : Type} (rs : Array (FVarId × Name)) (k : RenderIn m α) : RenderIn m α :=
  let rename (entry : FVarId × Name × Expr) : FVarId × Name × Expr :=
    match rs.find? (·.1 == entry.1) with
    | some (_, n') => (entry.1, n', entry.2.2)
    | none => entry
  fun c => Host.withRenamed rs (k { c with scope := c.scope.map rename })

/-- The matcher's host for a rule's rendering: the host's locals, and a
record of each binder it opens, with its renames, for the scope; `scopeNow`
is what the record says so far. -/
def mkOpener : RenderIn m (MatchHost m Doc × m (Array (FVarId × Name × Expr))) := do
  let opened : Cell m (Array (FVarId × Name × Expr)) ← (Host.openedCell : m _)
  let binder : Name → BinderInfo → Expr → (Expr → m (Option Doc)) → m (Option Doc) :=
    fun n bi t k' => Host.withLocal n bi t fun x => do
      opened.modify (·.push (x.fvarId!, n, t))
      k' x
  let rename : Array (FVarId × Name) → m (Option Doc) → m (Option Doc) := fun rs k' => do
    opened.modify (·.map fun (f, n, t) => match rs.find? (·.1 == f) with
      | some (_, n') => (f, n', t)
      | none => (f, n, t))
    Host.withRenamed rs k'
  return (← matchHostWith binder rename opened.get, opened.get)

/-- Match a rule's pattern and render on a match, the binders the pattern
opened taken into the scope (`mkOpener`). -/
def tryMatchRender (r : NotationRule) (e : Expr) (k : Array (Name × Expr) → RenderIn m (Option Doc)) :
    RenderIn m (Option Doc) := do
  let ctx ← read
  let (host, scopeNow) ← mkOpener
  (r.tryMatchK host e fun bs => do
    let os ← scopeNow
    let scope := ctx.scope ++ os.filter fun (f, _, _) => bs.any fun (_, b) => b.containsFVar f
    (k bs).run { ctx with scope } : m _)

/-- Log an atom of the formula being rendered. -/
def logAtom (tex : String) (sort : String) (isVar : Bool := false) (fvar : Option FVarId := none)
    (name : String := "") (expr : Option Expr := none) : RenderIn m Unit := do
  if let some r := (← read).atoms then r.modify (·.push { tex, sort, isVar, fvar, name, expr })

/-- A metavariable's base: its TeX without trailing primes and subscript, so
`e_{1}'` is `e`. -/
def metavarBase (t : String) : String := Id.run do
  let mut t := t
  while t.endsWith "'" do t := (t.dropEnd 1).toString
  if t.endsWith "}" then
    let parts := t.splitOn "_{"
    if parts.length ≥ 2 then t := "_{".intercalate (parts.dropLast)
  return t

/-- The elements of a list literal: a chain of `List.cons` ending in
`List.nil`. -/
def listLiteral? (e : Expr) (fuel : Nat := maxFuel) : Option (Array Expr) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match e.consumeMData.getAppFnArgs with
    | (``List.nil, #[_]) => some #[]
    | (``List.cons, #[_, a, l]) => (listLiteral? l fuel).map (#[a] ++ ·)
    | _ => none

/-- The sort of an expression, for reading back: read off the term where it
can be (`sortOracle`). -/
def sortOf (e : Expr) : RenderIn m String := do sortOracle (← ctxEnv) e

/-- The sort of what is shown for an argument: a λ over a proof is shown as
its body (`⋂ n ∈ s, f n` is `iInter fun n => iInter fun _ : n ∈ s => f n`),
so its sort is the body's, not the function's from the proof. -/
def shownSortOf (e : Expr) (fuel : Nat := maxFuel) : RenderIn m String :=
  match fuel with
  | 0 => sortOf e
  | fuel + 1 => do
    match e with
    | .lam n t b bi =>
      if ← propOracle (← ctxEnv) #[] t then withBinder n bi t fun x => shownSortOf (b.instantiate1 x) fuel
      else sortOf e
    | _ => sortOf e

/-- Check a rule that fires against what it says of itself
(docs/notation-types.md): its signature holds of the match (property 1,
`Pat.signatureMismatch`), and the sorts it is read back at are those of
its fillers and its result (property 2), as the parser will ask: each
hole's sort under the type variables the fillers before it bound, and the
rule's sort of the whole. What fails is a warning of the export
(`imprimatur-export: warning: signature: …`). -/
def checkRule (r : NotationRule) (bs : Array (Name × Expr)) (e : Expr) : RenderIn m Unit := do
  let report (what : String) : RenderIn m Unit := do
    Host.eprintln s!"imprimatur-export: warning: signature: {(← read).key}: {r.origin}: {r.template}: {what}"
  if let some what ← Host.signatureMismatch r.pat bs e then report what
  let A := Validate.leanSorts
  let hidden := r.hides.map (·.1)
  let mut env : Validate.Env := #[]
  for (v, so) in r.holeSorts do
    if hidden.contains v || r.pat.binderVars.contains v then continue
    let some (_, b) := bs.find? (·.1 == v) | continue
    let found ← shownSortOf b
    let want := A.expected env so
    unless A.compat found want do
      report s!"{v} is {← Host.print #[] b}, of sort {found}, where the hole expects {want}"
    env := A.bind env so found
  let found ← sortOf e
  let want := A.expected env r.sort
  unless A.compat found want do
    report s!"the result is of sort {found}, where the rule says {want}"

/-- What a `let` or `have` stands for: its body with the value put in for
the variable. A statement means the same with the definition unfolded, and
so renders in the paper's notation, where Lean's text for the `let` would
not (#135). Metadata is dropped the same way. -/
def unLet? (e : Expr) : Option Expr :=
  match e with
  | .letE _ _ v b _ => some (b.instantiate1 v)
  | .mdata _ e => some e
  | .app (.app (.app (.app (.const `letFun _) _) _) v) f =>
    some (match f with | .lam _ _ b _ => b.instantiate1 v | _ => .app f v)
  | _ => none

/-- A term rewritten top down, as `Meta.transform` rewrites: at each subterm,
`pre` may replace it, and the rewriting goes on into the result's children,
an application's head and arguments each visited. Binders are not opened:
a rewrite that matches under a binder sees the term's own bound variables,
the same in every host. -/
def transform (e : Expr) (pre : Expr → RenderIn m (Option Expr)) (fuel : Nat := maxFuel) : RenderIn m Expr :=
  match fuel with
  | 0 => pure e
  | fuel + 1 => do
    let e ← (·.getD e) <$> pre e
    match e with
    | .app .. => e.withApp fun f args => do
      return mkAppN (← transform f pre fuel) (← args.mapM (transform · pre fuel))
    | .lam n t b bi => return .lam n (← transform t pre fuel) (← transform b pre fuel) bi
    | .forallE n t b bi => return .forallE n (← transform t pre fuel) (← transform b pre fuel) bi
    | .letE n t v b nd =>
      return .letE n (← transform t pre fuel) (← transform v pre fuel) (← transform b pre fuel) nd
    | .mdata d b => return .mdata d (← transform b pre fuel)
    | .proj s i b => return .proj s i (← transform b pre fuel)
    | e => pure e

/-- An expression with the synonym equations applied: each subterm a synonym
rule matches becomes what the rule writes it as. -/
def applySynonyms (eqs : Array (NotationRule × AbstractMVarsResult)) (e : Expr) : RenderIn m Expr := do
  if eqs.isEmpty then return e
  -- The synonym applies where the renderer would have used it: where no
  -- rule it prefers (`candidates`) matches first.
  let eqs ← eqs.mapM fun (r, ab) => do return (r, ab, ← candidates r.head)
  transform e fun sub => do
    for (r, ab, preferred) in eqs do
      unless sub.getAppFn.isConstOf r.head do continue
      let mut taken := false
      for r' in preferred do
        if r'.pat == r.pat && r'.template == r.template && r'.variant == r.variant then break
        if (← (r'.tryMatch (← matchHost) sub : m _)).isSome then taken := true; break
      if taken then continue
      if let some bs ← (r.tryMatch (← matchHost) sub : m _) then
        let vars := Denote.shownVars r
        if vars.all fun v => bs.any (·.1 == v) then
          let args := vars.map fun v => ((bs.find? (·.1 == v)).map (·.2)).getD sub
          -- Once at this node, then its children: a synonym whose template
          -- reads back to its own head would otherwise rewrite for ever.
          return some (← Host.applyEquation ab args)
    return none

/-- The operands of a chain of a flattening rule, as the renderer collects
them (`collect`). -/
def chainOperands (r : NotationRule) (e : Expr) (fuel : Nat := maxFuel) : RenderIn m (Array Expr) :=
  match fuel with
  | 0 => pure #[e]
  | fuel + 1 => do
    match ← (r.tryMatch (← matchHost) e : m _) with
    | some bs =>
      let vs := r.pat.vars
      match vs[0]?.bind (fun v => bs.find? (·.1 == v)), vs[1]?.bind (fun v => bs.find? (·.1 == v)) with
      | some (_, a), some (_, b) => return (← chainOperands r a fuel) ++ (← chainOperands r b fuel)
      | _, _ => return #[e]
    | none => return #[e]

/-- The expression rendered, as the notation reads it (DESIGN §18.4): `let`s
unfolded, an instance binder left out or stated as the hypothesis it is
(`instanceHypothesis?`), a λ over a proof as its body, `∃ h : p, q` over a
proof as `p ∧ q`, and a chain of a flattening rule bracketed as the rule's
associativity has it, the notation having declared the operation
associative; then the synonym equations (`Ctx.synonyms`). These are what
the renderer does to the expression besides writing it in the notation. -/
def normalise (e : Expr) : RenderIn m Expr := do
  let ctx ← read
  let chains := ctx.rules.filter fun r =>
    r.flatten && r.pat.binder?.isNone && !r.synonym && (r.variant.isNone || r.variant == ctx.variant)
  -- `bs`: the types of the binders the term is under, outermost first; the
  -- term is not instantiated into locals, so this is a function of the
  -- term with the oracles for what it cannot read (phase E).
  -- `arg`: the expression is an argument of an application. A λ over a
  -- proof is its body where the renderer writes it as a form (a proof is
  -- never written); as an argument it is what a rule's pattern binds
  -- (`if h : c then t else e`), and the reading's denotation rebuilds it,
  -- so it stays.
  let rec go (fuel : Nat) (bs : Array Expr) (e : Expr) (arg : Bool := false) : RenderIn m Expr :=
    match fuel with
    | 0 => pure e
    | fuel + 1 => do
      Host.trace do return s!"normalise {e.getAppFn.constName?.getD `_} ({e.approxDepth})"
      if let some e' := unLet? e then return ← go fuel bs e' arg
      match e with
      | .forallE n t b bi =>
        -- An instance binder the body does not mention: a hypothesis, or
        -- left out (the body's other variables are the outer binders').
        if bi.isInstImplicit && !b.hasLooseBVar 0 then
          match ← instanceHypothesis? t bs with
          | some h =>
            let h' ← go fuel bs h
            return .forallE n h' (← go fuel (bs.push h') b) .default
          | none => return ← go fuel bs (b.lowerLooseBVars 1 1)
        let t' ← go fuel bs t
        return .forallE n t' (← go fuel (bs.push t') b) bi
      | .lam n t b bi =>
        if !arg && (← propOracle (← ctxEnv) bs t) && !b.hasLooseBVar 0 then return ← go fuel bs (b.lowerLooseBVars 1 1)
        let t' ← go fuel bs t
        return .lam n t' (← go fuel (bs.push t') b) bi
      | .app .. =>
        if e.isAppOfArity ``Exists 2 then
          if let .lam _ t b _ := e.appArg! then
            if (← propOracle (← ctxEnv) bs t) && !b.hasLooseBVar 0 then return ← go fuel bs (mkAnd t (b.lowerLooseBVars 1 1))
        -- A chain of three or more operands of one type, rebracketed: the
        -- notation declares it associative. A chain whose operands differ in
        -- type (`(a, b, c)`) is bracketed as its types demand, and left.
        for r in chains do
          if e.getAppFn.isConstOf r.head && (← (r.tryMatch (← matchHost) e : m _)).isSome then
            let ops ← chainOperands r e
            let homogeneous ← chainHomogeneous (← ctxEnv) ops e bs
            if ops.size ≥ 3 && homogeneous then
              let ops ← ops.mapM (go fuel bs)
              -- The outer application, with its two explicit arguments replaced.
              let some (_, #[_, _]) := explicitArgsLoose (← read).env e | break
              let some ci := (← read).env.find? e.getAppFn.constName! | break
              let args := e.getAppArgs
              let mut ty := ci.type
              let mut idx : Array Nat := #[]
              for i in [0:args.size] do
                match ty with
                | .forallE _ _ b bi =>
                  if bi.isExplicit then idx := idx.push i
                  ty := b
                | _ => idx := idx.push i
              let some i₀ := idx[0]? | break
              let some i₁ := idx[1]? | break
              let node (x y : Expr) : Expr := mkAppN e.getAppFn ((args.set! i₀ x).set! i₁ y)
              if r.assoc == "right" then
                let rev := ops.reverse
                return rev.toList.tail!.foldl (fun acc o => node o acc) rev[0]!
              else return ops.toList.tail!.foldl node ops[0]!
        e.withApp fun f args => do return mkAppN (← go fuel bs f) (← args.mapM (go fuel bs · (arg := true)))
      | .mdata _ e => go fuel bs e arg
      | _ => pure e
  let e ← go maxFuel #[] e
  applySynonyms (← read).synonyms e

/-- What reading a formula back found, when the caller may render it
again more explicitly (`validate`'s `retry`). -/
inductive Verdict where
  /-- Reported, or accepted: nothing more to do. -/
  | done
  /-- The one reading agrees with the formula, but only by filling holes
  the text leaves open (`openHoles`); nothing reported. A more explicit
  text may close them; this one serves if none does. -/
  | open
  /-- The one reading denotes another term; nothing reported. A more
  explicit text may denote the formula. -/
  | differs
  deriving BEq

/-- The leaf productions of a formula's atoms (`Validate.atomProd`), each
once. -/
def leaves (atoms : Array Atom) : Array Validate.Prod := Id.run do
  let mut leaves : Array Validate.Prod := #[]
  for a in atoms do
    let p := Validate.atomProd a.tex a.sort a.isVar
    unless p.syms.isEmpty || leaves.any (fun q => q.name == p.name && q.sort == p.sort && q.isVar == p.isVar) do
      leaves := leaves.push p
  return leaves

/-- One reading of a formula, judged: whether the notation's denotation of
it (or of its rewriting by the synonyms) is well typed at the formula's
type; and of a well-typed reading, how many of its nodes denote no term in
particular, whether the text leaves holes open, and whether the denotation
agrees with the formula. -/
structure Judged where
  /-- The reading. -/
  reading : Validate.Reading
  /-- Whether its denotation is well typed at the formula's type. -/
  typed : Bool
  /-- How many nodes of the denotation denote no term in particular. -/
  gaps : Nat := 0
  /-- Whether the denotation leaves holes open (`Host.openHoles`). -/
  holesOpen : Bool := false
  /-- Whether the denotation agrees with the formula (`Host.agrees`). -/
  agrees : Bool := false
  deriving Inhabited

instance : Inhabited Validate.Grammar := ⟨Validate.Grammar.of #[]⟩

/-- What reading a formula back found: the data its verdict is a function
of (`decide`), kept with the text (`renderTop`), so that the model of the
extractor reads the validator off it (docs/verified-extraction.md, phase F). -/
structure Read where
  /-- The text read. -/
  tex : String
  /-- The formula's atoms. -/
  atoms : Array Atom
  /-- The sort the text is read at. -/
  sort : String
  /-- The grammar the text is read in: the notation's productions whose
  tokens all occur in it, and its atoms (`Validate.formulaGrammar`). -/
  g : Validate.Grammar
  /-- The readings the parser found. -/
  rs : Array Validate.Reading
  /-- Where the parser gave up. -/
  flags : Validate.Flags
  /-- Each reading judged, in the parser's order; empty when judging them
  ran out of budget. -/
  judged : Array Judged
  /-- Whether judging the readings ran out of budget. -/
  timedOut : Bool
  /-- Whether two free variables print alike. -/
  alike : Bool
  /-- Whether a text that denotes another term is to be rendered again. -/
  retry : Bool
  deriving Inhabited

/-- Why a formula is not validated. -/
inductive Problem where
  /-- Judging the readings ran out of budget. -/
  | tooLong
  /-- Two readings are well typed. -/
  | ambiguous (a b : Validate.Reading)
  /-- The parser's budget ran out. -/
  | over
  /-- The parser dropped a reading. -/
  | pruned
  /-- The parser cut a question. -/
  | cut
  /-- A list of the notation takes no token. -/
  | lists
  /-- The notation does not read the text. -/
  | noReading
  /-- The readings are all ill typed. -/
  | illTyped (r : Validate.Reading)
  /-- The one well-typed reading has a gap, and does not agree. -/
  | gap (r : Validate.Reading)
  /-- The one well-typed reading denotes another term. -/
  | misread (r : Validate.Reading)
  /-- The formula prints as nothing. -/
  | empty
  /-- Two free variables print alike, so no text can be read as the formula. -/
  | alike

/-- The verdict on a formula read back, the problem to report, if any, and
whether the one well-typed reading agrees with the formula, once that is
decided. -/
structure Decision where
  /-- The verdict. -/
  verdict : Verdict
  /-- The problem, if any. -/
  problem : Option Problem
  /-- Whether the one well-typed reading agrees, once decided. -/
  agreed : Option Bool

/-- Whether a reading of the formula was judged well typed (the model's
`Validator.typed`). -/
def Read.typedOf (r : Read) (x : Validate.Reading) : Bool :=
  r.judged.any fun j => j.reading == x && j.typed

/-- The readings judged well typed, in the parser's order. -/
def Read.typed (r : Read) : Array Validate.Reading := r.rs.filter r.typedOf

/-- The decision on a formula read back: a function of what was read
(DESIGN §18.4). A text that prints as nothing is not validated. A reading is
well typed when it is judged so (`Read.typed`). Two well-typed readings are
an ambiguity, whatever else was dropped; a parser that gave up, or found no
reading, is not validated; two free variables printing alike are not
validated, since no text then reads as the formula; no well-typed reading
is a misread, or with `retry`, `differs`; and the one well-typed reading
must agree with the formula, where a text that agrees only by filling holes
it leaves open is `open` under `retry`, a gap is not validated, and a
disagreement is a misread, or with `retry`, `differs`. -/
def decide (r : Read) : Decision :=
  if (Validate.tokenize r.tex).isEmpty then ⟨.done, some .empty, none⟩
  else if r.timedOut then ⟨.done, some .tooLong, none⟩
  else match r.typed[0]?, r.typed[1]? with
  | some a, some b => ⟨.done, some (.ambiguous a b), none⟩
  | first, _ =>
    if r.flags.over then ⟨.done, some .over, none⟩
    else if r.flags.pruned then ⟨.done, some .pruned, none⟩
    else if r.flags.cut then ⟨.done, some .cut, none⟩
    else if r.flags.lists then ⟨.done, some .lists, none⟩
    else if r.rs.isEmpty then ⟨.done, some .noReading, none⟩
    else if r.alike then ⟨.done, some .alike, none⟩
    else match first with
    | none => if r.retry then ⟨.differs, none, none⟩ else ⟨.done, some (.illTyped (r.rs.getD 0 default)), none⟩
    | some x =>
      match r.judged.find? (fun j => j.reading == x && j.typed) with
      | none => ⟨.done, some (.illTyped x), none⟩
      | some j =>
        if r.retry && j.gaps == 0 && j.holesOpen then ⟨if j.agrees then .open else .differs, none, none⟩
        else if j.agrees then ⟨.done, none, some true⟩
        else if j.gaps > 0 then ⟨.done, some (.gap x), some false⟩
        else if r.retry then ⟨.differs, none, some false⟩
        else ⟨.done, some (.misread x), some false⟩

/-- What reading a formula back found besides `Read`, for the report: the
term as the notation reads it, the well-typed readings' denotations, the
free variables, the atoms' productions, and the counts and times. -/
structure Found where
  /-- The formula normalised: the term as the notation reads it. -/
  e' : Expr := default
  /-- The well-typed readings, each with its denotation. -/
  typed : Array (Validate.Reading × Denote.Denotation) := #[]
  /-- The free variables, with how each prints. -/
  free : Array (FVarId × String) := #[]
  /-- The atoms' productions. -/
  leaves : Array Validate.Prod := #[]
  /-- The parser's steps. -/
  steps : Nat := 0
  /-- The heartbeats before reading. -/
  h₀ : Nat := 0
  /-- IMPRIMATUR_VALIDATE_DEBUG. -/
  debug : Bool := false

/-- Read a rendered formula back (DESIGN §18.4), as data: its text's tokens
read in the formula's grammar at the formula's sort, each reading judged
(well typed at the formula's type, up to the synonyms; the holes left
open; agreement with the formula), and whether two free variables print
alike. Nothing is reported here: `report` says what `decide` makes of it.
An empty text is read as nothing; judging the readings has the entry's
heartbeat budget afresh, and when that runs out the readings are not judged
(`timedOut`). -/
def readFormula (e : Expr) (d : Doc) (atoms : Array Atom) (retry : Bool) : RenderIn m (Read × Found) := do
  let ctx ← read
  Host.mark "read"
  let tex := d.render 100000
  let ts := Validate.tokenize tex
  let leaves := Render.leaves atoms
  let base := ctx.grammar.getD
    (Validate.notationGrammar ctx.rules ctx.variant ctx.callVars ctx.subscriptVars ctx.casesMatch
      ctx.listLiterals)
  -- A production with a token the formula lacks reads none of it: this
  -- formula's grammar is the productions whose tokens all occur, and its
  -- atoms, so a large notation costs a formula only what it could read as
  -- (`Validate.formulaGrammar`, which a paper's Lean may call too).
  let g := Validate.formulaGrammar (base.prods.map (·.1)) leaves ts
  let h₀ ← Host.heartbeats
  let sort ← sortOf e
  let (rs, flags, steps) := Validate.readBackSteps g ts sort
  Host.mark "parsed"
  let read₀ : Read := { tex, atoms, sort, g, rs, flags, judged := #[], timedOut := false, alike := false, retry }
  let found₀ : Found := { leaves, steps, h₀ }
  if ts.isEmpty then return (read₀, found₀)
  let rules := ctx.rules.filter fun r => r.variant.isNone || r.variant == ctx.variant
  let debug := (← Host.flag "IMPRIMATUR_VALIDATE_DEBUG")
  -- The expression as the notation reads it, and its type: what the one
  -- reading must denote, and the type it must have. Then each reading's
  -- denotation, kept if it is well typed; one whose denotation fails (a
  -- type that fits nothing) is ill typed too. Each formula has the entry's
  -- heartbeat budget afresh; one that exhausts it is not validated, as for
  -- the parser.
  let body : RenderIn m (Expr × Array (Validate.Reading × Denote.Denotation)) := do
    Host.trace do return s!"formula {tex}"
    let e' ← normalise e
    Host.trace do return "normalised"
    let τ ← Host.inferType e'
    Host.trace do return s!"type {← Host.print #[] τ}"
    let mut typed : Array (Validate.Reading × Denote.Denotation) := #[]
    let attempt (r : Validate.Reading) : RenderIn m (Option Denote.Denotation) := do
      match ← Host.denote rules atoms r (some τ) with
      | .ok d =>
        Host.trace do return "denoted; typing"
        if ← Host.wellTyped d.term d.insts (some τ) then return some { d with reading := r }
        if debug then
          Host.eprintln s!"validate: ill typed {r.text} = {← Host.print #[] (← Host.instantiate d.term) true} : {← Host.print #[] τ}"
        return none
      | .error msg =>
        if debug then Host.eprintln s!"validate: no denotation of {r.text}: {msg}"
        return none
    let syns := ctx.synonymTemplates
    for r in rs do
      match ← attempt r with
      | some d => typed := typed.push (r, d)
      | none =>
        -- Ill typed as read: as the synonyms say the text means, if that
        -- is another reading (`v ∈ Val` for `IsValue v`).
        let r' := Synonyms.rewriteSynonyms syns r
        if r' != r then
          if debug then Host.eprintln s!"validate: by synonym {r.text} is {r'.text}"
          if let some d ← attempt r' then typed := typed.push (r, d)
    return (e', typed)
  match ← budgeted body with
  | .error msg =>
    if debug then Host.eprintln s!"validate: denoting {tex} failed: {msg}"
    return ({ read₀ with timedOut := true }, { found₀ with debug })
  | .ok (e', typed) =>
    -- Free variables that print alike: the text cannot be read, and is
    -- reported for that, not as a misread. Variables nothing uses are all
    -- `_`, and are not alike.
    let free ← atoms.filterMapM fun a => do
      match a.fvar with
      | some f => return if (← Host.localName? f).isSome then some (f, a.tex) else none
      | none => return none
    let alike := free.any fun (f, t) => t != "\\_" && free.any fun (f', t') => f != f' && t == t'
    -- Each reading judged: a well-typed one by the holes its text leaves
    -- open (before `agrees` may fill them) and whether its denotation
    -- agrees with the formula.
    let judged ← rs.toList.mapM fun r => do
      match typed.find? (·.1 == r) with
      | some (_, d) =>
        let holesOpen := !(← Host.openHoles d.term).isEmpty
        let agrees ← Host.agrees e' d
        return { reading := r, typed := true, gaps := d.gaps, holesOpen, agrees : Judged }
      | none => return { reading := r, typed := false : Judged }
    return ({ read₀ with judged := judged.toArray, alike }, { found₀ with e', typed, free, debug })

/-- The validation log's event for a formula (IMPRIMATUR_VALIDATION_LOG,
`Imprimatur.ValidationLog`): the formula, its readings, what the well-typed
ones denote, the term it was rendered from, and the verdict, which is read
off the problem this formula added, if any. -/
def logFormula (e : Expr) (problems : Cell m (Array String)) (rd : Read) (f : Found) (before : Nat)
    (typed : Array (Validate.Reading × Denote.Denotation)) (e' : Option Expr) :
    RenderIn m Unit := do
  let ctx ← read
  let tex := rd.tex
  let ts := Validate.tokenize tex
  let rs := rd.rs
  let steps := f.steps
  unless ← Host.logging do return
  let ps ← problems.get
  let news := ps.extract before ps.size
  let (verdict, reason) := match news[0]? with
    | some p =>
      (if p.startsWith "misread" then "misread" else if p.startsWith "ambiguous" then "ambiguous"
       else "not validated", p)
    | none => ("validated", "")
  let dens ← typed.mapM fun (_, d) => do return toJson (← Host.print #[] (← Host.instantiate d.term))
  let mut fields : List (String × Json) :=
    [("key", toJson ctx.key), ("view", toJson ctx.view), ("tex", toJson tex), ("verdict", toJson verdict)]
  unless reason.isEmpty do fields := fields ++ [("reason", toJson reason)]
  fields := fields ++ [("readings", toJson (rs.map (·.text))), ("typed", toJson (typed.map (·.1.text))),
    ("denotes", Json.arr dens), ("rendered", toJson (← Host.print #[] e))]
  if let some e' := e' then
    if e' != e then fields := fields ++ [("normalised", toJson (← Host.print #[] e'))]
  fields := fields ++ [("tokens", toJson ts.size), ("steps", toJson steps)]
  if ctx.explicit > 0 then fields := fields ++ [("explicit", toJson ctx.explicit)]
  Host.log [("ms", "read", "now"), ("parse_ms", "read", "parsed"), ("denote_ms", "parsed", "now")] fields

/-- The problem `decide` found, reported: its message, with what the text
reads as and denotes, pushed to `problems`. -/
def pushDecision (e : Expr) (problems : Cell m (Array String)) (rd : Read) (f : Found) (dec : Decision) :
    RenderIn m Unit := do
  let tex := rd.tex
  let typed := f.typed
  match dec.problem with
  | none => pure ()
  | some problem =>
  let msg ← match problem with
    | .tooLong | .over => pure s!"not validated, as reading it back took too long: ${tex}$"
    | .ambiguous a b => pure s!"ambiguous: ${tex}$ reads as {a.text} and as {b.text}"
    | .pruned => pure s!"not validated, as a reading was dropped: ${tex}$"
    | .cut => pure s!"not validated, as reading it back went round in a circle: ${tex}$"
    | .lists => pure s!"not validated, as a list of the notation takes no token: ${tex}$"
    | .noReading => pure s!"not validated, as the notation does not read it back: ${tex}$"
    | .illTyped r => do
      pure s!"misread: ${tex}$ reads as {r.text}, which is not well typed as `{← Host.print #[] e}` is"
    | .gap r => do
      -- A λ over a pattern or a case analysis denotes no term in
      -- particular (#41's remaining gap): what the text says there is
      -- not read, and the formula is not validated rather than misread.
      pure s!"not validated, as a λ over a pattern or a case analysis in ${tex}$ \
        denotes no term in particular: it reads as {r.text}, which is not told from `{← Host.print #[] e}`"
    | .misread r => do
      -- The one reading is not what was rendered: the emitter left out
      -- parentheses a reader needs, the text says something else, or a cast
      -- the notation hides is what tells the two apart, which the second
      -- round, with the casts shown, decides.
      let den ← match typed.find? (·.1 == r) with
        | some (_, d) => Host.print #[] (← Host.instantiate d.term)
        | none => pure ""
      pure s!"misread: ${tex}$ reads as {r.text}, that is `{den}`, but was rendered from `{← Host.print #[] e}`"
    | .empty => do pure s!"not validated, as it prints as nothing: `{← Host.print #[] e}`"
    | .alike => do
      -- The first pair that prints alike; `reportRest` names any other.
      let pre := if (← read).categoriesStyle == "strict" then "category: " else ""
      let mut msg := s!"not validated, as two free variables print alike, in ${tex}$"
      let mut seen : Array (FVarId × String) := #[]
      for (f, t) in f.free do
        if t == "\\_" then continue
        if let some (f', _) := seen.find? fun (f', t') => t' == t && f' != f then
          let n₁ := ((← Host.localName? f').map (·.eraseMacroScopes.toString)).getD "?"
          let n₂ := ((← Host.localName? f).map (·.eraseMacroScopes.toString)).getD "?"
          msg := s!"{pre}variables {n₁} and {n₂} both print as ${t}$, in ${tex}$"
          break
        unless seen.any (·.1 == f) do seen := seen.push (f, t)
      pure msg
  problems.modify (·.push msg)

/-- Whether a problem is said once in a view, however many formulas show
it: one of the notation's conventions (`reportRest`: a variable that prints
as another category's metavariable, a metavariable that stands for several
types, variables that print alike), or Lean's own text for a subterm
nothing renders (`delabF`). -/
def onceProblem (p : String) : Bool :=
  let p := if p.startsWith "category: " then (p.drop 10).toString else p
  (p.startsWith "the variable " && (p.splitOn " prints as ").length > 1 &&
      (p.splitOn ", which stands for ").length > 1) ||
    (p.startsWith "the metavariable " && (p.splitOn " stands for ").length > 1 &&
      (p.splitOn "so a reader cannot tell which type").length > 1) ||
    (p.startsWith "variables " && (p.splitOn " both print as ").length > 1) ||
    (p.startsWith "not validated: `" && (p.splitOn "` is Lean's own text for a subterm nothing renders").length > 1)

/-- A view's problems with each said once (`onceProblem`) where it was
first said; the others as they are. Applied where a view's problems are
collected (`Entry.runRendered`, the driver, the replay), and not where they
are pushed: a check against the problems so far would see, inside an
isolated computation, the pure host's empty logs, not Lean's. -/
def dedupOnce (ps : Array String) : Array String :=
  ps.foldl (fun a p => if onceProblem p && a.contains p then a else a.push p) #[]

/-- What follows the verdict on a formula: the log's event, the record for
the audit (`Imprimatur.Record`, docs/verified-extraction.md, phase B), and
the problems beside the reading (a metavariable standing for another type,
free variables printing alike). -/
def reportRest (e : Expr) (problems : Cell m (Array String)) (rd : Read) (f : Found) (dec : Decision)
    (before : Nat) : RenderIn m Unit := do
  let ctx ← read
  let tex := rd.tex
  let atoms := rd.atoms
  let e' := f.e'
  let typed := f.typed
  let debug := f.debug
  let rules := ctx.rules.filter fun r => r.variant.isNone || r.variant == ctx.variant
  let agreed := dec.agreed
  logFormula e problems rd f before typed (some e')
  -- The record for the audit (`Imprimatur.Record`, docs/verified-extraction.md,
  -- phase B): the formula as rendered and as read, the one well-typed
  -- reading's denotation, and the verdicts. A formula reaches here when its
  -- text is final: reported, or accepted, or the caller will not render it
  -- again.
  if ctx.record then
    let ps ← problems.get
    let news := ps.extract before ps.size
    let verdict := match news[0]? with
      | some p =>
        if p.startsWith "misread" then "misread" else if p.startsWith "ambiguous" then "ambiguous"
        else "not validated"
      | none => "validated"
    -- The terms as Lean has them, assigned holes filled, through the host:
    -- a host that cannot assign a hole records the same.
    let den ← if typed.size == 1 then some <$> Host.instantiate typed[0]!.2.term else pure none
    let e' ← Host.instantiate e'
    -- The skeleton of the one reading its denotation refines
    -- (`Imprimatur.Skeleton`, phase E): the term before elaboration.
    let skeleton ← match typed[0]? with
      | some (_, d) =>
        if typed.size != 1 then pure none else do
          let den ← Host.instantiate d.term
          let inputs : Skeleton.Inputs := { env := ← ctxEnv, rules, atoms }
          let coe := (← read).coe
          let skels := Skeleton.candidates inputs d.reading
          let found := skels.find? (Skeleton.refines coe · den)
          noteRead "skeleton" found.isSome
          if found.isNone && (← Host.checking) then
            let at_ := match skels.head? with
              | some s => match Skeleton.mismatch coe s den with
                | some (a, b) => s!"\n  at skeleton {a}\n  denoted     {b}"
                | none => ""
              | none => ""
            Host.eprintln s!"read: skeleton: none of {skels.length} refined by the denotation of {tex}\n  denoted  {← Host.print #[] den}{at_}"
          pure found
      | none => pure none
    match ← Host.record tex ctx.explicit verdict e e' den (agreed.getD false) skeleton with
    | .ok () => pure ()
    | .error msg => if debug then Host.eprintln s!"validate: {msg}"
  -- A grammar category's metavariable stands for that category (the BNF
  -- convention: `e ::= e₁\;e₂`), so a variable of another type must not
  -- print as it.
  let cats := (← read).categories
  for a in atoms do
    if a.fvar.isNone || a.sort == "*" || Validate.isTyVar a.sort || a.sort.startsWith "'" then continue
    -- A letter may stand for several types (the paper's programs, and a
    -- development's representation of them); a type is compared by its head.
    let tys := (cats.filter (·.2 == metavarBase a.tex)).map (·.1)
    if let some ty := tys[0]? then
      let head (k : String) : String := (k.splitOn "(")[0]!
      -- A category's type is compared as a variable's is, after unfolding
      -- (`Decls := List (Name × List Name)` is a list).
      -- A type with parameters (`PlanMatrix Δ d`) is compared at its
      -- parameters, as a variable's type is that type applied.
      let keys ← tys.mapM fun t => do
        let some ci := (← read).env.find? t | return t.toString
        let c := Expr.const t (ci.levelParams.map Level.param)
        let key? ← attempt (withTelescope ci.type none fun xs _ => do pure (head (← Host.typeKey (mkAppN c xs))))
        return key?.getD t.toString
      -- A metavariable stands for one type (`latex_style categories := unique`
      -- or `strict`): types that unfold to the same head are one.
      let style ← categoriesStyle
      let pre := if style == "loose" then "" else "category: "
      let distinct := keys.foldl (fun a k => if a.contains k then a else a.push k) #[]
      if distinct.size > 1 then
        let p := s!"{pre}the metavariable ${metavarBase a.tex}$ stands for {", ".intercalate (tys.toList.map toString)}, \
          so a reader cannot tell which type a variable written with it has: give each type its own \
          metavariable (latex_category)"
        problems.modify (·.push p)
      -- The categories that appear, for the table of conventions.
      for (t, k) in tys.zip keys do
        if t.toString == head a.sort || k == head a.sort then
          Host.event (.category (← read).key t)
      unless tys.any (·.toString == head a.sort) || keys.contains (head a.sort) do
        let p := s!"{pre}the variable {a.name} prints as ${a.tex}$, which stands for {ty} \
          (latex_category), but has type {a.sort}: name it differently, or change the metavariable ${metavarBase a.tex}$"
        problems.modify (·.push p)
  -- Free variables that print alike.
  let mut seen : Array (FVarId × String) := #[]
  for (f, t) in f.free do
    -- Variables nothing uses are all `_`.
    if t == "\\_" then continue
    if let some (f', _) := seen.find? fun (f', t') => t' == t && f' != f then
      let n₁ := ((← Host.localName? f').map (·.eraseMacroScopes.toString)).getD "?"
      let n₂ := ((← Host.localName? f).map (·.eraseMacroScopes.toString)).getD "?"
      let pre := if (← categoriesStyle) == "strict" then "category: " else ""
      let p := s!"{pre}variables {n₁} and {n₂} both print as ${t}$, in ${tex}$"
      problems.modify (·.push p)
    unless seen.any (·.1 == f) do seen := seen.push (f, t)

/-- The debug output on a formula read back (IMPRIMATUR_VALIDATE_READINGS,
IMPRIMATUR_VALIDATE_STATS, IMPRIMATUR_VALIDATE_DEBUG): the readings and what
they denote, the questions asked, and what was read where. -/
def reportDebug (e : Expr) (rd : Read) (f : Found) (dec : Decision) : RenderIn m Unit := do
  let ctx ← read
  let tex := rd.tex
  let ts := Validate.tokenize tex
  let rs := rd.rs
  let g := rd.g
  let sort := rd.sort
  let leaves := f.leaves
  let e' := f.e'
  let typed := f.typed
  let debug := f.debug
  -- IMPRIMATUR_VALIDATE_READINGS=1 prints each formula, as one tab-separated
  -- line: its key, its TeX, the readings the parser found, and what the
  -- well-typed ones denote (the about paper's example diagram draws them).
  if (← Host.flag "IMPRIMATUR_VALIDATE_READINGS") then
    let dens ← typed.mapM fun (r, d) => do pure s!"{r.text} = {← Host.print #[] (← Host.instantiate d.term)}"
    Host.eprintln s!"reading\t{ctx.key}\t{tex}\t{" | ".intercalate (rs.toList.map (·.text))}\t{" | ".intercalate dens.toList}"
  -- IMPRIMATUR_VALIDATE_STATS=1 counts the questions each formula asks, and
  -- the heartbeats (small allocations, in thousands) reading it back took.
  if (← Host.flag "IMPRIMATUR_VALIDATE_STATS") then
    let h₁ ← Host.heartbeats
    let log := (Validate.readBackLog g ts sort).2
    Host.eprintln s!"stats {ts.size} tokens {log.size} questions {(h₁ - f.h₀) / 1000} kbeats key {ctx.key}: {tex}"
    if log.size > 100000 then for l in log do Host.eprintln s!"  read {l}"
  -- IMPRIMATUR_VALIDATE_DEBUG=1 shows what was read where, the atoms' sorts
  -- (which are what tell two readings apart), the tokens and the grammar.
  if debug then
    match dec.problem with
    | some (.ambiguous ..) =>
      Host.eprintln s!"validate: ambiguous {ts} as {sort}"
      for l in (Validate.readBackLog g ts sort).2 do Host.eprintln s!"  read {l}"
      for p in leaves do Host.eprintln s!"  atom {p.name} : {p.sort}"
    | some .pruned =>
      Host.eprintln s!"validate: pruned {ts} as {sort}"
      for l in (Validate.readBackLog g ts sort).2 do Host.eprintln s!"  read {l}"
    | some .noReading =>
      Host.eprintln s!"validate: {ts} as {sort}"
      for l in (Validate.readBackLog g ts sort).2 do Host.eprintln s!"  read {l}"
      for (p, b) in g.prods do Host.eprintln s!"  {p.name} : {p.sort} @{p.prec} := {repr b}"
    | some (.gap r) =>
      if let some (_, d) := typed.find? (·.1 == r) then
        Host.eprintln s!"validate: a gap in {tex}: {← Host.print #[] (← Host.instantiate d.term)}"
    | some (.misread r) =>
      if let some (_, d) := typed.find? (·.1 == r) then
        Host.eprintln s!"validate: misread\n  rendered  {← Host.print #[] e}\n  as read   {← Host.print #[] e'}\n  denotes   {← Host.print #[] (← Host.instantiate d.term)}"
    | _ =>
      match dec.verdict, typed[0]? with
      | .differs, none => Host.eprintln s!"validate: ill typed, again with the casts shown: {tex}"
      | .differs, some (_, d) =>
        if dec.agreed.isNone then
          let holes ← Host.openHoles d.term
          let hs ← holes.mapM fun h => do
            pure s!"{← Host.print #[] (mkMVar h)} : {← Host.print #[] ((← Host.mvarType? h).getD (mkMVar h))}"
          Host.eprintln s!"validate: open holes {hs} in {tex}\n  denoted {← Host.print #[] (← Host.instantiate d.term)}"
        else
          Host.eprintln s!"validate: again with the casts shown: {tex}\n  as read   {← Host.print #[] e'}\n  denotes   {← Host.print #[] (← Host.instantiate d.term)}"
          Host.eprintln s!"  explicit  {← Host.print #[] e' true}\n  explicit' {← Host.print #[] (← Host.instantiate d.term) true}"
      | .open, some (_, d) =>
        let holes ← Host.openHoles d.term
        let hs ← holes.mapM fun h => do
          pure s!"{← Host.print #[] (mkMVar h)} : {← Host.print #[] ((← Host.mvarType? h).getD (mkMVar h))}"
        Host.eprintln s!"validate: open holes {hs} in {tex}\n  denoted {← Host.print #[] (← Host.instantiate d.term)}"
      | _, _ => pure ()

/-- IMPRIMATUR_TIMING: a formula, its sizes, and the time rendering, reading
it back and denoting it took (`Imprimatur.Timing`), between the marks
`checked` and `readFormula` set; nothing when `timing` is off, for a text
reported on again without being read again (`checked.levels`). -/
def formulaTiming (timing : Bool) (fields : List (String × Json)) : RenderIn m Unit :=
  if timing then
    Host.timing "formula" "read"
      [("render_ms", "render", "rendered"), ("parse_ms", "read", "parsed"), ("denote_ms", "parsed", "now")]
      fields
  else pure ()

/-- Report on a formula read back (`readFormula`): the problem `decide`
finds goes to `problems` (`pushDecision`), a text to be rendered again is
answered (`open`, `differs`); then the formula's record for the audit and
the problems beside the reading (`reportRest`). The logs and the debug
output are here too. -/
def report (e : Expr) (problems : Cell m (Array String)) (rd : Read) (f : Found) (timing : Bool := true) :
    RenderIn m Verdict := do
  let ctx ← read
  let before := (← problems.get).size
  let tex := rd.tex
  let ts := Validate.tokenize tex
  let rs := rd.rs
  let steps := f.steps
  -- IMPRIMATUR_TIMING: the formula, its sizes, and the time rendering,
  -- reading it back and denoting it took (`Imprimatur.Timing`), between the
  -- marks `checked` and `readFormula` set.
  formulaTiming timing
    [("key", toJson ctx.key), ("view", toJson ctx.view),
     ("tokens", toJson ts.size), ("steps", toJson steps), ("readings", toJson rs.size),
     ("tex", toJson (String.ofList (tex.toList.take 120)))]
  if rd.timedOut then
    problems.modify (·.push s!"not validated, as reading it back took too long: ${tex}$")
    logFormula e problems rd f before #[] none
    return .done
  let dec := decide rd
  reportDebug e rd f dec
  -- Under `retry`, a text that denotes another term, or the formula only
  -- through holes it leaves open, is answered, not reported.
  unless dec.verdict == .done do return dec.verdict
  pushDecision e problems rd f dec
  reportRest e problems rd f dec before
  return .done

/-- Read a rendered formula back (DESIGN §18.4): exactly one of its readings
must be well typed at the formula's type, and that reading must denote the
formula (`Denote`), up to what the notation leaves implicit and reducible
unfolding; and its free variables must print differently. Problems go to
the context's `problems`. With `retry`, a formula whose one well-typed
reading denotes another term, or the formula only through holes the text
leaves open, is not reported but answered `differs` or `open`: the caller
renders it again with more shown and reads that back
(docs/verified-extraction.md, phase A). What was read (`readFormula`)
comes back with the verdict, which is `decide` of it (`report`). -/
def validateWith (e : Expr) (d : Doc) (atoms : Array Atom)
    (problems : Cell m (Array String)) (retry : Bool := false) :
    RenderIn m (Verdict × Read × Found) := do
  let (rd, f) ← Host.framed (readFormula e d atoms retry)
  let v ← report e problems rd f
  return (v, rd, f)

/-- `validateWith`, without what was found. -/
def validate (e : Expr) (d : Doc) (atoms : Array Atom)
    (problems : Cell m (Array String)) (retry : Bool := false) :
    RenderIn m (Verdict × Read) := do
  let (v, rd, _) ← validateWith e d atoms problems retry
  return (v, rd)

/-- Render a formula and read it back, under `problems`: the text, with
what the notation hides left out, is read back (`validate`); one that
denotes another term than the formula is rendered again with more shown
(`Ctx.explicit`: the casts of what is no numeral and the binders' types,
then the casts of numerals too), and the text that reads back as the
formula is the result, with what reading it back found. Each text is a
function of the term, as the first is; a text no more explicit than the
last is not read again; a text that agrees only by filling holes it leaves
open gives way to one that closes them, and serves when none does; a
formula that reads back at no level keeps its first text, and is reported
on that (docs/verified-extraction.md, phase A). `renderAt level` renders
the formula at an explicitness level, with its atoms; it is run framed
(`Host.framed`), as what keeps the problems. -/
def checked (e : Expr) (problems : Cell m (Array String))
    (renderAt : Nat → RenderIn m (Doc × Array Atom)) : RenderIn m (Doc × Read) := do
  let level := (← read).explicit
  Host.mark "render"
  let (d₀, atoms₀) ← Host.framed (renderAt level)
  Host.mark "rendered"
  let (v, r, f) ← validateWith e d₀ atoms₀ problems (retry := level < 2)
  levels (d₀, r, f) (2 - level) level d₀ atoms₀ v r f none
where
  /-- The texts at the levels left, from the one at hand with its verdict
  and what reading it found; `first` is the first text's, `best` the least
  explicit one's that agrees up to the holes it leaves open. With no level
  left, the best text, else the first, is reported on, as read with no
  retry: what was read is the same but for `retry`, which reading the text
  again would only set (`readFormula`), so it is not read again. -/
  levels (first : Doc × Read × Found) (left level : Nat) (d : Doc) (atoms : Array Atom)
      (v : Verdict) (r : Read) (f : Found) (best : Option (Doc × Read × Found)) :
      RenderIn m (Doc × Read) := do
    if v == .done then return (d, r)
    let best := if v == .open && best.isNone then some (d, r, f) else best
    match left with
    | 0 =>
      let (db, rb, fb) := best.getD first
      let rb := { rb with retry := false }
      let _ ← report e problems rb fb (timing := false)
      return (db, rb)
    | left + 1 =>
      let level := level + 1
      Host.mark "render"
      let (d', atoms') ← Host.framed (renderAt level)
      Host.mark "rendered"
      if d'.render 100000 == d.render 100000 then levels first left level d atoms v r f best
      else
        let (v', r', f') ← withReader (fun c => { c with explicit := level })
          (validateWith e d' atoms' problems (retry := true))
        levels first left level d' atoms' v' r' f' best

/-- The constant the index of notation lists a rule under, and so the target
of its links: its head, or, for a project's rule headed by the library's
constant (`Γ(x) = τ`, an equation), the project's constant the pattern
mentions first. -/
def indexHead (r : NotationRule) : RenderIn m Name := do
  let roots := (← read).imports.map (·.getRoot)
  let head := r.pat.head
  let own ← r.pat.consts.findSomeM? fun n => do
    return match ← Host.moduleOf? n with
      | some md => if roots.contains md.getRoot then some n else none
      | none => none
  let headOwn := match ← Host.moduleOf? head with
    | some md => roots.contains md.getRoot
    | none => false
  return match own, headOwn with
    | some n, false => n
    | _, _ => head

/-- A rendering at an explicitness level, with the atoms it printed: the
atoms go to a fresh cell, read after (`checked`'s `renderAt`). -/
def atLevel (render : RenderIn m Doc) (level : Nat) : RenderIn m (Doc × Array Atom) := do
  let atoms : Cell m (Array Atom) ← (Host.atomsCell : m _)
  let d ← withReader (fun c => { c with atoms := some atoms, explicit := level }) render
  return (d, ← atoms.get)

mutual

  /-- Render an expression. A formula a view renders (not a part of one) is
  read back when the context asks for it. -/
  def renderF (fuel : Nat) (e : Expr) : RenderIn m Doc := match fuel with
  | 0 => pure default
  | fuel + 1 => do
    let ctx ← read
    if let (some problems, none) := (ctx.problems, ctx.atoms) then
      return (← checked e problems (atLevel (renderF fuel e))).1
    renderFormF fuel e

  /-- Render an expression, without reading it back. The chain of invisible
  coercions above it reaches only a coercion's rule; anything else is
  rendered with no chain above. -/
  def renderFormF (fuel : Nat) (e : Expr) : RenderIn m Doc := match fuel with
  | 0 => pure default
  | fuel + 1 => do
    let ch := (← read).chain
    withReader (fun c => { c with chain := noChain }) (renderFormInF fuel ch e)

  /-- `renderForm`, below the chain of invisible coercions `ch`. -/
  def renderFormInF (fuel : Nat) (ch : Validate.Chain) (e : Expr) : RenderIn m Doc := match fuel with
  | 0 => pure default
  | fuel + 1 => do
    let ctx ← read
    let e := e.consumeMData
    -- `latex_style lists := literal`: `[a, b]`, not `a :: b :: []`.
    if ctx.listLiterals then
      if let some xs := listLiteral? e then
        unless xs.isEmpty do
          let mut parts : Array Doc := #[.tex "["]
          for (x, i) in xs.toList.zip (List.range xs.size) do
            if i > 0 then parts := parts ++ #[.tex ",\\ ", .brk]
            parts := parts.push (.child 0 (← renderF fuel x))
          return .node Doc.maxPrec (parts.push (.tex "]"))
    -- Notation rules first: those for the head constant, or for the binder.
    let head : Name := match e with
      | .forallE _ _ b _ => if b.hasLooseBVar 0 then `_forall else `_arrow
      | .lam .. => `_lam
      | _ => match e.getAppFn with
        | .const h _ => h
        | _ => .anonymous
    -- `∃ h : p, q` over a proof the body does not mention is `p ∧ q`, before
    -- any rule for `∃` binds `h` as a variable and loses the hypothesis.
    if e.isAppOfArity ``Exists 2 then
      if let .lam _ t b _ := e.appArg! then
        if (← propOracle (← ctxEnv) #[] t) && !b.hasLooseBVar 0 then return ← renderF fuel (mkAnd t b)
    unless head.isAnonymous do
      let bare (r : NotationRule) : Bool :=
        r.pat.vars.any (fun v => r.template.trimAscii.toString == s!"#{v}")
      let cands ← candidates head
      -- In a pattern, a rule that writes a constructor as its bare argument
      -- gives way to one that shows it, if the paper has one.
      let shown := cands.any fun r => !bare r && r.pat.arity > 0
      for r in cands do
        if ctx.inPattern && shown && bare r then continue
        -- An invisible coercion is hidden only where the chain rule allows
        -- it; elsewhere it gives way, to a rule that shows it or to the
        -- constant applied (`\LeanMathConst{Option.some}\,x`).
        let coe := coercionOf r
        -- The chain below this rule: one more coercion, or a new chain.
        let below (ch : Validate.Chain) : Option Validate.Chain := match coe with
          | some (p, s') => if ch.allows Validate.algebra p s' then some (ch.push Validate.algebra p s') else none
          | none => some noChain
        let fire (ch : Validate.Chain) (e : Expr) (bs : Array (Name × Expr)) : RenderIn m (Option Doc) := do
          (← read).used.modify (·.push s!"{r.origin}: {r.template}")
          Host.event (.rule (← read).key r)
          if (← read).checkSignatures then checkRule r bs e
          return some (← withReader (fun c => { c with chain := ch }) (applyRuleF fuel r bs e))
        let ctx ← read
        -- With the casts shown (`Ctx.explicit`), a coercion's rule prints
        -- its argument with the type the coercion gives it, `(x : τ)`,
        -- Lean's own ascription, which the grammar's `ascription` form
        -- reads back; a numeral's cast only at the second level.
        if ctx.explicit > 0 && coe.isSome then
          let shown (bs : Array (Name × Expr)) : RenderIn m (Option Doc) := do
            let some v := r.pat.vars.find? (fun v => r.template.trimAscii.toString == s!"#{v}")
              | return none
            let some (_, a) := bs.find? (·.1 == v) | return none
            let numeral := match a.consumeMData with
              | .lit _ => true
              | a => a.isAppOfArity ``OfNat.ofNat 3
            if numeral && ctx.explicit < 2 then return none
            (← read).used.modify (·.push s!"{r.origin}: {r.template}")
            Host.event (.rule (← read).key r)
            let da ← withReader (fun c => { c with chain := noChain }) (renderF fuel a)
            let dτ ← withReader (fun c => { c with chain := noChain }) (renderF fuel (← typeOracle (← ctxEnv) e))
            return some (.node Doc.maxPrec #[.tex "(", .child 0 da, .tex " : ", .child 0 dτ, .tex ")"])
          if let some d ← tryMatchRender r e shown then return d
        if let some ch' := below ch then
          if let some d ← tryMatchRender r e (fire ch' e) then return d
        -- Over-applied, as `(f ∘ g) x`: match a prefix, then apply the rest.
        -- The prefix is the function of an application, so starts a chain.
        if let some (pre, rest) := splitAfterExplicit (← read).env e r.pat.arity then
          if let (false, some ch') := (rest.isEmpty, below noChain) then
            if let some d ← tryMatchRender r pre (fire ch' pre) then
              let d ← applyF fuel d rest
              return d
      if head == ``Exists then
        if let some d ← renderExistsF fuel e then return d
    if let some e' := unLet? e then return ← renderF fuel e'
    match e with
    | .fvar f =>
      let fty ← scopeType f
      let fname ← scopeName f
      let t ← match (← read).overrides.find? (·.1 == f) with
        | some (_, t) => pure t
        | none => do varNameT fname fty
      logAtom t (← sortOf e) (fvar := some f) (name := fname.eraseMacroScopes.toString)
        (expr := some e)
      varDoc t fty
    | .sort .zero => logAtom "\\mathrm{Prop}" "Sort" (expr := some e); return .tex "\\mathrm{Prop}"
    | .sort _ => logAtom "\\mathrm{Type}" "Sort" (expr := some e); return .tex "\\mathrm{Type}"
    | .lit (.natVal n) => logAtom (toString n) "Nat" (expr := some e); return .tex (toString n)
    | .lit (.strVal s) =>
      let t := s!"\\text\{``{TeX.literal s}''}"
      logAtom t "String" (expr := some e)
      return .tex t
    | .forallE .. => renderForallF fuel e
    | .lam n t b bi =>
      -- A binder Lean named that the body does not use is `_`; one whose
      -- name is in scope already is renamed, so `λx.\,λx.` is not shown.
      let scope := (← read).scope
      let n := if n.hasMacroScopes && !b.hasLooseBVar 0 then `_
        else Id.run do
          let base := n.eraseMacroScopes
          let mut m := base
          let mut i := 1
          while scope.any (·.2.1 == m) do
            m := base.appendAfter s!"_{i}"
            i := i + 1
          return m
      withBinder n bi t fun x => do
        let e' := b.instantiate1 x
        -- Proofs are not shown, so neither is a λ that binds one: the
        -- branches of `if h : c then a else b` are `a` and `b`.
        if ← propOracle (← ctxEnv) #[] t then
          let body ← renderF fuel e'
          return body
        -- `fun p => match p with | (a, b) => e` destructures its argument:
        -- it is written with the pattern for its binder, `λ (a, b).\, e`.
        if let some d ← renderPatternLambdaF fuel x e' then return d
        let body ← renderF fuel e'
        logAtom (← varNameT n t) "*" (isVar := true)
        let v ← varNameT n t
        -- With the binders' types shown (`Ctx.explicit`), `λ x : T.\, e`: a
        -- type the text does not write is found from a use, or from the
        -- type expected where the λ stands, which the reading lacks.
        if (← read).explicit > 0 then
          let ty ← renderF fuel t
          return .node 0 #[.text s!"\\lambda {← wrapVar v t} : " (texWidth s!"\\lambda {v} : "),
            .child 1 ty, .tex ".\\,", .child 0 body]
        return .node 0 #[.text s!"\\lambda {← wrapVar v t}.\\," (texWidth s!"\\lambda {v}.\\,"), .child 0 body]
    | .const h _ =>
      let t := constTeX (← read).strip h
      logAtom t (← sortOf e) (expr := some e)
      return .tex t
    | .app .. =>
      if ← Host.isMatcherApp e then
        return ← if (← read).casesMatch then renderMatchF fuel e else delabF fuel e
      let f := e.getAppFn
      match f with
      | .const h _ =>
        match explicitArgsLoose (← read).env e with
        | some (_, args) =>
          let t := constTeX (← read).strip h
          -- The constant's sort as applied here: a function from its shown
          -- arguments' sorts to the result's, so that the application reads
          -- back with a known sort, and `|f x|` is the cardinality of what
          -- `f x` is (#90). Proofs are not shown, so not counted.
          let shown ← args.filterM fun a => do return !(← proofOracle (← ctxEnv) a)
          let sorts ← shown.mapM fun a => shownSortOf a
          let sort := sorts.foldr (fun a acc => s!"({a} → {acc})") (← sortOf e)
          logAtom t sort (expr := some f)
          let d ← applyF fuel (.tex t) args
          return d
        | none => delabF fuel e
      | .fvar _ =>
        if (← read).subscriptVars then
          let fd ← renderF fuel f
          -- A function that has a script already (`k_{1}`) is grouped, as
          -- `{k_{1}}_{x}`: TeX allows one subscript.
          let t := fd.render 100000
          let scripted := t.endsWith "}" || t.endsWith "'"
          let mut parts : Array Doc :=
            if scripted then #[.tex "{", .child Doc.maxPrec fd, .tex "}_{"]
            else #[.child Doc.maxPrec fd, .tex "_{"]
          for (a, i) in e.getAppArgs.toList.zip (List.range e.getAppNumArgs) do
            if i > 0 then parts := parts.push (.tex ", ")
            parts := parts.push (.child 0 (← renderF fuel a))
          return .node Doc.maxPrec (parts.push (.tex "}"))
        if (← read).callVars then
          let mut parts : Array Doc := #[.child Doc.maxPrec (← renderF fuel f)]
          for a in e.getAppArgs do
            parts := parts ++ #[.tex "(", .child 0 (← renderF fuel a), .tex ")"]
          return .node Doc.maxPrec parts
        let d ← applyF fuel (← renderF fuel f) e.getAppArgs
        return d
      | .lam .. =>
        let d ← applyF fuel (← renderF fuel f) e.getAppArgs
        return d
      | _ => delabF fuel e
    | _ => delabF fuel e

  /-- A function applied to arguments: `f\,a\,b`. -/
  def applyF (fuel : Nat) (f : Doc) (args : Array Expr) : RenderIn m Doc := match fuel with
  | 0 => pure default
  | fuel + 1 => do
    if args.isEmpty then return f
    let mut parts : Array Doc := #[.child Doc.maxPrec f]
    for a in args do
      -- Proofs are not shown.
      if ← proofOracle (← ctxEnv) a then continue
      parts := parts.push (.tex "\\,")
      parts := parts.push (.child Doc.maxPrec (← renderF fuel a))
    if parts.size == 1 then return f
    return .node (Doc.maxPrec - 1) parts

  /-- Fill a rule's template. A flattened binder rule (`∃ x, p` with
  `flatten`) first folds a chain of binders into one list of variables. -/
  def applyRuleF (fuel : Nat) (r : NotationRule) (bs : Array (Name × Expr)) (e : Expr) : RenderIn m Doc := match fuel with
  | 0 => pure default
  | fuel + 1 => do
    if r.flatten then
      if let some (x, p) := r.pat.binder? then
        return ← foldBindersF fuel r bs x p #[] e
    fillTemplateF fuel r bs #[] e

  /-- Fold `∃ a, ∃ b, p`: while the body matches the rule again, collect the
  bound variables, then fill the template with the list. -/
  def foldBindersF (fuel : Nat) (r : NotationRule) (bs : Array (Name × Expr)) (x p : Name)
      (xs : Array Expr) (e : Expr) : RenderIn m Doc := match fuel with
  | 0 => pure default
  | fuel + 1 => do
    let (some (_, xv), some (_, body)) := (bs.find? (·.1 == x), bs.find? (·.1 == p))
      | fillTemplateF fuel r bs #[] e
    let xs := xs.push xv
    let ctx ← read
    -- A binder over a proof is a hypothesis, not a variable (`renderExists`
    -- writes `∃ h : p, q` as `p ∧ q`): the fold stops before it.
    let (host, scopeNow) ← mkOpener
    match ← (r.tryMatchK host body (fun bs' => do
        if let some (_, xv') := bs'.find? (·.1 == x) then
          let env ← ctxEnv.run ctx
          if ← propOracle env #[] (← typeOracle env xv') then return none
        -- The binder the pattern opened joins the scope for the fold below it.
        let scope := ctx.scope ++ (← scopeNow)
        return some (← (foldBindersF fuel r bs' x p xs body).run { ctx with scope })) : m _) with
    | some d => return d
    | none => fillTemplateF fuel r bs #[(x, xs)] e

  /-- Fill a rule's template; `multi` gives the variables that stand for a
  list, joined by the rule's `sep`. -/
  def fillTemplateF (fuel : Nat) (r : NotationRule) (bs : Array (Name × Expr))
      (multi : Array (Name × Array Expr)) (e : Expr) : RenderIn m Doc := match fuel with
  | 0 => pure default
  | fuel + 1 => do
    let vars := r.pat.vars.map (·.toString)
    let some parts := (splitTemplate r.template vars).toOption | return .tex r.template
    let hidden := r.hides.map (·.1.toString)
    let get (v : String) := (bs.find? (·.1.toString == v)).map (·.2)
    -- A template that is one variable shows that variable as it is.
    if let #[.inr v] := parts then
      if let some a := get v then
        return ← renderF fuel a
    -- Flatten a chain: `a ∘ (b ∘ c)` becomes one n-ary node.
    let operands ← if r.flatten && r.pat.binder?.isNone then collectF fuel r e else pure #[]
    -- The rule's own text links to the constant's row in the index of
    -- notation (docs/constant-types.md): each literal part that stands
    -- alone (balanced, outside the braces of another part) is wrapped in
    -- `\LeanRef{constant}{…}`, its surrounding spaces left outside. The
    -- parts with a letter or a control word are the notation's symbols; a
    -- notation of punctuation alone (`|#x|`) has them all wrapped, so that
    -- its symbols still link, and a notation with both leaves its
    -- punctuation (`(#a, #b)`'s parentheses and comma, `#e \; #e'`'s space)
    -- alone. A part that a hole's subscript or superscript cuts
    -- (`\mathsf{flagged}_{` of `\mathsf{flagged}_{#A}(#g)`) has the text
    -- before the `_` or `^` wrapped, when that stands alone:
    -- `\LeanRef{flagged}{\mathsf{flagged}}_{`; a control word's own
    -- argument (`\frac{#a}{#b}`) is not cut from it. A pack's rule is not
    -- wrapped, as the index lists packs only on request, nor a rule for a
    -- form that is no constant (the arrow).
    -- The key: the constant the index lists the rule under, with a hash of
    -- the template when the pattern is more than the constant applied to
    -- variables.
    let indexed ← indexHead r
    let wrapName := r.refKey (TeX.escape (Views.stripName (← read).strip indexed).toString)
    -- A part of an alignment (`&`, `\\`), of an environment or of a
    -- `\left`…`\right` pair cannot go into a macro's argument; spacing
    -- (`\;`) is nothing to link.
    let has (t sub : String) : Bool := (t.splitOn sub).length > 1
    let spacing (t : String) : Bool :=
      t.toList.all (fun (c : Char) => c.isWhitespace || "\\,;:!".toList.contains c)
    let standsAlone (t : String) (depth : Nat) : Bool :=
      depth == 0 && TeX.balanced t && !t.trimAscii.isEmpty && !spacing t && !t.contains '&' &&
        !has t "\\\\" && !has t "\\begin" && !has t "\\end" && !has t "\\left" && !has t "\\right"
    -- A control symbol (`\;`) has no letter; a control word has.
    let hasSymbol (t : String) : Bool := t.any Char.isAlpha
    -- The index of the first brace a part leaves open, for a part that ends
    -- inside it.
    let unmatchedOpen (t : String) : Option Nat := Id.run do
      let mut d := 0
      let mut esc := false
      let mut opened : Option Nat := none
      let mut i := 0
      for c in t.toList do
        if esc then esc := false
        else if c == '\\' then esc := true
        else if c == '{' then
          if d == 0 then opened := some i
          d := d + 1
        else if c == '}' then
          d := d - 1
          if d == 0 then opened := none
        i := i + 1
      return if d > 0 then opened else none
    -- What a part has to wrap, as the text before it, the text wrapped and
    -- the text after: a part that stands alone, less the spaces around it
    -- (a control space, `\ `, keeps its); else the text before the brace a
    -- part at depth 0 leaves open, less a trailing `_` or `^`, when that
    -- stands alone.
    let toWrap (t : String) (depth : Nat) : Option (String × String × String) :=
      if standsAlone t depth then
        let lead := String.ofList (t.toList.takeWhile Char.isWhitespace)
        let trail := String.ofList (t.toList.reverse.takeWhile Char.isWhitespace).reverse
        let core := t.trimAscii.toString
        let (core, trail) := if core.endsWith "\\" && !trail.isEmpty then
            (core ++ " ", (trail.drop 1).toString) else (core, trail)
        some (lead, core, trail)
      else if depth == 0 then
        match unmatchedOpen t with
        | some i =>
          -- Only the brace of a subscript or a superscript: a control word's
          -- own argument (`\frac{`) stays with it.
          let pre := (t.toList.take i).reverse.dropWhile Char.isWhitespace
          if pre.head? == some '_' || pre.head? == some '^' then
            let pre := (pre.tail.dropWhile Char.isWhitespace).reverse
            let lead := String.ofList (pre.takeWhile Char.isWhitespace)
            let core := String.ofList (pre.drop lead.length)
            let rest := String.ofList (t.toList.drop pre.length)
            if standsAlone core 0 then some (lead, core, rest) else none
          else none
        | none => none
      else none
    let anySymbol := Id.run do
      let mut d := 0
      let mut any := false
      for p in parts do
        if let .inl t := p then
          if let some (_, core, _) := toWrap t d then
            if hasSymbol core then any := true
          d := TeX.braceDepth t d
      return any
    let links := (← read).links && (!r.origin.startsWith "pack " || (← read).packLinks) &&
      ((← read).env.find? indexed).isSome
    let wrap (t : String) (depth : Nat) : String :=
      match (if links then toWrap t depth else none) with
      | some (lead, core, rest) =>
        if hasSymbol core || !anySymbol then s!"{lead}\\LeanRef\{{wrapName}}\{{core}}{rest}" else t
      | none => t
    let mut out : Array Doc := #[]
    let mut depth := 0
    let mut holeIdx := 0
    let mut textW := r.width
    let mut partIdx := 0
    let shownCount := (vars.filter (!hidden.contains ·)).size
    let mut shownIdx := 0
    for p in parts do
      partIdx := partIdx + 1
      match p with
      | .inl t =>
        if r.breakBefore && holeIdx > 0 && depth == 0 then out := out.push .brk
        let mut w := texWidth t
        if let some tw := textW then
          w := tw
          textW := some 0
        out := out.push (.text (wrap t depth) w)
        depth := TeX.braceDepth t depth
      | .inr v =>
        if hidden.contains v then
          holeIdx := holeIdx + 1
          continue
        -- The precedence the hole needs: the policy the validator's grammar
        -- shares (`Doc.holeNeeds`); first or last among all the shown holes.
        let need := Doc.holeNeeds r.prec r.assoc depth (partIdx == 1 || partIdx == parts.size)
          (shownIdx == 0) (shownIdx + 1 == shownCount)
        shownIdx := shownIdx + 1
        if r.flatten && !operands.isEmpty && holeIdx == 1 then
          -- The rest of the chain, separated by the text between the holes.
          -- The separator is the text between the two holes.
          let firstHole := (parts.findIdx? (fun p => match p with | .inr _ => true | _ => false)).getD 0
          let sep : String := match (parts[firstHole + 1]? : Option (Sum String String)) with
            | some (Sum.inl t) => t
            | _ => ""
          for (o, i) in operands.toList.drop 1 |>.zip (List.range operands.size) do
            if i > 0 then
              if r.breakBefore && depth == 0 then out := out.push .brk
              out := out.push (.text (wrap sep depth) (texWidth sep))
            out := out.push (.child need (← renderF fuel o))
        else if r.flatten && !operands.isEmpty && holeIdx == 0 then
          out := out.push (.child need (← renderF fuel operands[0]!))
        else if let some (_, xs) := multi.find? (·.1.toString == v) then
          for (a, i) in xs.toList.zip (List.range xs.size) do
            if i > 0 then out := out.push (.text (wrap r.sep depth) (texWidth r.sep))
            out := out.push (.child need (← renderF fuel a))
        else
          match get v with
          | some a => out := out.push (.child need (← renderF fuel a))
          | none => out := out.push (.tex s!"?{v}")
        holeIdx := holeIdx + 1
    return .node r.prec out

  /-- The operands of a chain of a flattening rule. -/
  def collectF (fuel : Nat) (r : NotationRule) (e : Expr) : RenderIn m (Array Expr) := match fuel with
  | 0 => pure default
  | fuel + 1 => do
    match ← (r.tryMatch (← matchHost) e : m _) with
    | some bs =>
      let vs := r.pat.vars
      let a := (bs.find? (·.1 == vs[0]!)).map (·.2)
      let b := (bs.find? (·.1 == vs[1]!)).map (·.2)
      match a, b with
      | some a, some b => return (← collectF fuel r a) ++ (← collectF fuel r b)
      | _, _ => return #[e]
    | none => return #[e]

  /-- `∃ x, p`, and `∃ x ∈ s, p`. -/
  def renderExistsF (fuel : Nat) (e : Expr) : RenderIn m (Option Doc) := match fuel with
  | 0 => pure default
  | fuel + 1 => do
    let some (_, #[.lam n t b bi]) := explicitArgs (← read).env e | return none
    -- `∃ h : p, q`, over a proof the body does not mention, is `p ∧ q`: the
    -- hypothesis is stated, not a vacuous "there is h".
    if (← propOracle (← ctxEnv) #[] t) && !b.hasLooseBVar 0 then return some (← renderF fuel (mkAnd t b))
    withBinder n bi t fun x => do
      let body := b.instantiate1 x
      let v ← varNameT n t
      logAtom v "*" (isVar := true)
      -- `∃ x, x ∈ s ∧ p` is written `∃ x ∈ s, p`.
      if body.isAppOfArity ``And 2 then
        let mem := body.appFn!.appArg!
        if mem.isAppOfArity ``Membership.mem 5 && mem.appArg! == x then
          let s ← renderF fuel mem.appFn!.appArg!
          let p ← renderF fuel body.appArg!
          return some (.node 0 #[.text s!"\\exists {← wrapVar v t} \\in " (texWidth s!"\\exists {v} \\in "),
            .child 50 s, .tex ",\\ ", .brk, .child 0 p])
      let p ← renderF fuel body
      -- With the binders' types shown (`Ctx.explicit`), `∃ x : T, p`, as
      -- `∀` is written: a type the text does not write is found from a
      -- use, which may find another (`∃ j : Fin 100` read at ℕ).
      if (← read).explicit > 0 then
        let ty ← renderF fuel t
        return some (.node 0 #[.text s!"\\exists {← wrapVar v t} : " (texWidth s!"\\exists {v} : "),
          .child 1 ty, .tex ",\\ ", .brk, .child 0 p])
      return some (.node 0 #[.text s!"\\exists {← wrapVar v t},\\ " (texWidth s!"\\exists {v},\\ "), .brk, .child 0 p])

  /-- `∀` and implication. -/
  def renderForallF (fuel : Nat) (e : Expr) : RenderIn m Doc := match fuel with
  | 0 => pure default
  | fuel + 1 => do
    let .forallE n t b bi := e | delabF fuel e
    let isProp ← propOracle (← ctxEnv) #[] e
    if !b.hasLooseBVars then
      -- An instance binder is left out, unless it states a hypothesis
      -- (`instanceHypothesis?`): then the paper states it (DESIGN §7.6).
      let t ← if bi.isInstImplicit then
          match ← instanceHypothesis? t with
          | some h => pure h
          | none => return ← renderF fuel b
        else pure t
      -- An implication or a function type.
      let arrow := if isProp then "\\implies" else "\\to"
      let lhs ← renderF fuel t
      let rhs ← renderF fuel b
      return .node 25 #[.child 26 lhs, .brk, .tex s!" {arrow} ", .child 25 rhs]
    withBinder n bi t fun x => do
      let body := b.instantiate1 x
      -- Instance binders are not shown.
      if bi.isInstImplicit then return ← renderF fuel body
      let v ← varNameT n t
      logAtom v "*" (isVar := true)
      -- `∀ x, x ∈ s → p` is written `∀ x ∈ s, p`.
      if let .forallE _ dom rest _ := body then
        if !rest.hasLooseBVars && dom.isAppOfArity ``Membership.mem 5 && dom.appArg! == x then
          let s ← renderF fuel dom.appFn!.appArg!
          return .node 0 #[.text s!"\\forall {← wrapVar v t} \\in " (texWidth s!"\\forall {v} \\in "),
            .child 50 s, .tex ",\\ ", .brk, .child 0 (← renderF fuel rest)]
      let ty ← renderF fuel t
      return .node 0 #[.text s!"\\forall {← wrapVar v t} : " (texWidth s!"\\forall {v} : "),
        .child 1 ty, .tex ",\\ ", .brk, .child 0 (← renderF fuel body)]

  /-- A `match` as a case analysis: `\mathsf{case}\ d\ \mathsf{of}\ p_1
  \Rightarrow e_1 \mid \dots`, a branch for each equation of the matcher,
  its patterns and its right-hand side rendered in the notation in scope.
  What cannot be read so is left to Lean's printer. -/
  def renderMatchF (fuel : Nat) (e : Expr) : RenderIn m Doc := match fuel with
  | 0 => pure default
  | fuel + 1 => do
    let some (app, eqnTypes) ← Host.matcher e | delabF fuel e
    let some branches ← matchBranchesF fuel app eqnTypes | delabF fuel e
    let commaJoin (ds : Array Doc) : Array Doc := Id.run do
      let mut out : Array Doc := #[]
      for (d, i) in ds.toList.zip (List.range ds.size) do
        if i > 0 then out := out.push (.tex ",\\ ")
        out := out.push (.child 1 d)
      return out
    let discrs ← app.discrs.mapM (renderF fuel)
    let mut parts : Array Doc :=
      #[.tex "\\mathsf{case}\\ "] ++ commaJoin discrs ++ #[.tex "\\ \\mathsf{of}\\ "]
    let mut first := true
    for (ps, b) in branches do
      unless first do parts := parts ++ #[.brk, .tex " \\mid "]
      first := false
      parts := parts ++ commaJoin ps ++ #[.tex " \\Rightarrow ", .child 1 b]
    let d : Doc := .node 0 parts
    if app.remaining.isEmpty then return d else applyF fuel d app.remaining

  /-- The branches of a matcher application, from the matcher's equations:
  each alternative's patterns and its right-hand side, rendered in the
  notation in scope. `none` when an equation cannot be read. -/
  def matchBranchesF (fuel : Nat) (app : Matcher) (eqnTypes : Array Expr) :
      RenderIn m (Option (Array (Array Doc × Doc))) := match fuel with
  | 0 => pure default
  | fuel + 1 => do
    let nParams := app.params.size
    let nDiscrs := app.discrs.size
    let mut out : Array (Array Doc × Doc) := #[]
    for ty in eqnTypes do
      let branch? ← withTelescope ty none fun _ body => do
        let some (_, lhs, rhs) := body.eq? | return none
        let args := lhs.getAppArgs
        let pats := args.extract (nParams + 1) (nParams + 1 + nDiscrs)
        let alts := args.extract (nParams + 1 + nDiscrs) (nParams + 1 + nDiscrs + app.alts.size)
        let some k := alts.findIdx? (· == rhs.getAppFn) | return none
        let rhsBody := (app.alts[k]!).beta rhs.getAppArgs
        -- The pattern variables take the names the alternative gives them,
        -- made distinct from the names already in scope: a nested `case`
        -- must not show two variables as one.
        withRenames (← patternRenames (app.alts[k]!) rhs.getAppArgs) do
          let ps ← withReader (fun c => { c with inPattern := true }) (pats.mapM (renderF fuel))
          let b ← renderF fuel rhsBody
          return some (ps, b)
      let some branch := branch? | return none
      out := out.push branch
    return some out

  /-- A λ whose body is a `match` on its own variable with one alternative,
  `fun p => match p with | (a, b) => e`: written with the pattern as its
  binder, `\lambda (a, b).\, e`, in the notation in scope, whatever the
  `pattern_matching` style. The pattern reads back as the term it is (a
  pair of variables), under the λ form. `none` for any other λ. -/
  def renderPatternLambdaF (fuel : Nat) (x e : Expr) : RenderIn m (Option Doc) := match fuel with
  | 0 => pure default
  | fuel + 1 => do
    let ctx ← read
    let (host, scopeNow) ← mkOpener
    host.destructure x e fun pat rhs => do
      let scope := ctx.scope ++ (← scopeNow)
      (do
        let p ← withReader (fun c => { c with inPattern := true }) (renderF fuel pat)
        let b ← renderF fuel rhs
        return some (.node 0 #[.tex "\\lambda ", .child Doc.maxPrec p, .tex ".\\,", .child 0 b])
        : RenderIn m (Option Doc)).run { ctx with scope }

  /-- Lean's own rendering, in monospace, for what nothing else covers. The
  text is Lean's, in which the paper's notation and metavariables do not
  apply, and the read-back takes it for any subterm (DESIGN §18.4), so a
  formula that falls back is reported as not validated (#135). -/
  def delabF (fuel : Nat) (e : Expr) : RenderIn m Doc := match fuel with
  | 0 => pure default
  | _ + 1 => do
    let text ← Host.print #[] e
    let line := " ".intercalate ((text.splitOn "\n").map (·.trimAscii.toString))
    let t := s!"\\LeanMathCode\{{TeX.escape line}}"
    if let some problems := (← read).problems then
      let msg := s!"not validated: `{line}` is Lean's own text for a subterm nothing renders, \
        in which the paper's notation does not apply"
      problems.modify (·.push msg)
    logAtom t (← sortOf e) (expr := some e)
    return .text t line.length

end

/-- Render an expression at the top of a formula (`renderF`, with the
fuel): under `problems`, with no atoms yet, the text is read back
(`checked`) and what was read comes with it; else the rendering alone. -/
def renderTop (e : Expr) : RenderIn m (Doc × Option Read) := do
  let ctx ← read
  if let (some problems, none) := (ctx.problems, ctx.atoms) then
    let (d, r) ← checked e problems (atLevel (renderF maxFuel e))
    return (d, some r)
  return (← renderFormF maxFuel e, none)

/-- Render an expression: `renderTop`'s text. -/
def render (e : Expr) : RenderIn m Doc := (·.1) <$> renderTop e
/-- Render an expression without reading it back (`renderFormF`). -/
def renderForm (e : Expr) : RenderIn m Doc := renderFormF maxFuel e
/-- A function applied to arguments (`applyF`). -/
def apply (f : Doc) (args : Array Expr) : RenderIn m Doc := applyF maxFuel f args
/-- Lean's own rendering of what nothing else covers (`delabF`). -/
def delab (e : Expr) : RenderIn m Doc := delabF maxFuel e


/-! ## Lean's host

The extractor renders over `MetaM`: the judgements are Lean's, the locals
are its local context, the printer and the matcher are Lean's, and the logs
are the extractor's references. -/

/-- Lean's printer, for a subterm nothing renders and a tooltip's type, with
the document's namespaces stripped: the one call into Lean's elaborator the
rendering keeps, as a parameter of the context (`Ctx.printer`). -/
def leanPrinter (strip : Array Name) (e : Expr) : MetaM Format := do
  let openDecls := strip.toList.map (OpenDecl.simple · [])
  withTheReader Core.Context (fun ctx => { ctx with openDecls }) (ppExpr e)

/-- Lean's matcher, for a `case`: the application, and the types of its
equations, which the branches are read from (`Ctx.matcher`). -/
def leanMatcher (e : Expr) : MetaM (Option (Matcher × Array Expr)) := do
  unless ← isMatcherApp e do return none
  let some app ← matchMatcherApp? e | return none
  let some eqns ← (try some <$> Match.getEquationsFor app.matcherName catch _ => pure none)
    | return none
  let tys ← eqns.eqnNames.mapM fun n => do return (← getConstInfo n).type
  return some ({ params := app.params, discrs := app.discrs, alts := app.alts, remaining := app.remaining }, tys)

/-- The environment and local context as the gatherer reads them
(`Imprimatur.Gather.Env`). -/
def gatherEnv : MetaM Gather.Env := do
  let env ← getEnv
  let lctx ← getLCtx
  return { find? := env.find?,
           fields := fun n => ((getStructureInfo? env n).map (·.fieldNames)).getD #[],
           isStructure := fun n => isStructure env n,
           fvarType? := fun f => (lctx.find? f).map (·.type),
           reducible := fun n => getReducibilityStatusCore env n matches .reducible }

/-- The holes of a denotation the text left open: its metavariables that
stand for neither a proof nor an instance, which the notation never
writes, but for a type, an implicit argument or a bound variable's type
that the text does not determine (`∃ j, …` over `Fin ?n`). Unification
with the formula would fill them, and so would take the text for the
formula whatever it said there; the renderer shows more instead
(`Ctx.explicit`). -/
def openHoles (t : Expr) : MetaM (Array MVarId) := do
  let t ← instantiateMVars t
  let mut out := #[]
  for m in (t.collectMVars {}).result do
    if ← m.isAssigned then continue
    let ty ← instantiateMVars (← m.getType)
    if ← (try isProp ty catch _ => pure false) then continue
    if (← isClass? ty).isSome then continue
    out := out.push m
  return out

/-- Run under a formula's budget: Lean's heartbeats counted afresh
(`withCurrHeartbeats`), the recursion depth a denotation needs
(`Denote.withDepth`), and a runtime exception (the budget exhausted) caught
as the error it reports. -/
def leanGuard {α : Type} (x : MetaM α) : MetaM (Except String α) := do
  let mctx ← readThe Meta.Context
  let mst ← getThe Meta.State
  let r : Except Exception (α × Meta.State) ←
    (Core.tryCatchRuntimeEx (do return .ok (← withCurrHeartbeats (Denote.withDepth x |>.run mctx mst)))
      (fun ex => return .error ex) : CoreM _)
  match r with
  | .ok (a, st) => set st; return .ok a
  | .error ex => return .error (← ex.toMessageData.toString)

/-- A matcher's application and its equations' types, as a judgement's answer
(`Imprimatur.Judgements`). -/
def encMatcher : Judgements.Enc (Option (Matcher × Array Expr)) := Judgements.encOpt fun (app, eqns) => do
  return Json.mkObj [("params", ← Judgements.encArr Judgements.encTerm app.params),
    ("discrs", ← Judgements.encArr Judgements.encTerm app.discrs),
    ("alts", ← Judgements.encArr Judgements.encTerm app.alts),
    ("remaining", ← Judgements.encArr Judgements.encTerm app.remaining),
    ("eqns", ← Judgements.encArr Judgements.encTerm eqns)]

/-- The marks of the timing and validation logs (`Host.mark`), in Lean's
host and the driver's: the clock, by name. -/
initialize marksRef : IO.Ref (Std.HashMap String Nat) ← IO.mkRef {}

/-- Mark the time under a name. -/
def leanMark (name : String) : IO Unit := do
  let now ← IO.monoMsNow
  marksRef.modify (·.insert name now)

/-- The time between two marks, for each span; `now` is now, and a mark not
set reads as now. -/
def spanFields (spans : List (String × String × String)) : IO (List (String × Json)) := do
  let now ← IO.monoMsNow
  let marks ← marksRef.get
  let at_ (n : String) : Nat := if n == "now" then now else marks.getD n now
  return spans.map fun (f, a, b) => (f, toJson (at_ b - at_ a))

/-- A timing event, its time since a mark and its spans measured here. -/
def leanTiming (kind since : String) (spans : List (String × String × String)) (fields : List (String × Json)) :
    IO Unit := do
  if ← Timing.on then
    let ms := ((← spanFields [("ms", since, "now")]).head?.bind fun (_, j) => j.getNat?.toOption).getD 0
    Timing.event kind ms (fields ++ (← spanFields spans))

/-- A validation log event, its spans measured here. -/
def leanLog (spans : List (String × String × String)) (fields : List (String × Json)) : IO Unit := do
  ValidationLog.event (fields ++ (← spanFields spans))

/-- Lean as the renderer's host. -/
instance instHostMetaM : Host MetaM where
  atomsCell := do return Cell.ofRef (← IO.mkRef #[])
  openedCell := do return Cell.ofRef (← IO.mkRef #[])
  isolated x := x
  framed x := x
  withLocal n bi t k := withLocalDecl n bi t k
  withRenamed rs k := do
    let mut lctx ← getLCtx
    for (f, n) in rs do lctx := lctx.setUserName f n
    withLCtx lctx (← getLocalInstances) k
  localName? f := do return ((← getLCtx).find? f).map (·.userName)
  localType? f := do return ((← getLCtx).find? f).map (·.type)
  localBinderInfo? f := do return ((← getLCtx).find? f).map (·.binderInfo)
  instantiate e := Judgements.recording "instantiate" #[e] #[] (instantiateMVars e) Judgements.encTerm
  attempt x := try some <$> x catch _ => pure none
  guard := leanGuard
  isProp t := Judgements.recording "prop" #[t] #[] (Meta.isProp t) Judgements.encBool
  inferType e := Judgements.recording "type" #[e] #[] (Meta.inferType e) Judgements.encTerm
  defEqR a b := Judgements.recording "defeq" #[a, b] #[] (withReducible (isDefEq a b)) Judgements.encBool
  isProof e := Judgements.recording "proof" #[e] #[] (Meta.isProof e) Judgements.encBool
  typeKey t := Judgements.recording "sortkey" #[t] #[] (sortKey t) Judgements.encStr
  print strip e explicit width :=
    Judgements.recording "print" #[e] (strip.map (·.toString) ++ #[toString explicit, toString width])
      (do
        let fmt ← if explicit then withOptions (pp.explicit.set · true) (leanPrinter strip e) else leanPrinter strip e
        return fmt.pretty width)
      Judgements.encStr
  matcher e := Judgements.recording "matcher" #[e] #[] (leanMatcher e) encMatcher
  isMatcherApp e := Judgements.recording "ismatcher" #[e] #[] (Meta.isMatcherApp e) Judgements.encBool
  moduleOf? n := Judgements.recording "module" #[] #[n.toString]
    (do let env ← getEnv; return env.getModuleIdxFor? n >>= Compat.moduleName? env)
    (Judgements.encOpt (Judgements.encStr ∘ Name.toString))
  litEq := leanLit
  signatureMismatch p bs e := Judgements.recording "signature-mismatch" (#[e] ++ bs.map (·.2))
    (#[toString (repr p)] ++ bs.map (·.1.toString)) (p.signatureMismatch bs e) (Judgements.encOpt Judgements.encStr)
  applyEquation ab args := Judgements.recording "equation" (#[ab.expr] ++ args)
    (#[toString ab.numMVars] ++ ab.paramNames.map (·.toString))
    (do let (_, _, lam) ← openAbstractMVarsResult ab; return lam.beta args) Judgements.encTerm
  denote rules atoms r τ := Judgements.recording "denote" (atoms.filterMap (·.expr) ++ τ.toArray)
    (#[toString (repr r), if τ.isSome then "τ" else "-"] ++ atoms.map Judgements.atomKey)
    (Denote.run rules atoms r τ) Judgements.encDenotation
  wellTyped e insts τ := Judgements.recording "typed" (#[e] ++ insts.map mkMVar ++ τ.toArray)
    #[if τ.isSome then "τ" else "-"] (Denote.wellTyped e insts τ) Judgements.encBool
  agrees e d := Judgements.recording "agrees" (#[e, d.term] ++ d.insts.map mkMVar) #[toString d.gaps]
    (Denote.agrees e d) Judgements.encBool
  openHoles e := Judgements.recording "holes" #[e] #[] (openHoles e) (Judgements.encArr (Judgements.encTerm ∘ mkMVar))
  mvarType? h := Judgements.recording "mvartype" #[mkMVar h] #[]
    (try some <$> instantiateMVars (← h.getType) catch _ => pure none) (Judgements.encOpt Judgements.encTerm)
  record tex explicit verdict e e' den agreed skeleton := Record.record tex explicit verdict e e' den agreed skeleton
  event ev := indexEvents.modify (·.push ev)
  now := IO.monoMsNow
  heartbeats := IO.getNumHeartbeats
  flag name := do return (← IO.getEnv name) == some "1"
  eprintln s := IO.eprintln s
  trace := Denote.trace
  checking := ReadCheck.on
  note kind decided against what := ReadCheck.note kind decided against what
  mark name := leanMark name
  timing kind since spans fields := leanTiming kind since spans fields
  logging := ValidationLog.on
  log spans fields := leanLog spans fields
  docString? n := Judgements.recording "doc" #[] #[n.toString] (do findDocString? (← getEnv) n)
    (Judgements.encOpt Judgements.encStr)
  eqnTypes? n := Judgements.recording "eqns" #[] #[n.toString]
    (do
      let some es ← getEqnsFor? n | return none
      return some (← es.mapM fun e => do return (← getConstInfo e).type))
    (Judgements.encOpt (Judgements.encArr Judgements.encTerm))
  auxiliary n := Judgements.recording "auxiliary" #[] #[n.toString]
    (do let env ← getEnv; return Trust.isRecursive env n || Trust.isAux env n) Judgements.encBool
  delta? e := Judgements.recording "delta" #[e] #[] (Meta.delta? e) (Judgements.encOpt Judgements.encTerm)
  endsInProp t := Judgements.recording "endsinprop" #[t] #[]
    (forallTelescopeReducing t fun _ body => return body.isProp) Judgements.encBool
  signature p := Judgements.recording "signature" #[] #[toString (repr p)] p.signature
    (Judgements.encOpt fun (e, ns) => do return Json.mkObj [("term", ← Judgements.encTerm e), ("names", toJson (ns.map (·.toString)))])
  typeCode strip ty levelParams := Judgements.recording "typecode" #[ty] (strip.map (·.toString) ++ #["|"] ++ levelParams)
    (do
      let openDecls := strip.toList.map (OpenDecl.simple · [])
      let fmt ← withTheReader Core.Context (fun ctx => { ctx with openDecls }) (ppExpr ty)
      let line := " ".intercalate (((fmt.pretty 100000).splitOn "\n").map (·.trimAscii.toString))
      let ctx : Views.LeanCtx := { env := ← getEnv, openDecls, bound := Views.boundNames ty levelParams }
      return (Views.renderLines ctx line "" "", line))
    (fun (a, b) => pure (toJson #[a, b]))
  notationConsts := Judgements.recording "notation-consts" #[] #[]
    (do return (← Compat.notationSources.get).map (·.1)) (Judgements.encArr (Judgements.encStr ∘ Name.toString))
  events := indexEvents.get
  fail msg := throwError msg

end Imprimatur.Render
