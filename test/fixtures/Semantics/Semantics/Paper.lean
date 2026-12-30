/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Semantics.Lang
import Imprimatur

/-! The paper's notation: judgements, metavariables, conventions and groups. -/

open Stlc

latex_notation HasType Γ e t => r"#Γ \vdash #e : #t" prec := 10
latex_notation Step e e' => r"#e \longrightarrow #e'" prec := 10
latex_notation Tm.var i => r"x_{#i}"
latex_notation Tm.lam t e => r"\lambda{:}#t.\, #e" prec := 0
latex_notation Tm.app e₁ e₂ => r"#e₁\; #e₂" prec := 100
latex_notation Tm.unit => r"()"
-- A structure without a category, headed in the grammar view by its notation.
latex_notation Claim => r"\mathit{Claim}"
latex_notation Ty.base => r"\mathsf{b}"
latex_notation Ty.arrow a b => r"#a \to #b" prec := 25
-- A type the notation writes as one word: a tooltip says `Context (Ctx)`.
latex_notation Ctx => r"\mathit{Context}"
latex_notation List.cons t Γ => r"#Γ, #t" prec := 20
latex_notation lookup Γ i = some t => r"#Γ(#i) = #t" prec := 50
latex_notation subst e v => r"#e[#v]"
-- A grammar's list of children: `kids` is written `kids_1, \dots, kids_n`
-- (`latex_style grammar_lists`), its elements under the loose categories.
latex_notation Tree.leaf e => r"\lceil #e \rceil"
latex_notation Tree.node n ks => r"#n[#ks]"

-- Values are written v, and their IsValue premises are left implicit; a
-- theorem binds such a variable in the predicate, written Val.
latex_metavar_convention IsValue v => r"\val"
latex_notation IsValue => r"\mathit{Val}"
-- Well-formedness side conditions are not shown.
latex_hide_premise Ctx.WF _

-- Step rules are labelled (\longrightarrow-App Left), with words separated
-- by a space, and can be referred to. Their docstrings are prose, not labels.
latex_rules Step label := r"($\longrightarrow$-#)" label_macro := "rulelabel" sep := " " doc_labels := false
latex_rule_label Step.app_right "App-R"

-- The paper's binder names are TeX, and applied variables are written f(x).
latex_style names := raw
latex_style applied_variables := call

-- A key that is a title rather than a name, with an option for its views.
latex_entry "Preservation" => Stlc.step_app options := "forall"

latex_group "Typing and evaluation" := [HasType.app, Step.beta, Step.app_left]
-- Displays: definitions as `lhs ≜ rhs` rows (clauses), and types as grammar
-- rows (grammar|display), each block keyed by its title.
latex_display "Lookup and size" := [lookup, size]
latex_display "Types and terms" := [Ty, Tm]
-- A title that also names a declaration (core's `Prod`) is the display's.
latex_display "Prod" := [Ty]
latex_display "Run" := [Run]

latex_category Tm => "e"
latex_category Ty => r"\tau"
latex_category Tree => "T"

/-- A custom view (DESIGN §7.3): the names of an inductive's rules, as a list. -/
@[latex_view "fixture.rulelist"]
def ruleList : Imprimatur.ViewFn := fun key c _ => do
  match c with
  | some (.inductInfo i) =>
    return s!"\\textsf\{{key}}: " ++ ", ".intercalate (i.ctors.map fun n => n.getString!)
  | _ => return s!"\\textsf\{{key}}"

/-! ## Quoting the validator's objects (docs/quoting.md)

The production of reduction's rule, the productions of every rule of
`Stlc`, the built-in forms, and the TeX and atoms of a step, as the
validator sees them. -/

/-- The production of reduction's rule. -/
def stepProd : Imprimatur.Validate.Prod := imprimatur_production% Step

/-- The productions of the rules of `Stlc`. -/
def stlcProds : Array Imprimatur.Validate.Prod := imprimatur_productions% Stlc

/-- The built-in forms, under this paper's styles. -/
def forms : Array Imprimatur.Validate.Prod := imprimatur_builtins%

/-- The TeX of a step between a value and a term, its wrappers included. -/
def stepTeX : String := imprimatur_tex% ∀ (v e : Tm), IsValue v → Step v e stripping [Stlc]

/-- Its atoms: the value and the term. -/
def stepAtoms : Array Imprimatur.Validate.Prod :=
  imprimatur_atoms% ∀ (v e : Tm), IsValue v → Step v e stripping [Stlc]

/-- The grammar the validator builds for the step: the one rule whose
tokens occur, and the two atoms. -/
def stepGrammar : Imprimatur.Validate.Grammar :=
  Imprimatur.Validate.formulaGrammar (stlcProds ++ forms) stepAtoms (Imprimatur.Validate.tokenize stepTeX)

/-- The production, as the rule declares it: holes of terms at the rule's
precedence on the left and one above on the right. -/
theorem stepProd_eq : stepProd = { name := "Stlc.Step", sort := "Prop", prec := 10, syms := [.hole "Stlc.Tm" 10, .tok "\\longrightarrow", .hole "Stlc.Tm" 11], order := some #[0, 1] } := by decide

/-- The production of application's rule: two holes side by side, since the
space between them is no token. -/
def appProd : Imprimatur.Validate.Prod := imprimatur_production% Tm.app

/-- Lean's own application, side by side too. -/
def applyForm : Array Imprimatur.Validate.Prod := forms.filter (·.name == "application")

/-- The validator's grammar for the step is the rule, the two applications,
and the two atoms: of the rules of `Stlc` and the built-in forms, one has
all its tokens in the formula, and an application has none to look for. -/
theorem stepGrammar_eq : stepGrammar = Imprimatur.Validate.Grammar.of (#[stepProd, appProd] ++ applyForm ++ #[Imprimatur.Validate.atomProd "\\val" "Stlc.Tm", Imprimatur.Validate.atomProd "e" "Stlc.Tm"]) := by decide +kernel

/-- error: prose is a view of imprimatur's own; give yours another name, such as "paper.prose" -/
#guard_msgs in
/-- A project may not put a view of its own in the place of a built-in one. -/
@[latex_view "prose"]
def notProse : Imprimatur.ViewFn := fun _ _ _ => return "Then $0 = 1$."
