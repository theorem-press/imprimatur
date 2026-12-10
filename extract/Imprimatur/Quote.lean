/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Imprimatur.Entry
import Imprimatur.Validate

/-!
# Quoting the validator's objects

A paper's Lean that imports `Imprimatur` may name what the validator
makes of its notation, as literals it can compute with and prove about
(docs/quoting.md): the production of a rule, the productions of a
namespace's rules, the built-in forms, and, for a statement, the TeX the
renderer writes for its conclusion and the atoms it logs. Each elaborator
runs the extractor's own code at elaboration time, so a change to the
notation changes the value when the paper is next built.
-/

namespace Imprimatur.Quote

open Lean Elab Term Meta Views Render

deriving instance ToExpr for Validate.Sym
deriving instance ToExpr for Validate.Prod

/-- The project's rule for `c`: at the default notation, not a synonym. -/
def ruleFor (c : Name) : MetaM NotationRule := do
  match (projectRules (← getEnv)).find? (fun r => r.head == c && r.variant.isNone && !r.synonym) with
  | some r => return r
  | none => throwError "no notation rule for {c}"

/-- `imprimatur_production% C`: the production (`Validate.ofRule`) of the
project's rule for the constant `C`. -/
syntax (name := production) "imprimatur_production% " ident : term

/-- Elaborate `imprimatur_production%`. -/
@[term_elab production] def elabProduction : TermElab := fun stx _ => do
  let c ← realizeGlobalConstNoOverloadWithInfo stx[1]
  let some p := Validate.ofRule (← ruleFor c) | throwError "the rule for {c} has no production"
  return toExpr p

/-- `imprimatur_productions% NS`: the productions of every project rule,
at the default notation, whose head is a constant of the namespace `NS`. -/
syntax (name := productions) "imprimatur_productions% " ident : term

/-- Elaborate `imprimatur_productions%`. -/
@[term_elab productions] def elabProductions : TermElab := fun stx _ => do
  let ns := stx[1].getId
  let rules := (projectRules (← getEnv)).filter fun r => r.variant.isNone && ns.isPrefixOf r.head
  return toExpr (rules.filterMap Validate.ofRule)

/-- `imprimatur_builtins%`: the built-in forms (`Validate.builtins`) under
the project's styles. -/
syntax (name := builtins) "imprimatur_builtins%" : term

/-- Elaborate `imprimatur_builtins%`. -/
@[term_elab builtins] def elabBuiltins : TermElab := fun _ _ => do
  let env ← getEnv
  let style (k v : String) := (projectStyles env).find? (·.1 == k) == some (k, v)
  return toExpr (Validate.builtins (style "applied_variables" "call") (style "applied_variables" "subscript")
    (style "pattern_matching" "cases") (style "lists" "literal"))

/-- The namespaces a quote strips (`stripping [A, B]`). -/
def stripOf (stx : Syntax) : Array Name :=
  if stx.isNone then #[] else (stx[2].getSepArgs.map (·.getId))

/-- Render the conclusion of the statement `stx` (a proposition, its
binders the variables and hypotheses) as the renderer does for a theorem:
the variables opened, the metavariable conventions applied, the project's
notation in scope; the TeX, and the atoms logged. -/
def renderStatement (stx : Syntax) (strip : Array Name) : TermElabM (String × Array Atom) := do
  let ty ← elabType stx
  let ty ← instantiateMVars ty
  Term.synthesizeSyntheticMVarsNoPostponing
  let used ← IO.mkRef #[]
  let ctx ← Imprimatur.renderCtx { stripNamespaces := strip } none used
  let atoms ← IO.mkRef #[]
  let ctx := { ctx with atoms := some (Render.Cell.ofRef atoms) }
  -- The rendering, in the renderer's monad: named, so that every toolchain
  -- elaborates the `do` under the monad it is in, not this elaborator's.
  let act : RenderM String := statementParts ty fun _ hyps concl => withConventions hyps fun _ => do
    return (← render concl).render 100000
  let tex ← act.run ctx
  return (tex, ← atoms.get)

/-- `imprimatur_tex% STMT`, `imprimatur_tex% STMT stripping [NS, …]`: the
TeX the renderer writes for the conclusion of the statement, wrappers
and all, with the named namespaces stripped from constants' names. -/
syntax (name := tex) "imprimatur_tex% " term (" stripping " "[" ident,* "]")? : term

/-- Elaborate `imprimatur_tex%`. -/
@[term_elab tex] def elabTex : TermElab := fun stx _ => do
  let (t, _) ← renderStatement stx[1] (stripOf stx[2])
  return toExpr t

/-- `imprimatur_atoms% STMT`, with `stripping` as for `imprimatur_tex%`:
the leaf productions of the atoms the renderer logs while writing the
statement's conclusion (`Validate.atomProd`, each once), as the validator
adds them to a formula's grammar. -/
syntax (name := atoms) "imprimatur_atoms% " term (" stripping " "[" ident,* "]")? : term

/-- Elaborate `imprimatur_atoms%`. -/
@[term_elab atoms] def elabAtoms : TermElab := fun stx _ => do
  let (_, as) ← renderStatement stx[1] (stripOf stx[2])
  return toExpr (Render.leaves as)

end Imprimatur.Quote
