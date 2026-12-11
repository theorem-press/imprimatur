/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Imprimatur.Render
import ImprimaturBundle.Layout
import Imprimatur.Views.Part

/-!
# The `rules` view

Each constructor of an inductive predicate becomes a mathpartir
`\inferrule` (DESIGN §7.3).

**Premises.** A constructor's explicit binders whose type is a proposition
are its premises. They are kept in their source order, after the premise
conventions of DESIGN §7.6 hide some:

- `latex_hide_premise P` hides premises matching `P`;
- `latex_metavar_convention P v => "\val"` hides premises matching `P`, and
  renders the variable `v` they constrain as `\val` (with the variable's own
  subscript).

**Hidden binders.** Implicit and instance binders are never premises.

**The conclusion** is the constructor's result type.

**The label** is chosen in the order of DESIGN §7.4:

1. a `latex_rule_label`;
2. a docstring that starts `Label:` or `Label.`;
3. the constructor's name, prettified (`i_nest` becomes `I-Nest`).

The inductive's `latex_rules` template then places the label (`#`). With
`label_macro`, each rule is preceded by `\macro{Key}{label}%`, so prose can
refer to it.

**Layout** (`Imprimatur.Layout.figureLayout`, the shared module).

```latex
\begin{mathpar}

\inferrule[Label]
  {
    premise \\
    premise
  }
  { conclusion }

\and

…
\end{mathpar}
```
-/

namespace Imprimatur.Views

open Lean Meta Render

variable {m : Type → Type} [Monad m] [Host m]

/-- The words of a constructor's name: its last component, split at `_`. -/
def nameWords (c : Name) : Array String :=
  let last := match c with
    | .str _ s => s
    | _ => c.toString
  (last.splitOn "_").toArray.filter (!·.isEmpty) |>.map fun w =>
    match w.toList with
    | ch :: rest => String.ofList (ch.toUpper :: rest)
    | [] => w

/-- A docstring's label: the text before a leading `:` or `.`, if it is short
and has no spaces (`/-- T-CB: … -/`). -/
def docLabel? (doc : String) : Option String :=
  let doc := doc.trimAscii.toString
  let cut := doc.takeWhile (fun c => c != ':' && c != '.' && c != ' ' && c != '\n')
  let rest := (doc.drop cut.toString.length).toString
  if !cut.isEmpty && cut.toString.length ≤ 20 && (rest.startsWith ":" || rest.startsWith ".") then
    some cut.toString
  else none

/-- A rule's label, and its key (the name without spaces). -/
def ruleLabel (c : Name) (style : Option RulesStyle) : RenderIn m (String × String) := do
  let words := nameWords c
  let key := String.join words.toList
  let sep := (style.map (·.sep)).getD "-"
  let base ← match (← read).ruleLabels.find? (·.1 == c) with
    | some (_, l) => pure l
    | none =>
      let fromName := sep.intercalate words.toList
      if (style.map (·.docLabels)).getD true then
        match ← Host.docString? c with
        | some d => pure ((docLabel? d).getD fromName)
        | none => pure fromName
      else pure fromName
  let template := (style.map (·.label)).getD "#"
  return (template.replace "#" base, key)

/-- The variable a metavariable convention renders, with its subscript:
`v₁` with `\val` gives `\val_{1}`. -/
def conventionTeX (tex : String) (name : Name) : String :=
  let plain := varTeX #[] name
  match plain.splitOn "_" with
  | _ :: sub :: rest => tex ++ "_" ++ "_".intercalate (sub :: rest)
  | _ => tex

/-- One rule, gathered: its label and mark, its premises and its conclusion
rendered. -/
def ruleParts (c : ConstantInfo) (style : Option RulesStyle) : RenderIn m (Layout.Rule Part) := Host.isolated do
  let (label, key) ← ruleLabel c.name style
  let parts ← Gather.statement (m := RenderIn m) (fun ctx t => do propOracle (← ctxEnv) ctx t) c.type
  go parts parts.binders.toList #[] #[] #[] fun premises concl overrides => do
    withReader (fun ctx => { ctx with overrides := ctx.overrides ++ overrides }) do
      let mark := (style.bind (·.labelMacro)).map fun m => { name := m.toList, key := key.toList }
      return { mark, label := label.toList, premises := ← premises.toList.mapM (partOf ·), concl := ← partOf concl }
where
  /-- Open the binders the gatherer sorted: a premise is an explicit binder
  whose type is a proposition (`Gather.premises`), unless a convention hides
  it; a variable a convention renders gets its rendering. -/
  go {α : Type} (parts : Gather.Parts) (bs : List Gather.Binder) (xs : Array Expr) (premises : Array Expr)
      (overrides : Array (FVarId × String))
      (k : Array Expr → Expr → Array (FVarId × String) → RenderIn m α) : RenderIn m α := do
    match bs with
    | [] => k premises (parts.concl.instantiateRev xs) overrides
    | b :: rest =>
      let t := b.type.instantiateRev xs
      withBinder b.name b.bi t fun x => do
        if b.bi.isExplicit && b.role == .hyp then
          -- A premise, unless a convention hides it.
          let mut hidden := false
          let mut overrides := overrides
          for cv in (← read).conventions do
            if let some bs ← (cv.pat.matchExpr (← matchHost) t : m _) then
              hidden := true
              if let some (v, tex) := cv.metavar then
                if let some (_, .fvar f) := bs.find? (·.1 == v) then
                  overrides := overrides.push (f, conventionTeX tex (← scopeName f))
                  Host.event (.convention (← read).key cv.pat.head tex)
          go parts rest (xs.push x) (if hidden then premises else premises.push t) overrides k
        else go parts rest (xs.push x) premises overrides k

/-- The constructors a `rules` block shows: an inductive's, or a group's,
less any `exclude`d, or only the `include`d. Names match on their last
component. -/
def selectCtors (ctors : Array Name) (incl excl : Array String) : Array Name :=
  let short (c : Name) := match c with | .str _ s => s | _ => c.toString
  ctors.filter fun c =>
    (incl.isEmpty || incl.contains (short c)) && !excl.contains (short c)

/-- What a `rules` figure shows, as parts: a rule per constructor, in
order, and a comment for a name that is no constructor. -/
def rulesParts (ctors : Array Name) : RenderIn m (List (Layout.Item Part)) := Host.isolated do
  let env := (← read).env
  let styles := (← read).rulesStyles
  let mut out : Array (Layout.Item Part) := #[]
  for c in ctors do
    match env.find? c with
    | some ci@(.ctorInfo i) =>
      -- The figure displays the inductive its rules belong to, which the
      -- table of conventions points to (a predicate a convention hides).
      noteShown i.induct
      out := out.push (.rule (← ruleParts ci (styles.find? (·.induct == i.induct))))
    | _ => out := out.push (.missing c.toString.toList)
  return out.toList

/-- What a `rules` figure shows, each part printed on one line. -/
def gatherRules (ctors : Array Name) : RenderIn m (List (Layout.Item (List Char))) := do
  (← rulesParts ctors).mapM (·.mapM printText)

/-- The `rules` view of constructors: what the figure shows, laid out by
`Imprimatur.Layout.figureLayout`. The parser reads a rule back only when it
is plain (`Layout.Rule.Plain`: no newline in a formula, a label or a mark,
no brace in a mark's name or key), so a rule that is not plain is reported
as not validated (DESIGN §18.4), where the formulas are. -/
def rulesView (ctors : Array Name) : RenderIn m String := do
  let items ← gatherRules ctors
  if let some problems := (← read).problems then
    for item in items do
      if let .rule ru := item then
        unless ru.plain do
          problems.modify (·.push s!"not plain: the rule {String.ofList ru.label} holds a newline in a formula, its label or its mark, or a brace in its mark, so the figure does not come apart into its rules")
  return Layout.figureLayout items

end Imprimatur.Views
