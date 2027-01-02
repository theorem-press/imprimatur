/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Imprimatur.Views.Math
import Imprimatur.Views.Grammar
import Imprimatur.Views.Index

/-!
# Displays of definitions and grammars

Definitions and grammars set as a paper sets them in a display: a titled box
of rows, each a formula with its description flush right.

- **`clauses`**: each definition by its equations, `lhs ≜ rhs`, as
  `\LeanClause{…}{description}` rows. The definition of a type shows its
  category's metavariable (`m ∈ T ≜ …`).
- **`grammar|display`**: each inductive type as a `\LeanCategory{m ∈ T}{…}`
  row, `m ∈ T ::=`, followed by its constructors as `\LeanEntry{…}{…}` rows; a
  structure as a `\LeanRecord{T}{…}` row, `T ≜ {`, followed by its fields, three to
  a row, or, when they are documented, one to a row with its description. Commas part
  the fields, and the last row closes the brace.

A block shows one declaration (its key), or the declarations of a display
(`latex_display "Title" := […]`, whose title is the key). Descriptions are
the docstrings' first sentences, as `\leanslot`s named after what they
describe, so an author's rewording survives regeneration. `imprimatur.sty`
sets the rows in the `LeanDisplay` environment.
-/

namespace Imprimatur.Views

open Lean Meta Render

variable {m : Type → Type} [Monad m] [Host m]

/-- The signature of a definition as a row: the definition applied to its
binders, in the type it returns, `f(x, y) ∈ T`, with the binders' types as
the row's text, `for x ∈ A, y ∈ B`. An instance binder is left out, as the
`math` view leaves it out of a statement; a binder that is a proposition is
written as that proposition. Generic binder names (`a`, `x✝`) are named
after their categories, as in an equation. -/
def signatureRow (d : Name) : RenderIn m String := do
  let ci ← constInfo d
  let ty ← nameEqnBinders ci.type (some d)
  -- Which binders are propositions is the gatherer's to say (`Gather.statement`).
  let parts ← Gather.statement (m := RenderIn m) (fun ctx t => do propOracle (← ctxEnv) ctx t) ty
  withTelescope ty none fun xs body => do
    let lhs ← render (mkAppN (.const d (ci.levelParams.map mkLevelParam)) xs)
    let res ← render body
    let mut binders : Array String := #[]
    for (x, b) in xs.zip parts.binders do
      if b.bi.isInstImplicit then continue
      let t ← scopeType x.fvarId!
      let tTeX := (← render t).render 100000
      if b.role == .hyp then binders := binders.push s!"${tTeX}$"
      else binders := binders.push s!"${← wrapVar (← varNameT (← scopeName x.fvarId!) t) t} \\in {tTeX}$"
    let text := if binders.isEmpty then "" else "for " ++ ", ".intercalate binders.toList
    return s!"\\LeanClause\{{lhs.render 100000} \\in {res.render 100000}}\{{text}}"

/-- Whether `types` (the `clauses` view's option) asks for the signature of
`d`: `types=` asks for every definition's, `types=f,g` for those named. -/
def wantsSignature (types : Option (Array String)) (d : Name) : Bool :=
  match types with
  | none => false
  | some #[] => true
  | some names => names.any fun n => d.toString == n || d.toString.endsWith ("." ++ n)

/-- Whether `include=` and `exclude=` select an equation, by the constants
its left-hand side mentions, named by their last component: for a definition
by cases, `include=randomized,noInterference` keeps the cases of those
constructors. -/
def selectEqn (lhs : Expr) (incl excl : Array String) : Bool :=
  let short (c : Name) := match c with | .str _ s => s | _ => c.toString
  let names := lhs.foldConsts (#[] : Array String) fun c acc => acc.push (short c)
  (incl.isEmpty || names.any incl.contains) && !names.any excl.contains

/-- The body of an equation lemma's type under its binders, with the
binders' variables loose: what `selectEqn` looks at. -/
def eqnBody : Expr → Expr
  | .forallE _ _ b _ => eqnBody b
  | b => b

/-- What the `clauses` view says of definitions, as parts: each definition's
equations that `incl` and `excl` select (`selectEqn`), a left-hand side with
its right-hand side (`equationParts`, as the `math|def` view has them), with
its description; with `types`, its signature row, as text (`signatureRow`);
and, for the definition of a type, the metavariable that ranges over it. -/
def clausesParts (decls : Array Name) (types : Option (Array String) := none)
    (incl excl : Array String := #[]) : RenderIn m (List (Layout.Clause Part)) :=
  Host.isolated do
  let cats := (← read).categories
  let mut cs : Array (Layout.Clause Part) := #[]
  for d in decls do
    let some es ← Host.eqnTypes? d
      | Host.fail s!"{d} has no equations: the clauses view shows definitions"
    noteShown d
    let doc ← docSentence d
    let signature ← if wantsSignature types d then some <$> signatureRow d else pure none
    -- The definition of a type shows the metavariable that ranges over it.
    -- A type former: its type ends in a `Sort` (`Gather.conclusionSort?`).
    let isType := (Gather.conclusionSort? (← constInfo d).type).isSome
    let mv := if isType then (cats.find? (·.1 == d)).map (·.2) else none
    let mut rows : Array (Part × Option Part) := #[]
    for e in es do
      -- `include=` and `exclude=` select equations by the constants of their
      -- left-hand sides.
      let b := eqnBody e
      unless !b.isAppOfArity ``Eq 3 || selectEqn b.appFn!.appArg! incl excl do continue
      rows := rows.push (← equationParts (← nameEqnBinders (restoreEqnNames e) d))
    cs := cs.push { name := d.toString, desc := doc, signature, category := mv, rows := rows.toList }
  return cs.toList

/-- The rows of definitions, `lhs ≜ rhs`: the `clauses` view. What it says,
as parts (`clausesParts`); then each printed; then the shared layout
(`Layout.clausesLayout`): a definition's signature row, with `types`,
precedes its equations, and the description goes with the first equation
shown. -/
def clausesView (decls : Array Name) (types : Option (Array String) := none)
    (incl excl : Array String := #[]) : RenderIn m String := do
  return Layout.clausesLayout (← (← clausesParts decls types incl excl).mapM (·.mapM printPart))

/-- One constructor as an alternative, as a part: the constructor applied
to its arguments, over its binders, with a list of a category written as
its elements (`listOverrides`). What `alternative` renders. -/
def alternativePart (c : ConstantInfo) : RenderIn m Part := do
  withTelescope c.type none fun xs _ => do
    let .ctorInfo i := c | partOf (.const c.name (c.levelParams.map .param))
    let args := xs.extract i.numParams xs.size
    let params := xs.extract 0 i.numParams
    let e := mkAppN (mkAppN (.const c.name (c.levelParams.map .param)) params) args
    let overrides ← listOverrides args
    withReader (fun ctx => { ctx with overrides := ctx.overrides ++ overrides }) do
      partOf e

/-- What the `grammar|display` view says, as parts (`Layout.Production`).
For each type: its head, as text. An inductive type's rows are its
constructors that `incl` and `excl` select, each an alternative
(`alternativePart`). A structure with a documented field is set one field
to a row: a field whose type does not mention the structure's instance is
that type, as a part; one whose type is stated over the fields before it is
text, with `self` written as the category's letter and its fields by name.
A structure with no documented field is text. A structure's fields stand in braces,
which the head opens and the last row closes. -/
def displayGrammarParts (tys : Array Name) (incl excl : Array String := #[]) :
    RenderIn m (List (Layout.Production Part)) :=
  Host.isolated do
  let env := (← read).env
  let cats := (← read).categories
  let mut blocks : Array (Layout.Production Part) := #[]
  for ty in tys do
    let some (.inductInfo i) := env.find? ty | Host.fail s!"{ty} is not an inductive type"
    noteShown ty
    -- The head is the type. An inductive type's has its category's letter, when it has
    -- one: `m ∈ T ::=`. A structure's is the type alone, `T ≜ {`.
    let hasCat := cats.any (·.1 == ty)
    let letter := ((cats.find? (·.1 == ty)).map (·.2)).getD (constTeX (← read).strip ty)
    let tyTeX ← typeTeX ty
    -- The letter stands for the type: the type is its tooltip (docs/variable-types.md).
    let letter ← if hasCat then wrapVar letter (mkConst ty (i.levelParams.map Level.param)) else pure letter
    let isRecord := env.isStructure ty
    let (rowMacro, name) := if isRecord then ("LeanRecord", tyTeX)
      else ("LeanCategory", if hasCat then s!"{letter} \\in {tyTeX}" else tyTeX)
    let head := s!"\\{rowMacro}\{{name}}\{\\leanslot\{{ty}}\{{← docSentence ty}}}"
    let fieldNames := selectNames (if isRecord then env.fields ty else #[]) incl excl
    let documented ← fieldNames.anyM fun f => return (← Host.docString? (ty ++ f)).isSome
    let rows : Array (Layout.ProdRow Part) ← if documented then
        -- A structure whose fields are documented is set one field to a row,
        -- each with its description; the field's type keeps its own binders.
        fieldNames.mapIdxM fun i' f => do
          let post := if i' + 1 == fieldNames.size then "\\;\\}" else ","
          let proj := ty ++ f
          let pci ← constInfo proj
          let pre := s!"\\mathit\{{TeX.escape f.toString}} : "
          let slot := s!"\\leanslot\{{proj}}\{{← docSentence proj}}"
          withTelescope pci.type (some (i.numParams + 1)) fun xs body => do
            let self := xs.back!
            if !body.containsFVar self.fvarId! then
              -- The type says nothing of the instance: it is the part.
              return .formula pre (← partOf body) post slot
            else
              -- Stated over the fields before it: `self` is written as the
              -- category's letter, and its fields by name.
              let fty ← withRenames #[(self.fvarId!, if hasCat then Name.mkSimple letter else `self)] do
                withFieldsNamed ty xs.pop self body fun body =>
                  return (← render body).render 100000
              return .text s!"\\LeanEntry\{{pre}{fty}{post}}\{{slot}}"
      else if isRecord then
        (selectNames i.ctors.toArray incl excl).mapM fun c => do
          let ci ← constInfo c
          withTelescope ci.type none fun xs _ => do
            let fields := xs.extract i.numParams xs.size
            let parts ← fields.mapM fun x => do
              let n := (← scopeName x.fvarId!).eraseMacroScopes.toString
              return s!"\\mathit\{{n}} : {(← render (← scopeType x.fvarId!)).render 100000}"
            -- A record of many fields is set three fields to a row.
            let rows := (List.range ((parts.size + 2) / 3)).map fun k =>
              ",\\ ".intercalate (parts.extract (3 * k) (3 * k + 3)).toList
            return .text s!"\\LeanEntry\{{",}{}\\\\\n\\LeanEntry{".intercalate rows}\\;\\}}\{}"
      else (selectNames i.ctors.toArray incl excl).mapM fun c => do
        return .formula "" (← alternativePart (← constInfo c)) "" s!"\\leanslot\{{c}}\{{← docSentence c}}"
    blocks := blocks.push { head, rows := rows.toList }
  return blocks.toList

/-- The rows of grammars: the `grammar|display` view. What it says, as
parts (`displayGrammarParts`); then each printed; then the shared layout
(`Layout.displayGrammarLayout`). -/
def displayGrammarView (tys : Array Name) (incl excl : Array String := #[]) : RenderIn m String := do
  return Layout.displayGrammarLayout (← (← displayGrammarParts tys incl excl).mapM (·.mapM printPart))

end Imprimatur.Views
