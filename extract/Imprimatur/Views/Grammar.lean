/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Imprimatur.Render

/-!
# The `grammar` view

An inductive type as a BNF production; a structure as a list of fields
(DESIGN §7.3).

```latex
\begin{LeanGrammar}
\LeanProduction{e}{Terms.}{x_{i}}{\leanslot{Stlc.Tm.var}{A variable.}}
\LeanAlternative{\lambda{:}t.\, e}{\leanslot{Stlc.Tm.lam}{An abstraction.}}
\end{LeanGrammar}
```

**Alternatives.** Each constructor is an alternative: the constructor applied
to variables named after its binders, rendered with the notation in scope.

**The category.** Its metavariable is given by `latex_category T => "e"`;
without one, the type's name is used.

**Descriptions.** Each alternative's description is an author-owned slot
(DESIGN §9.5), identified by the constructor's full name. Its default text
is the constructor's docstring, which the authors may then rewrite.

**Structures.** A structure's fields are listed with `\LeanField{name}{type}{slot}`.
A field's type names the earlier fields plainly: `plan : Fin self.n → Row`
is set as `plan : ℕ_{<n} → Row`, not with `n_{self}`.
-/

namespace Imprimatur.Views

open Lean Meta Render

/-- A slot for an author-owned description. -/
def slot (id : Name) (doc : Option String) : String :=
  s!"\\leanslot\{{id}}\{{TeX.markdown ((doc.getD "").trimAscii.toString)}}"

/-- `k` on a field's type with the structure's earlier fields named plainly:
each projection of `self` becomes a local variable named after its field, so
`Fin self.n` renders as `Fin n`, not as the notation of `Study.n` applied to
`self`. `params` are the structure's parameters, `self` the instance, both
opened from the projection's type. -/
def withFieldsNamed {α : Type} (structName : Name) (params : Array Expr) (self : Expr)
    (body : Expr) (k : Expr → RenderM α) : RenderM α := do
  -- The structure's universe levels are `self`'s type's, read off the binder.
  let selfTy ← match self with
    | .fvar f => pure (← f.getDecl).type
    | _ => inferType self
  let lvls := selfTy.getAppFn.constLevels!
  -- The fields' types at the parameters and `self` (`Gather.fieldTypes`):
  -- the projections' types instantiated, which needs no elaboration.
  let fields := ((Gather.fieldTypes (← gatherEnv) structName lvls params self).map (·.toList)).getD []
  go fields 0 #[] lvls
where
  go (fields : List (Name × Expr)) (idx : Nat) (subst : Array (Expr × Expr)) (lvls : List Level) :
      RenderM α :=
    let replace (e : Expr) := e.replace fun t => (subst.find? (·.1 == t)).map (·.2)
    match fields with
    | [] => k (replace body)
    | (f, fty) :: fs => do
      let proj := mkAppN (.const (structName ++ f) lvls) (params.push self)
      let ty := replace fty
      withLocalDeclD f ty fun v =>
        go fs (idx + 1) (subst.push (proj, v) |>.push (.proj structName idx self, v)) lvls

/-- The letters an index of a grammar's list may take, in order; one a
binder, a category or a metavariable has is passed over. -/
def indexLetters : List String := ["n", "m", "k", "l"]

/-- A constructor's arguments that are lists of a category (`kids : List
Reading`), each rendered as the category's elements: under `latex_style
grammar_lists := dots` as $\mathit{rd}_1, \dots, \mathit{rd}_n$, under
`overline` as $\overline{\mathit{rd}}$; `names` renders none, so the
binder's name shows. The element's letter is what a variable of the
element type would be written as (`varNameT`): the category's under
`categories := strict`, the binder's name otherwise. A second list primes
its letter and takes the next index. A list of a type with no category
keeps its binder name. -/
def listOverrides (args : Array Expr) : RenderM (Array (FVarId × String)) := do
  let style := (← read).grammarLists
  if style == "names" then return #[]
  let names ← args.mapM fun x => do varName (← x.fvarId!.getUserName)
  let taken := names ++ (projectCategories (← getEnv)).map (·.2) ++ (← read).metavars.map (·.tex)
  let mut letters := indexLetters.filter (!taken.contains ·)
  let mut out : Array (FVarId × String) := #[]
  for x in args do
    let ty ← instantiateMVars (← inferType x)
    let (.const h _, #[elem]) := (ty.getAppFn, ty.getAppArgs) | continue
    unless h == ``List || h == ``Array do continue
    let some _ ← categoryLetter? elem | continue
    let base := (← varNameT (← x.fvarId!.getUserName) elem) ++ String.ofList (List.replicate out.size '\'')
    let text ← if style == "overline" then pure s!"\\overline\{{base}}" else do
      let i := letters.head?.getD "n"
      letters := letters.drop 1
      pure s!"{base}_\{1}, \\dots, {base}_\{{i}}"
    out := out.push (x.fvarId!, text)
  return out

/-- One constructor as an alternative. -/
def alternative (c : ConstantInfo) : RenderM String := do
  forallTelescope c.type fun xs _ => do
    -- Only the constructor's own arguments: parameters are not shown.
    let .ctorInfo i := c | return ""
    let args := xs.extract i.numParams xs.size
    let params := xs.extract 0 i.numParams
    let e := mkAppN (mkAppN (.const c.name (c.levelParams.map .param)) params) args
    -- A list of a category is written as its elements (docs/views.md).
    let overrides ← listOverrides args
    withReader (fun ctx => { ctx with overrides := ctx.overrides ++ overrides }) do
      return (← render e).render 100000

/-- The names a block keeps: all, less any `exclude`d, or only the
`include`d; names match on their last component, as `rules` matches
constructors. -/
def selectNames (ns : Array Name) (incl excl : Array String) : Array Name :=
  let short (c : Name) := match c with | .str _ s => s | _ => c.toString
  ns.filter fun c => (incl.isEmpty || incl.contains (short c)) && !excl.contains (short c)

/-- The `grammar` view of an inductive type or structure. -/
def grammarView (c : ConstantInfo) (incl excl : Array String := #[]) : RenderM String := do
  let env ← getEnv
  let .inductInfo i := c | throwError "the grammar view needs an inductive type"
  noteShown c.name
  -- A predicate ends in `Prop`: read off the type (`Gather.conclusionSort?`),
  -- or, where the type ends in a definition, by unfolding it.
  let isPred ← match Gather.conclusionSort? c.type with
    | some l => pure (Gather.isPropSort l)
    | none => forallTelescopeReducing c.type fun _ body => return body.isProp
  if isPred then
    throwError "{c.name} is an inductive predicate; the rules view shows predicates, \
      the grammar view shows inductive types"
  let doc := (← findDocString? env c.name).map (·.trimAscii.toString)
  let strip := (← read).strip
  let hasCat := (projectCategories env).any (·.1 == c.name)
  let cat := match (projectCategories env).find? (·.1 == c.name) with
    | some (_, m) => m
    | none => constTeX strip c.name
  -- The category's letter stands for the type: the type is its tooltip
  -- (docs/variable-types.md).
  let catTeX ← if hasCat then wrapVar cat (mkConst c.name (c.levelParams.map Level.param)) else pure cat
  let mut out : Array String := #["\\begin{LeanGrammar}"]
  if isStructure env c.name then
    -- The header is the type in its notation, with its category's letter
    -- when it has one (`i ∈ Image(τ)`).
    let tyTeX ← forallTelescope c.type fun xs _ => do
      return (← render (mkAppN (.const c.name (c.levelParams.map Level.param)) xs)).render 100000
    let head := if hasCat then s!"{catTeX} \\in {tyTeX}" else tyTeX
    out := out.push s!"\\LeanStructure\{{head}}\{{TeX.markdown (doc.getD "")}}"
    let nparams := match c with | .inductInfo i => i.numParams | _ => 0
    for f in selectNames (getStructureFields env c.name) incl excl do
      let proj := c.name ++ f
      let some pci := env.find? proj | continue
      -- A field's type keeps its own binders (`kind : Key → Kind`): only the
      -- structure's parameters and the `self` binder are opened, `self`
      -- is written as the category's letter, and its fields by their names.
      let ty ← forallBoundedTelescope pci.type (some (nparams + 1)) fun xs body => do
        let self := xs.back!
        let lctx := (← getLCtx).setUserName self.fvarId! (if hasCat then Name.mkSimple cat else `self)
        Meta.withLCtx lctx (← getLocalInstances) do
          withFieldsNamed c.name xs.pop self body fun body =>
            return (← render body).render 100000
      let fdoc ← findDocString? env proj
      out := out.push s!"\\LeanField\{{TeX.escape f.toString}}\{{ty}}\{{slot proj fdoc}}"
  else
    let mut first := true
    for ctor in selectNames i.ctors.toArray incl excl do
      let some cci := env.find? ctor | continue
      let alt ← alternative cci
      let cdoc ← findDocString? env ctor
      if first then
        out := out.push s!"\\LeanProduction\{{catTeX}}\{{TeX.markdown (doc.getD "")}}\{{alt}}\{{slot ctor cdoc}}"
        first := false
      else
        out := out.push s!"\\LeanAlternative\{{alt}}\{{slot ctor cdoc}}"
  return "\n".intercalate (out.push "\\end{LeanGrammar}").toList

end Imprimatur.Views
