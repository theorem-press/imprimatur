/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Imprimatur.Render

/-!
# Parts

A view says what a statement shows as parts, then prints each: the model's
`gather` and `print` (docs/verified-extraction.md, phase F). A part is a
term over the binders the view had opened when it found it, which printing
opens again, with the conventions' renderings of its variables. -/

namespace Imprimatur.Views

open Lean Meta Render

variable {m : Type → Type} [Monad m] [Host m]

/-- A part of a statement, as a view shows it. -/
structure Part where
  /-- The binders in scope, outermost first: name, binder info, and type
  over the binders before it. -/
  scope : Array (Name × BinderInfo × Expr)
  /-- The renderings a metavariable convention gives variables of the scope,
  by position (`Render.Ctx.overrides`). -/
  overrides : Array (Nat × String) := #[]
  /-- Whether the part is a `case`'s pattern (`Render.Ctx.inPattern`). -/
  inPattern : Bool := false
  /-- The term, over the scope. -/
  e : Expr
  deriving Inhabited

/-- The part a term in the renderer's scope is: the scope's binders
abstracted, each type over those before it, and the term over them all. -/
def partOf (e : Expr) (inPattern : Bool := false) : RenderIn m Part := do
  let ctx ← read
  let fvars := ctx.scope.map fun (f, _, _) => Expr.fvar f
  let mut scope : Array (Name × BinderInfo × Expr) := #[]
  for ((f, n, t), i) in ctx.scope.zipIdx do
    let bi := (← Host.localBinderInfo? f).getD .default
    scope := scope.push (n, bi, t.abstract (fvars.extract 0 i))
  let overrides := ctx.overrides.filterMap fun (f, tex) => (ctx.scope.findIdx? (·.1 == f)).map (·, tex)
  return { scope, overrides, inPattern := inPattern || ctx.inPattern, e := e.abstract fvars }

/-- Open a part's scope again, and continue on its term, with the
conventions' renderings in force. -/
def withPart {α : Type} (p : Part) (k : Expr → RenderIn m α) : RenderIn m α :=
  go 0 #[]
where
  go (i : Nat) (xs : Array Expr) : RenderIn m α :=
    if h : i < p.scope.size then
      let (n, bi, t) := p.scope[i]
      withBinder n bi (t.instantiateRev xs) fun x => go (i + 1) (xs.push x)
    else
      withReader (fun c => { c with
          overrides := c.overrides ++ p.overrides.filterMap fun (j, tex) => xs[j]?.bind fun x => x.fvarId?.map (·, tex),
          inPattern := c.inPattern || p.inPattern })
        (k (p.e.instantiateRev xs))
  termination_by p.scope.size - i

/-- A part printed, as a document, with what reading it back found
(`Render.Read`, when the context validates): on its own (`Host.isolated`),
so that both are functions of the part. -/
def printRead (p : Part) : RenderIn m (Doc × Option Read) := Host.isolated (withPart p renderTop)

/-- A part printed, as a document. -/
def printPart (p : Part) : RenderIn m Doc := (·.1) <$> printRead p

/-- A part printed on one line: the text the validator reads back. -/
def printText (p : Part) : RenderIn m (List Char) := do
  return ((← printPart p).render 100000).toList


end Imprimatur.Views
