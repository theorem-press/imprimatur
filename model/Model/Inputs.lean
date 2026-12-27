/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Model.Verify
import Imprimatur.Environment

/-!
# What the verifier reads of the development, from the bundle

`Model.Inputs` is what the replay reads beside the transcript: where the math
view breaks a line, what each key states, and the renderer's context at
each view. Phase I's verifier loaded them from the development as built.
Here they are a function of the bundle (`inputsOf`,
docs/verified-extraction.md, phase J): the export writes into the bundle
the settings, the notation and the constants the views looked up
(`Imprimatur.Environment`), and `inputsOf` reads them back. The verifier
then asks Lean nothing and loads nothing: that the bundle's environment is
the development's is `imprimatur audit`'s to say.
-/

namespace Imprimatur.Model

open Lean Render

/-- What a key states, of what the bundle's environment says it names: a
declaration is the constant of that name as the bundle has it. -/
def stmtOfStated (r : Environment.Read) : Environment.Stated → Option Stmt
  | .decl n extra => (r.constants[n]?.bind (·.info)).map (.decl · extra)
  | .group g => some (.group g)
  | .display ds => some (.display ds)

/-- The inputs of a bundle that holds no environment, or one that does not
read: no key states anything, so that no entry replays. -/
def noInputs : Inputs :=
  { width := 0, stmt := fun _ => none, base := fun _ => { rules := #[], metavars := #[], used := Prog.usedCell } }

/-- **What the verifier reads of the development, from the bundle.** The
width, what each key states, and the renderer's context at each view (the
context the bundle's environment gives, at the view's notation variant),
read from the bundle's environment over its table of terms. A bundle
exported without its environment has none (`noInputs`), and is refused. -/
def inputsOf (b : FileBundle) : Inputs :=
  match b.environment with
  | none => noInputs
  | some d =>
    match Environment.read b.terms d.json with
    | .error _ => noInputs
    | .ok r =>
      { width := r.width, stmt := fun k => r.stated[k]?.bind (stmtOfStated r),
        base := fun v => { r.ctx with variant := (parseViewSpec v).variant } }

end Imprimatur.Model
