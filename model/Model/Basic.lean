/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Imprimatur
import SpliceModel.Summary

/-!
# The model of the extractor

The extractor's renderer and views are written over a host
(`Imprimatur.Render.Host`); the splicer's model states what a bundle must be
for a clean paper to be true (`SpliceModel.Development.extract`). This
package joins the two: a development read off Lean's environment, a
notation read off the rules, and the adequacy of the running extractor to
the model's function (docs/verified-extraction.md, phase F).
-/

namespace Imprimatur.Model

open Lean Meta

/-- Both packages are in scope: the extractor's renderer and the splicer's model. -/
example : Type := Imprimatur.Render.Ctx MetaM

example : SpliceModel.Development → Unit := fun _ => ()

end Imprimatur.Model
