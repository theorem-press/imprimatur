/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Imprimatur
import SpliceModel.Summary

/-!
# The development and the notation, as the record gives them

The splicer's model states what a bundle must be for a clean paper to be
true, of a `Development` (what each statement shows, as parts) in a
`Notation` (how a part is printed). This module reads both off the
extractor's own functions, run over the pure host that answers from the
record (`Imprimatur.Replay`): a part's printing is `Views.printPart` run
from the record's own world, and what a view shows is its gatherer
(`proseParts`, `mathPartsWith`, `rulesParts`) run the same way. Each is a
function of the record and its argument (`eval`), since the computations
run isolated (`Render.Host.isolated`).

`Development.ofEnv` and `Notation.ofRules` are the model's development and
notation for a record; `Model.Adequacy` proves the extractor's views, run
over the same host from any state, print what they say
(docs/verified-extraction.md, phase F, step 4).
-/

namespace Imprimatur.Model

open Lean Render Views Replay

/-- What the model's functions are functions of: the record, and the
renderer's context (the notation rules, the notation module's data, the
settings; its cells are the host's own logs). -/
structure Record where
  /-- The record: the judgements and the bundle's table of terms. -/
  env : Replay.Env
  /-- The renderer's context. -/
  ctx : Render.Ctx ReplayM

/-- A computation of the renderer, as a function of the record: run from
the record's own world with nothing logged, its answer. -/
def eval {α : Type} (R : Record) (x : RenderIn ReplayM α) : Except String α :=
  (Replay.run R.env (Replay.initial R.env) (x.run R.ctx)).1

/-- What a computation logs, run the same way. -/
def logs {α : Type} (R : Record) (x : RenderIn ReplayM α) : Replay.Logs :=
  (Replay.run R.env (Replay.initial R.env) (x.run R.ctx)).2.logs

/-- A part printed, as a function of the record; the empty document when
the printing fails (the view then fails, and the model has no rendering
to be true of). -/
def print (R : Record) (p : Part) : Layout.Doc :=
  (eval R (printPart p)).toOption.getD default

/-- The notation the record gives: the validator as the notation module
states it, and each part printed by the renderer. -/
def Notation.ofRules (R : Record) (V : SpliceModel.Validator Part) : SpliceModel.Notation Part :=
  { V with print := print R }

/-- What the development says of its keys beyond their statements: what a
key names and states, whether its proof is trusted, and the hashes
(`Imprimatur.Entry` computes them; the model takes them as given). -/
structure Meta where
  /-- what a key names -/
  kind : Key → Kind
  /-- what a key states, if it is declared -/
  stmt : Key → Option ConstantInfo
  /-- whether a key's proof is trusted -/
  trusted : Key → Bool
  /-- the hash of a statement's meaning -/
  hash : ConstantInfo → Hash
  /-- the hash of a statement as written -/
  sig : ConstantInfo → Hash

/-- The rules of a figure whose items are all rules. -/
def rulesOf : List (Layout.Item Part) → Option (List (Layout.Rule Part))
  | [] => some []
  | .rule ru :: items => (rulesOf items).map (ru :: ·)
  | .missing _ :: _ => none

/-- What the `math` view says of a declaration under a view's options
(`mathPartsWith`, with the view's options parsed). -/
def mathOf (v : View) (c : ConstantInfo) : RenderIn ReplayM (Layout.Math Part) :=
  mathPartsWith c (parseViewSpec v).opts

/-- The development the record gives: the statements are Lean's constants,
and what each view says of one is the extractor's gatherer run over the
record. -/
def Development.ofEnv (M : Meta) (R : Record) (width : Nat) : SpliceModel.Development :=
  { Stmt := ConstantInfo, kind := M.kind, stmt := M.stmt, trusted := M.trusted, hash := M.hash, sig := M.sig,
    Part := Part,
    gather := fun c => (eval R (proseParts c)).toOption,
    ctors := fun c => match c with
      | .inductInfo i => (eval R (rulesParts i.ctors.toArray)).toOption.bind rulesOf
      | _ => none,
    math := fun v c => (eval R (mathOf v c)).toOption,
    width }

end Imprimatur.Model
