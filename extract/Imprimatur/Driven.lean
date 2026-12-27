/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Imprimatur.Drive
import Imprimatur.Views.Math
import Imprimatur.Views.Rules
import Imprimatur.Views.Grammar
import Imprimatur.Views.Display

/-!
# The export's views, driven

The views the theorem covers (`math`, `prose`, `rules`, `clauses`,
`grammar`), as computations over any host (`viewAct`): the replay runs
them over the pure host (`Imprimatur.ReplayRun`), the driver over syntax.
`runView` is the export's run of such a view under phase H
(docs/verified-extraction.md): the view's program driven with Lean as the
oracle (`Imprimatur.Drive`), from the raw transcript the export has grown so
far, which it grows; then what the pure host logged goes where Lean's host
puts it: the rules used, the index's events, and the formula records,
interned into the export's table by Lean's recorder (`Record.record`) in
the scope each was read in. The export runs the covered views so
(`Entry.runRendered`), unless `IMPRIMATUR_DRIVE=0`.
-/

namespace Imprimatur.Driven

open Lean Meta Render Prog Replay Drive

/-- The computation of a view of an entry, over any host, for the views the
theorem covers; `none` for the others. `c` is the declaration the key
names, `g` the group of rules, `ds` the display's declarations. -/
def viewAct {m : Type → Type} [Monad m] [Host m] (width : Nat) (c : Option ConstantInfo) (g : Option RuleGroup)
    (ds : Option (Array Name)) (extra : Array (String × String)) (v : String) : Option (Ctx m → m String) :=
  let spec := parseViewSpec v
  -- An entry's options are added to its view's, but for `names`, which is
  -- the view's alone: the context a view prints in is the view's.
  let spec := { spec with opts := spec.opts ++ extra.filter (fun (o : String × String) => o.1 != "names") }
  match c with
  | some c =>
    if spec.base == "math" then some (Views.mathViewWith c width spec.opts).run
    else if spec.base == "prose" then some (Views.proseView c width spec.opts).run
    else if spec.base == "rules" then
      let ctors := match c with
        | .inductInfo i => i.ctors.toArray
        | .ctorInfo _ => #[c.name]
        | _ => #[]
      if ctors.isEmpty then none
      else some (Views.rulesView (Views.selectCtors ctors (spec.opt "include") (spec.opt "exclude"))).run
    else if spec.base == "clauses" then
      some (Views.clausesView #[c.name] spec.types (spec.opt "include") (spec.opt "exclude")).run
    else if spec.base == "grammar" && spec.opts.any (·.1 == "display") then
      some (Views.displayGrammarView #[c.name] (spec.opt "include") (spec.opt "exclude")).run
    else if spec.base == "grammar" then
      some (Views.grammarView c (spec.opt "include") (spec.opt "exclude")).run
    else none
  | none =>
    match ds, g, spec.base with
    | some ds, _, "clauses" => some (Views.clausesView ds spec.types (spec.opt "include") (spec.opt "exclude")).run
    | some ds, _, "grammar" => some (Views.displayGrammarView ds (spec.opt "include") (spec.opt "exclude")).run
    | _, some g, "rules" =>
      some (Views.rulesView (Views.selectCtors g.ctors (spec.opt "include") (spec.opt "exclude"))).run
    | _, _, _ => none

/-- Whether the export runs the covered views by the driver: always, but
under `IMPRIMATUR_DRIVE=0`, which runs them in Lean's host as before
phase H, for comparison. -/
def on : IO Bool := return (← IO.getEnv "IMPRIMATUR_DRIVE") != some "0"

/-- The raw transcript the export has grown, across its views. -/
initialize rawRef : IO.Ref RawTable ← IO.mkRef {}

/-- The debug variables the renderer asks of its host (`Host.flag`). -/
def flagNames : Array String :=
  #["IMPRIMATUR_VALIDATE_DEBUG", "IMPRIMATUR_VALIDATE_READINGS", "IMPRIMATUR_VALIDATE_STATS"]

/-- The transcript a drive starts from: the raw transcript so far, no encoded
judgements, the debug variables and switches as Lean's host has them. -/
def startEnv (terms : Array Node) (raw : RawTable) : MetaM Env := do
  let mut set : Array String := #[]
  for n in flagNames do
    if (← IO.getEnv n) == some "1" then set := set.push n
  return { judgements := {}, terms, world₀ := worldOf terms, raw, flags := fun n => set.contains n,
           checking := ← ReadCheck.on, logging := ← ValidationLog.on }

/-- Drive a view over a renderer context of Lean's: its text or error, and
what the pure host logged. -/
def drive (ctx : Ctx MetaM) (act : Ctx Prog → Prog String) (terms : Array Node := #[]) :
    MetaM (Except String String × Logs) := do
  let E ← startEnv terms (← rawRef.get)
  let d ← Drive.drive E { world := E.world₀ } (act { Prog.ctxOf ctx with atoms := none })
  rawRef.set d.raw
  let result := match d.out with
    | .ok t => .ok t
    | .error e => .error e
  return (result, d.final.logs)

/-- The export's run of a covered view by the driver: the text or error,
and the problems found; the rules used, the index's events and the formula
records go where Lean's host puts them. -/
def runView (ctx : Ctx MetaM) (used : IO.Ref (Array String)) (act : Ctx Prog → Prog String) :
    MetaM (Except String String × Array String) := do
  let (r, logs) ← drive ctx act
  used.modify (· ++ logs.used)
  indexEvents.modify (· ++ logs.events)
  for f in logs.rawFormulas do
    discard <| Oracle.withScope f.locals
      (Record.record f.tex f.explicit f.verdict f.part f.normalised f.denotation f.agrees f.skeleton)
  return (r, Render.dedupOnce logs.problems)

end Imprimatur.Driven
