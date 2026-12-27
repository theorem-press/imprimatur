/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Imprimatur.Drive
import Imprimatur.ReplayRun

/-!
# Driving a bundle's views

`imprimatur-export --drive bundle.json` renders every entry's covered views
again as the export will under phase H (docs/verified-extraction.md): each
view's computation as syntax (`Imprimatur.Prog`), run by the driver
(`Imprimatur.Drive`) with Lean as the oracle, and compares the text, the
verdicts and the formula records with the bundle's, as `--replay` does for
the pure host over the record. It is the differential test of the driver
against the export it is to replace; the driver's own theorem (`Drove.replays`)
says that what it renders is what the pure host renders over the transcript
the drive grew.
-/

namespace Imprimatur.DriveRun

open Lean Meta Render Prog Replay Drive

/-- The debug variables the renderer asks of its host (`Host.flag`), as
Lean's host answers them. -/
def flagNames : Array String :=
  #["IMPRIMATUR_VALIDATE_DEBUG", "IMPRIMATUR_VALIDATE_READINGS", "IMPRIMATUR_VALIDATE_STATS"]

/-- The transcript a drive starts from: no judgements, the bundle's table of
terms, the debug variables and switches as Lean's host has them. -/
def startEnv (terms : Array Node) : MetaM Env := do
  let mut set : Array String := #[]
  for n in flagNames do
    if (← IO.getEnv n) == some "1" then set := set.push n
  return { judgements := {}, terms, world₀ := worldOf terms, flags := fun n => set.contains n,
           checking := ← ReadCheck.on, logging := ← ValidationLog.on }

/-- What driving a view found: as the replay reports it (`Replay.Rendered`). -/
def driveView (E : Env) (s : Settings) (variant : Option String) (key view : String)
    (act : Ctx Prog → Prog String) : MetaM (Rendered × RawTable) := do
  let used ← IO.mkRef #[]
  let ctx ← renderCtx s variant used key
  let ctx ← if s.validate then validatingCtx { ctx with problems := some (Cell.ofRef (← IO.mkRef #[])) }
    else pure ctx
  let ctx := { Prog.ctxOf { ctx with view } with atoms := none }
  let d ← drive E { world := E.world₀ } (act ctx)
  let result := match d.out with
    | .ok t => .ok t
    | .error e => .error e
  return ({ result, problems := Render.dedupOnce d.final.logs.problems, formulas := d.final.logs.formulas }, d.raw)

/-- Drive a bundle: each entry's covered views rendered again by the
driver, against the bundle's text, verdicts and formula records. -/
def driveBundle (env : Environment) (b : Bundle (Image TeX) Verdict) (settings : Settings) : IO Report := do
  let coreCtx : Core.Context := { fileName := "<imprimatur-drive>", fileMap := default, maxHeartbeats := 0 }
  let act : MetaM Report := do
    let mut E ← startEnv b.terms
    let mut r : Report := {}
    for (key, e) in b.entries do
      if key.endsWith challengeSuffix then continue
      r := { r with entries := r.entries + 1 }
      let entry := (projectEntries env).find? (·.1 == key)
      let extra := (entry.map (·.2.2)).getD #[]
      let disp := ((projectDisplays env).find? (·.1 == key)).map (·.2)
      let c? : Option ConstantInfo := match entry, disp with
        | some (_, d, _), _ => env.find? d
        | none, some _ => none
        | none, none => env.find? (toName key)
      let group := (projectGroups env).find? (·.title == key)
      for (v, text) in e.statement.views do
        match Driven.viewAct (m := Prog) settings.width c? group disp extra v with
        | none => r := { r with skipped := r.skipped + 1 }
        | some act =>
          r := { r with views := r.views + 1 }
          let (got, raw) ← driveView E settings (parseViewSpec v).variant key v act
          E := E.withRaw raw
          let at_ := s!"{key} ({v})"
          match got.result with
          | .error msg => r := { r with problems := r.problems.push s!"{at_}: the drive failed: {msg}" }
          | .ok text' =>
            unless text' == text do
              r := { r with problems := r.problems.push s!"{at_}: the text differs\n  bundle: {text}\n  drive:  {text'}" }
            if settings.validate then
              let recorded := ((e.statement.validation.find? (·.1 == v)).map (·.2)).getD #[]
              unless got.problems == recorded do
                r := { r with problems := r.problems.push s!"{at_}: the verdicts differ\n  bundle: {recorded}\n  drive:  {got.problems}" }
              let formulas := ((e.statement.formulas.find? (·.1 == v)).map (·.2)).getD #[]
              unless got.formulas == formulas do
                r := { r with problems := r.problems.push s!"{at_}: the formula records differ ({formulas.size} recorded, {got.formulas.size} driven)" }
    return r
  let (rep, _) ← (act.run' {} {}).toIO coreCtx { env }
  return rep

end Imprimatur.DriveRun
