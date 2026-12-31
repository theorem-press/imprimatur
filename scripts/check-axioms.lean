/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean

/-!
# lint/axioms: the theorems rest on Lean's standard axioms only

Every theorem in the checked modules may depend on `propext`,
`Classical.choice` and `Quot.sound`, and on nothing else: no `sorryAx`, no
axiom of the project's, and no `Lean.ofReduceBool` (`native_decide`).
The arguments are the root module to import and the module prefixes to
check; with none, the splicer's verified code and its proofs
(`SpliceModel`; `Splice.Core.*` and `SpliceModel.*`). Run in `splice/`
with `lake env lean --run ../scripts/check-axioms.lean` after `lake build
SpliceModel`, and in `model/` with `lake env lean --run
../scripts/check-axioms.lean Model Model` after `lake build`; and so in
`completion/`, with `Completion Completion` (scripts/test-all.sh does all three).
-/

open Lean

/-- The axioms a theorem may depend on. -/
def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether a module is among those checked. -/
def checked (prefixes : List Name) (m : Name) : Bool :=
  prefixes.any (·.isPrefixOf m)

def main (args : List String) : IO UInt32 := do
  let root := (args.head?.map String.toName).getD `SpliceModel
  let prefixes := match args.tail? with
    | some (_ :: _) => (args.drop 1).map String.toName
    | _ => [`Splice.Core, `SpliceModel]
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := root }] {}
  let mut thms : Array Name := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let some mod := env.header.moduleNames[idx.toNat]? | continue
    if checked prefixes mod && ci matches .thmInfo _ && !n.isInternal then thms := thms.push n
  let ctx : Core.Context := { fileName := "<check-axioms>", fileMap := default }
  let (bad, _) ← (do
      let mut bad : Array (Name × Array Name) := #[]
      for n in thms do
        let axs ← collectAxioms n
        let extra := axs.filter (!allowed.contains ·)
        unless extra.isEmpty do bad := bad.push (n, extra)
      return bad : CoreM _).toIO ctx { env }
  for (n, extra) in bad do
    IO.eprintln s!"lint/axioms: {n} depends on {extra.toList}, beyond propext, Classical.choice and Quot.sound"
  IO.println s!"axioms: {thms.size} theorems checked"
  return if bad.isEmpty then 0 else 1
