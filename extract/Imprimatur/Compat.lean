/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean
import Lean.Replay

/-!
# Differences between toolchains

Everything that depends on the Lean version lives here (DESIGN §13). The
supported range, v4.28.0-rc1 to v4.35.0, is declared once, in
`ImprimaturBundle.Toolchain`, which `imprimatur toolchain install` and
`imprimatur-export` enforce. Spikes S1 and S2 found these differences, all
handled below:

- `importModules` takes `level` and `loadExts` on every supported toolchain.
  `loadExts := true` is needed for equation lemmas and matcher information
  (spike S2), and it needs `enableInitializersExecution` first.
- From v4.31, `Elab.runFrontend` turns initializer execution off again, so it
  must be turned back on before a later import (spike S1). `importModules`
  does the same, so each import is preceded by `enableInitializersExecution`.
- Below the `private` level, a public theorem of a `module` file is imported
  as an axiom with no body, and `collectAxioms` gives a wrong answer that
  differs between toolchains. The `ModuleSys` fixture tests this.
-/

namespace Imprimatur.Compat

open Lean

/-- Import modules at the `private` level, so that proof bodies are present
(DESIGN §4, constraint 7). The search path must already be set. -/
unsafe def importPrivate (modules : Array Name) : IO Environment := do
  enableInitializersExecution
  importModules (modules.map fun m => { module := m }) {} (loadExts := true) (level := .private)

/-- Import modules for the kernel alone: at the `private` level, so that
proof bodies are present, and with no extension loaded, so that no
initializer runs. The search path must already be set. -/
def importForKernel (imports : Array Import) : IO Environment :=
  importModules imports {} (loadExts := false) (level := .private)

set_option linter.deprecated false in
/-- Send constants to Lean's kernel again, over an environment
(`Lean.Environment.replay`, the function `leanchecker` is made of): an
error when the kernel refuses one. The name is the one every supported
toolchain has; from v4.35 it is a deprecated synonym. -/
def kernelReplay (consts : Std.HashMap Name ConstantInfo) (env : Environment) : IO Unit :=
  discard <| env.replay consts

/-- Whether `kernelReplay` can be relied on. Before Lean v4.30 the replay
adds each constant to an elaborator's environment and not to the kernel's
alone: private names that two modules share collide there, and the
auxiliary recursors of a nested inductive type are not found again, so an
honest development is refused. -/
def kernelReplayReliable : Bool :=
  Lean.version.major > 4 || (Lean.version.major == 4 && Lean.version.minor ≥ 30)

/-- The modules an environment imports, by index. Read from the header's
array of imports: `EnvironmentHeader.moduleNames` maps over all of them on
every call, which, once per constant, was a third of a Mathlib export's
time. -/
def moduleName? (env : Environment) (idx : ModuleIdx) : Option Name :=
  env.header.modules[idx.toNat]?.map (·.module)

/-- The constants the notation files define, each with the file that
defines it: they are elaborated, not imported, so the environment names no
module for them, and `Entry.sourceOf` finds their source here. -/
initialize notationSources : IO.Ref (Array (Name × String)) ← IO.mkRef #[]

/-- Record the constants `env` holds in its own module that `seen` does
not, as defined by `path`. -/
def recordNotationSources (env : Environment) (seen : NameSet) (path : String) : IO NameSet := do
  let mut seen := seen
  for (n, _) in env.constants.map₂.toList do
    unless seen.contains n do
      seen := seen.insert n
      notationSources.modify (·.push (n, path))
  return seen

/-- Elaborate notation files in-process (DESIGN §6.3 A, spike S1). The first
is elaborated after `import` lines for `modules`; each later file continues
in the environment the previous one left, so its `import`s must already be
imported (by the first file, or `modules`). The environment returned holds
the imported modules at the `private` level, and the files' notation. The
constants a file defines are recorded under its name in `names` (the path
as the configuration writes it), or its path. -/
unsafe def elaborateNotation (paths : Array System.FilePath) (modules : Array Name)
    (names : Array String := #[]) : IO Environment := do
  let nameOf (i : Nat) (path : System.FilePath) : String := names[i]?.getD path.toString
  let some first := paths[0]? | throw (IO.userError "no notation file")
  let text ← IO.FS.readFile first
  -- On the file's first line, so that messages give the file's own lines.
  let header := String.join (modules.toList.map fun m => s!"import {m} ")
  enableInitializersExecution
  let some env ← Elab.runFrontend (header ++ text) {} first.toString `_imprimatur_notation
    | throw (IO.userError s!"{first} has errors (shown above)")
  -- From v4.31, `runFrontend` turns initializer execution off (spike S1).
  enableInitializersExecution
  let mut env := env
  let mut seen ← recordNotationSources env {} (nameOf 0 first)
  for h : i in [1:paths.size] do
    let path := paths[i]
    let text ← IO.FS.readFile path
    let inputCtx := Parser.mkInputContext text path.toString
    let (hdr, parserState, messages) ← Parser.parseHeader inputCtx
    for imp in Elab.headerToImports hdr do
      unless env.header.modules.any (·.module == imp.module) do
        throw (IO.userError s!"{path} imports {imp.module}, which the first notation file \
          ({first}) must import too (later notation files share its environment)")
    let st ← Elab.IO.processCommands inputCtx parserState (Elab.Command.mkState env messages {})
    for m in st.commandState.messages.toList do
      IO.eprint (← m.toString (includeEndPos := true))
    if st.commandState.messages.hasErrors then
      throw (IO.userError s!"{path} has errors (shown above)")
    env := st.commandState.env
    seen ← recordNotationSources env seen (nameOf i path)
    enableInitializersExecution
  return env

end Imprimatur.Compat
