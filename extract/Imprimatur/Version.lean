/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import ImprimaturBundle.Toolchain

/-!
# Version information
-/

namespace Imprimatur

/-- The version of the extractor. -/
def version : String := "0.0.0"

/-- The Lean toolchain this extractor was compiled with, as in a
`lean-toolchain` file's version part (`v4.31.0`, `v4.28.0-rc1`). -/
def leanVersion : String := "v" ++ Lean.versionString

/-- The toolchains this extractor supports, `v4.28.0-rc1 to v4.35.0`
(`Imprimatur.Toolchain.supported`, DESIGN §13). -/
def supportedToolchains : String := Toolchain.supportedText

/-- Why this extractor refuses to run, if it does: it was built with a
toolchain outside the supported range (`Imprimatur.Toolchain.check`). -/
def toolchainProblem? : Option String :=
  match Toolchain.check leanVersion with
  | .ok () => none
  | .error e => some e

end Imprimatur
