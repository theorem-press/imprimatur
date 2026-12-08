/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categories.Lang
import Imprimatur

/-! The notation of `Strict`, with `latex_style grammar_lists := overline`. -/

open Cats

latex_style categories := strict
latex_style grammar_lists := overline
latex_category Prog => "P"
latex_category Rep => r"\overline{P}"
latex_category Bundle => "B"
latex_notation lower p => r"\mathsf{lower}(#p)"
latex_notation Bundle.mk n ps rs => r"#n\langle #ps \mid #rs \rangle"
