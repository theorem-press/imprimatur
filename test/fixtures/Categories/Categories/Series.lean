/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categories.Lang
import Imprimatur

/-! A notation with `latex_style series_comma := on`. -/

open Cats

latex_style series_comma := on
latex_notation lower p => r"\mathsf{lower}(#p)"
