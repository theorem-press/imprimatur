/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categories.Lang
import Imprimatur

/-! The notation, with `latex_style categories := strict`. -/

open Cats

latex_style categories := strict
latex_category Prog => "P"
latex_category Rep => r"\overline{P}"
latex_notation lower p => r"\mathsf{lower}(#p)"
latex_category Bundle => "B"
latex_notation Bundle.mk n ps rs => r"#n\langle #ps \mid #rs \rangle"
-- A list of programs is written by the project's rules; a one-element list as
-- its element, a coercion rule whose pattern has a fixed part.
latex_notation Prog.mk n => r"\mathsf{prog}(#n)"
latex_notation List.cons (α := Prog) h t => r"\{#h; #t\}" prec := 5
latex_notation List.cons (α := Prog) h List.nil => "#h"
