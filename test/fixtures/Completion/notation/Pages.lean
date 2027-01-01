import Pages
import Imprimatur

/-! The notation of the document: it hides some things on purpose. -/

open Pages

latex_notation Pages.Tag X => r"\mathit{Tag}(#X)"
latex_notation Pages.Tag.tag => r"\bullet"
latex_notation Pages.Pair X a b => r"#a \parallel #b" prec := 50
latex_notation DecidableEq X => r"\mathsf{DecidableEq}(#X)"
latex_notation ite c a b => r"\mathsf{if}\ #c\ \mathsf{then}\ #a\ \mathsf{else}\ #b" prec := 10

latex_notation Pages.Tm => r"\mathit{Tm}"
latex_notation Pages.Tm.unit => r"()"
latex_notation Pages.Tm.lam e => r"\lambda.\, #e" prec := 0
latex_notation Pages.Tm.app e f => r"#e\; #f" prec := 100
latex_notation Pages.Value v => r"#v \in \mathit{Val}" prec := 50 synonym
latex_notation Pages.Value => r"\mathit{Val}"
latex_notation Pages.Step e f => r"#e \longrightarrow #f" prec := 10
latex_notation Pages.depth e => r"\mathsf{depth}(#e)"
latex_notation Pages.head e => r"\mathsf{head}(#e)"
latex_notation Pages.both a b => r"\mathsf{both}(#a, #b)"
latex_notation Pages.full n => r"\mathsf{full}(#n)"
latex_notation Pages.whole n => r"\mathsf{full}(#n)"
latex_notation Pages.kept n => r"\mathsf{kept}(#n)"
latex_notation Pages.bare n => r"\mathsf{kept}(#n)"
latex_notation Option.none => r"\mathsf{none}"
latex_notation Option.some x => r"\mathsf{some}(#x)"
latex_notation Option.map f o => r"\mathsf{map}(#f, #o)"
latex_notation Prod.mk a b => r"(#a, #b)"

latex_metavar_convention Pages.Value v => r"V"
latex_hide_premise Pages.Closed e
latex_style pattern_matching := cases
