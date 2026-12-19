import InformathHost
import Imprimatur

/-! # The note's own notation

The `informath` packs write most of the constants the note uses. These rules
are the note's choices where the packs cannot serve: constants whose rule the
screen left out, and two renderings that read back but say the wrong thing.
A rule here takes precedence over every pack. -/

-- Left out by the screen: the lexicon words `Set.Countable` as it words the
-- type class `Countable`, and `Nat.Perfect` as it words two other constants.
latex_notation Set.Countable s => r"#s \text{ is countable}" prec := 50
latex_notation Nat.Perfect n => r"#n \text{ is perfect}" prec := 50
-- Left out by the screen: `f'(x) = a` reads as an equation between a
-- derivative and a value.
latex_notation HasDerivAt f a x => r"#f \text{ has derivative } #a \text{ at } #x" prec := 50

-- Left out by the screen: the lexicon words `Matrix.IsSymm`, `SetRel.IsSymm`
-- and the forms' `IsSymm` alike, "is symmetric", and the screen keeps one.
latex_notation Matrix.IsSymm A => r"#A \text{ is symmetric}" prec := 50

-- Read back, but wrong: the lexicon writes `\det M` without brackets, so
-- `\det M \cdot N` is the determinant of a product.
latex_notation Matrix.det M => r"\det(#M)"

-- Functions named point-free, and the transpose.
latex_notation Real.exp => r"\exp"
latex_notation Real.log => r"\log"
latex_notation (id : ℝ → ℝ) => r"\mathrm{id}"
latex_notation Matrix.transpose A => r"#A^{\top}"
-- The type class `Countable`, which the lexicon words alike: with the rule
-- for `Set.Countable` above, the screen leaves the pack's rule out, so the
-- note states both, and the read-back tells them apart by sort.
latex_notation Countable α => r"#α \text{ is countable}" prec := 50
