import Minimal.Basic
import Imprimatur

/-! The paper's notation (DESIGN §6.2): this is the only file that imports
`Imprimatur`. -/

open Minimal

-- With the dot: `2#n` would print `double 0` as `20`, which reads as twenty.
latex_notation double n => r"2 \cdot #n" prec := 70
