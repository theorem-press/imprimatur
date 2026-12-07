import UkTax.Theorems
import Imprimatur

/-! # How the note writes the UK model

The notation module, outside the host project (external mode). The model keeps
money in whole pence and tax in ticks (one ten-thousandth of a penny), and
writes rates in basis points; the note keeps those units and names the
functions of the closed form. -/

open UkTax

latex_style lists := literal

-- ## Units
-- `100 * y` is the amount £y in pence; `gbp y` is the same by definition.
latex_notation (100 : Int) * y => r"\pounds #y"
latex_notation gbp y => r"\pounds #y" synonym
latex_notation ticksToPence t => r"\mathrm{pence}(#t)"

-- ## Arithmetic
-- Sums and differences of amounts may break before the operator when a display is too wide. The
-- operator is written \mathbin{-}, the same symbol, so that the text is not also read by the core
-- rule for every other type, which would make it ambiguous.
latex_notation (a : Int) + b => r"#a \mathbin{+} #b" prec := 65 break
latex_notation (a : Int) - b => r"#a \mathbin{-} #b" prec := 65 break
-- The positive part is not atomic, so that £ applied to it is parenthesised:
-- £(x⁺) and (£x)⁺ would otherwise read alike.
latex_notation pos x => r"#x^{+}" prec := 1000 assoc := none
latex_notation overlap a b lo hi => r"\left|[#a, #b] \cap [#lo, #hi]\right|"
latex_notation above a b lo => r"\left|[#a, #b] \cap [#lo, \infty)\right|"
-- The slice of an amount that falls in a band, ‖t‖ from lo to hi: the same functions from 0, as the
-- rate schedules use them.
latex_notation overlap 0 b lo hi => r"\|#b\|_{#lo}^{#hi}"
latex_notation above 0 b lo => r"\|#b\|_{#lo}^{\infty}"
-- `step3` writes ceiling division out, -((-a) / b); the rule writes it as the ceiling, and `ceilDiv`, the same
-- by definition, with the same text.
latex_notation -((-a) / b) => r"\left\lceil \frac{#a}{#b} \right\rceil"
latex_notation ceilDiv a b => r"\left\lceil \frac{#a}{#b} \right\rceil" synonym
latex_notation (if c then a else b : Int) => r"\begin{cases} #a & #c \\ #b & \text{else} \end{cases}"
latex_notation List.replicate n a => r"[#a, \dots, #a]_{#n}"
latex_notation Fin n => r"\mathbb{N}_{<#n}"
-- A bounded natural number used as a number: the coercion is invisible.
latex_notation Fin.val j => r"#j"

-- ## The types of the model
latex_notation Params => r"\mathit{Params}"
latex_notation Reading => r"\mathit{Reading}"
latex_notation Person => r"\mathit{Person}"
latex_notation Elections => r"\mathit{Elections}"

-- ## The closed form for 2025-26
latex_notation step3 N => r"S(#N)"
latex_notation bandTax t => r"B(#t)"
latex_notation nsTax p2025 N => r"T(#N)"
latex_notation nsTax p N => r"T_{#p}(#N)"
latex_notation nsStep3 p N => r"S_{#p}(#N)"
latex_notation class1Of y => r"\mathit{NI}(#y)"
latex_notation personalAllowance p2025 a => r"\mathit{PA}(#a)"
latex_notation personalAllowance p a => r"\mathit{PA}_{#p}(#a)"
latex_notation hicbc p2025 a cb => r"\mathit{HICBC}(#a, #cb)"
latex_notation hicbc p a cb => r"\mathit{HICBC}_{#p}(#a, #cb)"
latex_notation hicbcAt cb j => r"\mathit{HICBC}_{#cb}(#j)"
latex_notation childBenefit p2025 ks => r"\mathit{CB}(#ks)"
latex_notation childBenefit p ks => r"\mathit{CB}_{#p}(#ks)"
latex_notation burdenPence true y => r"\mathit{burden}_{\mathrm{Scot}}(#y)"
latex_notation burdenPence false y => r"\mathit{burden}_{\mathrm{rUK}}(#y)"
latex_notation burdenPence s y => r"\mathit{burden}_{#s}(#y)"

-- ## The parameters of a tax year
latex_notation p2025 => r"\mathrm{2025\text{-}26}"
latex_notation Params.personalAllowance p => r"A_{#p}"
latex_notation Params.paIncomeLimit p => r"L_{#p}"
latex_notation Params.basicRateLimit p => r"\mathit{BRL}_{#p}"
latex_notation Params.higherRateLimit p => r"\mathit{HRL}_{#p}"
latex_notation Params.basicRate p => r"\rho^{\mathrm{b}}_{#p}"
latex_notation Params.higherRate p => r"\rho^{\mathrm{h}}_{#p}"
latex_notation Params.additionalRate p => r"\rho^{\mathrm{a}}_{#p}"
latex_notation Params.hicbcThreshold p => r"\theta_{#p}"
latex_notation Params.hicbcStep p => r"\sigma_{#p}"
latex_notation Params.hrlOverride p = none => r"#p \text{ uses the s.\,10(5A) formula}" prec := 50

-- ## Readings of the statute
latex_notation Reading.hmrc => r"\mathrm{HMRC}"
latex_notation ({ psaLiteral := true } : Reading) => r"\mathrm{lit}_{12B}"
latex_notation ({ ras := .mainRatesOnly } : Reading) => r"\mathrm{lit}_{192}"
latex_notation ({ ras := .unconditional } : Reading) => r"\mathrm{unc}_{192}"
latex_notation ({ peMaUnused := true } : Reading) => r"\mathrm{PE}_{\mathit{MA}}"

-- ## Individuals, and the model's computation on them
latex_notation Person.nonSavings x => r"N(#x)"
latex_notation Person.employment x => r"\mathit{wages}(#x)"
latex_notation Person.age x => r"\mathit{age}(#x)"
-- NS(x): x has non-savings income only (the structure `NsOnly`, eight conditions).
latex_notation NsOnly x => r"\mathit{NS}(#x)"
latex_notation (personCalc p2025 Reading.hmrc x {}).liability => r"\mathit{IT}(#x)"
latex_notation (personCalc p2025 r x {}).liability => r"\mathit{IT}^{#r}(#x)"
latex_notation (personCalc p2025 Reading.hmrc x e).class1 => r"\mathit{Class1}(#x)" hide e := _
latex_notation (personCalc p2025 r x e).class1 => r"\mathit{Class1}^{#r}(#x)" hide e := _
latex_notation (personCalc p2025 Reading.hmrc x {}).class4 => r"\mathit{Class4}(#x)"
latex_notation (personCalc p2025 Reading.hmrc x {}).cgt => r"\mathit{CGT}(#x)"
latex_notation (personCalc p2025 r x {}).cgt => r"\mathit{CGT}^{#r}(#x)"
latex_notation (personCalc p2025 Reading.hmrc x {}).totalIncome => r"\mathit{income}(#x)"
latex_notation (personCalc p2025 Reading.hmrc x {}).ch.psa => r"\mathit{PSA}(#x)"
latex_notation (personCalc p2025 r x {}).ch.psa => r"\mathit{PSA}^{#r}(#x)"
latex_notation (householdCalc p2025 Reading.hmrc h).incomeTax => r"\mathit{IT}(#h)"
latex_notation (householdCalc p2025 r h).incomeTax => r"\mathit{IT}^{#r}(#h)"

-- The individuals the theorems name, as records of their non-nil fields: each shape of record its own rule,
-- since the fields left at their defaults are part of the pattern.
latex_notation ({ giftAid := g } : Person) => r"\langle \mathrm{gift}\ \pounds #g \rangle"
latex_notation ({ employment := e, interest := i } : Person) => r"\langle \mathrm{wages}\ \pounds #e,\ \mathrm{interest}\ \pounds #i \rangle"
latex_notation ({ interest := i, dividends := d } : Person) => r"\langle \mathrm{interest}\ \pounds #i,\ \mathrm{dividends}\ \pounds #d \rangle"
latex_notation ({ employment := e, dividends := d, rasGross := c } : Person) => r"\langle \mathrm{wages}\ \pounds #e,\ \mathrm{dividends}\ \pounds #d,\ \mathrm{pension}\ \pounds #c \rangle"
latex_notation ({ employment := e, gains := g, rasGross := c } : Person) => r"\langle \mathrm{wages}\ \pounds #e,\ \mathrm{gains}\ \pounds #g,\ \mathrm{pension}\ \pounds #c \rangle"
latex_notation ({ employment := e, gains := g } : Person) => r"\langle \mathrm{wages}\ \pounds #e,\ \mathrm{gains}\ \pounds #g \rangle"
latex_notation ({ employment := e, trading := t } : Person) => r"\langle \mathrm{wages}\ \pounds #e,\ \mathrm{profits}\ \pounds #t \rangle"
latex_notation ({ employment := e, scottish := true } : Person) => r"\mathsf{Scot}\langle \mathrm{wages}\ \pounds #e \rangle"
latex_notation ({ employment := e, scottish := s } : Person) => r"\langle \mathrm{wages}\ \pounds #e,\ \mathrm{Scottish} = #s \rangle"
latex_notation ({ wages := w } : Adult) => r"\langle \mathrm{wages}\ \pounds #w \rangle"
latex_notation ({ adults := as, married := true } : Household) => r"\mathsf{couple}(#as)"
latex_notation ({ adults := as, married := true, dividends := d } : Household) => r"\mathsf{couple}(#as,\ \mathrm{dividends}\ \pounds #d)"

-- The usual-order charge of s. 25(2)'s comparison.
latex_notation ({ brl := b, hrl := h } : Limits) => r"\langle #b, #h \rangle"
latex_notation (charged p2025 Reading.hmrc l c₁ c₂ t).tax p2025 => r"\mathit{tax}_{#l}(#c₁, #c₂, #t)"

/-! ## The theorems with the units in their types (`UkTax/Typed.lean`)

The typed layer's functions are written as the model's are, in sans-serif: `𝖳(N)` beside `T(N)`. Every
template here differs in its TeX from the model's: the same text at two constants gives a formula two
readings, and a formula over a `Person` reads correctly both ways; and reading back keeps two readings at
most, so a third shared text (`+`, `£`, `⁺`) makes the model's own formulas fail. Where the glyphs should be
the same (`£`, `‖t‖`, `x⁺`) the TeX is a different spelling of the same symbol: `\tpounds` for
`\pounds`, `\lVert` for `\|`, `\mathsf{+}` for `+`. Sums and differences of amounts use the core rule. The
units show where they change: `120p` for the pence `120` as ticks, `pence(t)` for ticks rounded to pence,
and the floor and ceiling to pounds with a `£` subscript. -/

open UkTax.Typed in section
latex_notation Dim => r"\mathit{Dim}"
latex_notation Amount Dim.pounds => r"\mathit{Pounds}"
latex_notation Amount Dim.pence => r"\mathit{Pence}"
latex_notation Amount Dim.ticks => r"\mathit{Ticks}"
latex_notation Amount Dim.bp => r"\mathit{Bp}"
latex_notation Amount d => r"\mathit{Amount}\ #d"
latex_notation Pounds => r"\mathit{Pounds}" synonym
latex_notation Pence => r"\mathit{Pence}" synonym
latex_notation Ticks => r"\mathit{Ticks}" synonym
latex_notation Bp => r"\mathit{Bp}" synonym
latex_notation Amount.val x => r"\underline{#x}"
latex_notation Amount.mk v => r"\langle #v \rangle"
latex_notation (if c then a else b : Pence) => r"\begin{cases} #a & #c \\ #b & \text{otherwise} \end{cases}"
latex_notation (if c then a else b : Ticks) => r"\begin{cases} #a & \text{if } #c \\ #b & \text{otherwise} \end{cases}"
-- Where the units change. The ratio of two amounts of pence is a number, and has its own rule: reading back
-- does not find its instance under the core `/`. A count times an amount, and an amount shared k ways, read
-- back under the core rules.
latex_notation (a : Pence) / (b : Pence) => r"\frac{#a}{#b}"
latex_notation Pounds.pence x => r"\tpounds #x"
latex_notation Amount.percent a pct => r"\lfloor #pct\,\% \text{ of } #a \rfloor"
latex_notation Amount.ticks x => r"#x\mathrm{p}" prec := 1000 assoc := none
latex_notation Amount.pence t => r"\mathsf{pence}(#t)"
latex_notation Amount.poundsFloor x => r"\lfloor #x \rfloor_{\tpounds}"
latex_notation Amount.halfCeilPounds x => r"\left\lceil \tfrac{#x}{2} \right\rceil_{\tpounds}"
-- The arithmetic that keeps its unit, as the model's.
latex_notation UkTax.Typed.pos x => r"#x^{\mathsf{+}}" prec := 1000 assoc := none
latex_notation UkTax.Typed.overlap a b lo hi => r"\lvert[#a, #b] \cap [#lo, #hi]\rvert"
latex_notation UkTax.Typed.above a b lo => r"\lvert[#a, #b] \cap [#lo, \infty)\rvert"
latex_notation UkTax.Typed.overlap 0 b lo hi => r"\lVert #b \rVert_{#lo}^{#hi}"
latex_notation UkTax.Typed.above 0 b lo => r"\lVert #b \rVert_{#lo}^{\infty}"
-- The parameters, read with their units.
latex_notation UkTax.Params.pa p => r"\mathsf{A}_{#p}"
latex_notation UkTax.Params.paLimit p => r"\mathsf{L}_{#p}"
latex_notation UkTax.Params.brl p => r"\mathsf{BRL}_{#p}"
latex_notation UkTax.Params.hrl p => r"\mathsf{HRL}_{#p}"
latex_notation UkTax.Params.rateBasic p => r"\varrho^{\mathrm{b}}_{#p}"
latex_notation UkTax.Params.rateHigher p => r"\varrho^{\mathrm{h}}_{#p}"
latex_notation UkTax.Params.rateAdditional p => r"\varrho^{\mathrm{a}}_{#p}"
latex_notation UkTax.Params.hicbcL p => r"\vartheta_{#p}"
latex_notation UkTax.Params.hicbcX p => r"\varsigma_{#p}"
-- The closed form and the model's computation, in sans-serif.
latex_notation UkTax.Typed.step3 N => r"\mathsf{S}(#N)"
latex_notation UkTax.Typed.bandTax t => r"\mathsf{B}(#t)"
latex_notation UkTax.Typed.nsTax p2025 N => r"\mathsf{T}(#N)"
latex_notation UkTax.Typed.nsTax p N => r"\mathsf{T}_{#p}(#N)"
latex_notation UkTax.Typed.nsStep3 p N => r"\mathsf{S}_{#p}(#N)"
latex_notation UkTax.Typed.class1Of y => r"\mathsf{NI}(#y)"
latex_notation UkTax.Typed.personalAllowance p2025 a => r"\mathsf{PA}(#a)"
latex_notation UkTax.Typed.personalAllowance p a => r"\mathsf{PA}_{#p}(#a)"
latex_notation UkTax.Typed.hicbc p2025 a cb => r"\mathsf{HICBC}(#a, #cb)"
latex_notation UkTax.Typed.hicbc p a cb => r"\mathsf{HICBC}_{#p}(#a, #cb)"
latex_notation UkTax.Typed.hicbcAt cb j => r"\mathsf{HICBC}_{#cb}(#j)"
latex_notation UkTax.Typed.childBenefit p2025 ks => r"\mathsf{CB}(#ks)"
latex_notation UkTax.Typed.childBenefit p ks => r"\mathsf{CB}_{#p}(#ks)"
latex_notation UkTax.Typed.burden true y => r"\mathsf{burden}_{\mathrm{Scot}}(#y)"
latex_notation UkTax.Typed.burden false y => r"\mathsf{burden}_{\mathrm{rUK}}(#y)"
latex_notation UkTax.Typed.burden s y => r"\mathsf{burden}_{#s}(#y)"
latex_notation UkTax.Typed.nonSavings x => r"\mathsf{N}(#x)"
latex_notation UkTax.Typed.liability Reading.hmrc x => r"\mathsf{IT}(#x)"
latex_notation UkTax.Typed.liability r x => r"\mathsf{IT}^{#r}(#x)"
latex_notation UkTax.Typed.class1 Reading.hmrc x => r"\mathsf{Class1}(#x)"
latex_notation UkTax.Typed.class1 r x => r"\mathsf{Class1}^{#r}(#x)"
latex_notation UkTax.Typed.class4 Reading.hmrc x => r"\mathsf{Class4}(#x)"
latex_notation UkTax.Typed.cgt Reading.hmrc x => r"\mathsf{CGT}(#x)"
latex_notation UkTax.Typed.cgt r x => r"\mathsf{CGT}^{#r}(#x)"
latex_notation UkTax.Typed.totalIncome Reading.hmrc x => r"\mathsf{income}(#x)"
latex_notation UkTax.Typed.psa Reading.hmrc x => r"\mathsf{PSA}(#x)"
latex_notation UkTax.Typed.psa r x => r"\mathsf{PSA}^{#r}(#x)"
latex_notation UkTax.Typed.householdIncomeTax Reading.hmrc h => r"\mathsf{IT}(#h)"
latex_notation UkTax.Typed.householdIncomeTax r h => r"\mathsf{IT}^{#r}(#h)"
end
