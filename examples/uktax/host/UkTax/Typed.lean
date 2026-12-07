import UkTax.Theorems

/-!
# The theorems with their units in the types

`Basic.lean` keeps every amount as a plain `Int`, so that `omega` sees it: pounds, pence, ticks (one
ten-thousandth of a penny) and rates in basis points are told apart by names and docstrings only. Nothing
stops a theorem from adding pence to ticks, and nothing says which unit a literal is in.

This module puts the units in the types and restates the theorems of `Theorems.lean` in them. An `Amount d`
is an `Int` tagged with its dimension `d`; the arithmetic that keeps a unit is defined on `Amount d`; the
arithmetic that changes one (pence × basis points = ticks, pounds to pence, ticks rounded to pence) is a named
function or a heterogeneous instance with the units in its signature. A sum of pence and ticks does not
typecheck, and a literal must say what it is: `(1200000 : Ticks)`.

The closed form of `Theorems.lean` §3 is defined again in these types and proved equal to the original, so
the units of each definition are checked, not asserted. Each theorem is then a one-line transport of the
original: the proofs are the model's own. What the layer adds is that a theorem stated here cannot mix its
units up, and the reader sees, in the type of each function, what goes in and what comes out:

| function | in | out |
|---|---|---|
| `step3`, `nsStep3 p` | pence | pence |
| `bandTax`, `nsTax p` | pence | ticks |
| `personalAllowance p` | pence | pounds |
| `class1Of` | pounds | ticks |
| `hicbc p` | pence, pence | pence |
| `hicbcAt` | pence, step | pounds |
| `childBenefit p` | children | pence |
| `burden` | pounds | pence |
| `liability`, `class1`, `class4`, `cgt` | reading, person | ticks |
| `psa`, `totalIncome`, `householdIncomeTax` | reading, person / household | pence |

`Person`, `Household` and `Params` are left as the model has them, in whole pounds (basis points for the
rates, pence for the weekly child benefit): the typed accessors `Params.pa`, `Params.brl`, … read them with
their units. A typed `Person` would be a change to the model itself.
-/

namespace UkTax.Typed

/-! ## Dimensions and amounts -/

/-- The units the model uses. -/
inductive Dim where
  | pounds | pence | ticks | bp
  deriving DecidableEq, Repr

/-- An integer amount in the unit `d`: `⟨v⟩` is the amount whose number is `v`. -/
@[ext] structure Amount (d : Dim) where
  /-- The number inside an amount, without its unit. -/
  val : Int
  deriving DecidableEq, Repr

/-- An amount in whole pounds. -/
abbrev Pounds := Amount .pounds
/-- An amount in whole pence. -/
abbrev Pence := Amount .pence
/-- An amount in ticks, one ten-thousandth of a penny: pence × basis points. -/
abbrev Ticks := Amount .ticks
/-- A rate in basis points (2000 is 20 %). -/
abbrev Bp := Amount .bp

variable {d : Dim}

instance : OfNat (Amount d) n := ⟨⟨n⟩⟩
instance : Add (Amount d) := ⟨fun a b => ⟨a.val + b.val⟩⟩
instance : Sub (Amount d) := ⟨fun a b => ⟨a.val - b.val⟩⟩
instance : Neg (Amount d) := ⟨fun a => ⟨-a.val⟩⟩
instance : Min (Amount d) := ⟨fun a b => ⟨min a.val b.val⟩⟩
instance : Max (Amount d) := ⟨fun a b => ⟨max a.val b.val⟩⟩
instance : LE (Amount d) := ⟨fun a b => a.val ≤ b.val⟩
instance : LT (Amount d) := ⟨fun a b => a.val < b.val⟩
instance (a b : Amount d) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.val ≤ b.val))
instance (a b : Amount d) : Decidable (a < b) := inferInstanceAs (Decidable (a.val < b.val))

/-- A count of amounts: `k * a` is `a` taken `k` times, in the same unit. -/
instance : HMul Int (Amount d) (Amount d) := ⟨fun k a => ⟨k * a.val⟩⟩
/-- An amount shared `k` ways (rounded towards −∞, as `Int` division is), in the same unit. -/
instance : HDiv (Amount d) Int (Amount d) := ⟨fun a k => ⟨a.val / k⟩⟩
/-- The ratio of two amounts of the same unit is a number. -/
instance : HDiv (Amount d) (Amount d) Int := ⟨fun a b => a.val / b.val⟩

/-! ## Where the units change -/

/-- Pence × basis points are ticks. -/
instance : HMul Bp Pence Ticks := ⟨fun r a => ⟨r.val * a.val⟩⟩
instance : HMul Pence Bp Ticks := ⟨fun a r => ⟨a.val * r.val⟩⟩

/-- Pounds to pence, `gbp`. -/
def Pounds.pence (x : Pounds) : Pence := ⟨100 * x.val⟩
/-- `£ y` is the amount `y` pounds in pence. -/
prefix:max "£ " => Pounds.pence

/-- Pence to whole pounds, rounded down (the model's `cb / 100`). -/
def Amount.poundsFloor (x : Pence) : Pounds := ⟨x.val / 100⟩
/-- Half of an amount of pence, rounded up to a whole pound (the model's `ceilDiv _ 200`): ITA 2007 section
35(2)–(3), "reduced by one-half of the excess", "rounded up to the nearest amount which is a multiple of £1". -/
def Amount.halfCeilPounds (x : Pence) : Pounds := ⟨-((-x.val) / 200)⟩
/-- `pct` per cent of an amount, rounded down to the unit: ITEPA 2003 section 681C(2)–(3), "the appropriate
percentage" of the child benefit, "rounded down to the nearest whole number". -/
def Amount.percent (a : Amount d) (pct : Int) : Amount d := ⟨pct * a.val / 100⟩
/-- Pence to ticks, exactly. -/
def Amount.ticks (x : Pence) : Ticks := ⟨10000 * x.val⟩
/-- Ticks to whole pence, rounded down: `ticksToPence`. -/
def Amount.pence (t : Ticks) : Pence := ⟨UkTax.ticksToPence t.val⟩

/-! The value of each operation, for `simp`: an equation between amounts is one between their values. -/

@[simp] theorem val_ofNat {n : Nat} : (no_index (OfNat.ofNat n) : Amount d).val = (OfNat.ofNat n : Int) := rfl
@[simp] theorem val_add (a b : Amount d) : (a + b).val = a.val + b.val := rfl
@[simp] theorem val_sub (a b : Amount d) : (a - b).val = a.val - b.val := rfl
@[simp] theorem val_neg (a : Amount d) : (-a).val = -a.val := rfl
@[simp] theorem val_min (a b : Amount d) : (min a b).val = min a.val b.val := rfl
@[simp] theorem val_max (a b : Amount d) : (max a b).val = max a.val b.val := rfl
@[simp] theorem val_smul (k : Int) (a : Amount d) : (k * a).val = k * a.val := rfl
@[simp] theorem val_divNat (a : Amount d) (k : Int) : (a / k).val = a.val / k := rfl
@[simp] theorem val_ratio (a b : Amount d) : a / b = a.val / b.val := rfl
@[simp] theorem val_bp_mul (r : Bp) (a : Pence) : (r * a).val = r.val * a.val := rfl
@[simp] theorem val_mul_bp (a : Pence) (r : Bp) : (a * r).val = a.val * r.val := rfl
@[simp] theorem val_pence (x : Pounds) : (£ x).val = 100 * x.val := rfl
@[simp] theorem val_poundsFloor (x : Pence) : x.poundsFloor.val = x.val / 100 := rfl
@[simp] theorem val_halfCeilPounds (x : Pence) : x.halfCeilPounds.val = -((-x.val) / 200) := rfl
@[simp] theorem val_percent (a : Amount d) (pct : Int) : (a.percent pct).val = pct * a.val / 100 := rfl
@[simp] theorem val_ticks (x : Pence) : x.ticks.val = 10000 * x.val := rfl
@[simp] theorem val_ticksPence (t : Ticks) : t.pence.val = UkTax.ticksToPence t.val := rfl
theorem le_def (a b : Amount d) : a ≤ b ↔ a.val ≤ b.val := Iff.rfl
theorem lt_def (a b : Amount d) : a < b ↔ a.val < b.val := Iff.rfl

/-! ## The arithmetic that keeps its unit -/

/-- The positive part. -/
def pos (x : Amount d) : Amount d := ⟨UkTax.pos x.val⟩
@[simp] theorem val_pos (x : Amount d) : (pos x).val = UkTax.pos x.val := rfl
/-- Length of the part of `[a, b]` that lies in `[lo, hi]`. -/
def overlap (a b lo hi : Amount d) : Amount d := ⟨UkTax.overlap a.val b.val lo.val hi.val⟩
@[simp] theorem val_overlap (a b lo hi : Amount d) : (overlap a b lo hi).val = UkTax.overlap a.val b.val lo.val hi.val := rfl
/-- Length of the part of `[a, b]` that lies above `lo`. -/
def above (a b lo : Amount d) : Amount d := ⟨UkTax.above a.val b.val lo.val⟩
@[simp] theorem val_above (a b lo : Amount d) : (above a b lo).val = UkTax.above a.val b.val lo.val := rfl

end UkTax.Typed

/-! ## The parameters of a tax year, with their units -/

namespace UkTax.Params
open UkTax.Typed
variable (p : UkTax.Params)
/-- The personal allowance in pounds (ITA 2007 section 35(1)). -/
def pa : Pounds := ⟨p.personalAllowance⟩
/-- The income limit for the allowance in pounds (section 35(2)). -/
def paLimit : Pounds := ⟨p.paIncomeLimit⟩
/-- The basic rate limit in pounds (section 10(5)). -/
def brl : Pounds := ⟨p.basicRateLimit⟩
/-- The higher rate limit in pounds (section 10(5A)). -/
def hrl : Pounds := ⟨p.higherRateLimit⟩
/-- The basic rate in basis points (section 6(2)). -/
def rateBasic : Bp := ⟨p.basicRate⟩
/-- The higher rate in basis points. -/
def rateHigher : Bp := ⟨p.higherRate⟩
/-- The additional rate in basis points. -/
def rateAdditional : Bp := ⟨p.additionalRate⟩
/-- The threshold L of the child benefit charge in pounds, "L is £60,000" (ITEPA 2003 section 681B(1)(a)). -/
def hicbcL : Pounds := ⟨p.hicbcThreshold⟩
/-- The step X of the charge in pounds, "X is £200" (section 681C(2)). -/
def hicbcX : Pounds := ⟨p.hicbcStep⟩
end UkTax.Params

namespace UkTax.Typed

/-! ## The closed form, in its units

Each definition is the model's, written in the typed arithmetic, and `_val` says it computes the same
integer. The definitions are checked for their units by the fact that they typecheck. -/

/-- The personal allowance (pounds) for adjusted net income `a` (pence), s. 35. -/
def personalAllowance (p : UkTax.Params) (a : Pence) : Pounds :=
  pos (((2 : Int) * £ p.pa - pos (a - £ p.paLimit)).halfCeilPounds)

theorem personalAllowance_val (p : UkTax.Params) (a : Pence) :
    (personalAllowance p a).val = UkTax.personalAllowance p a.val := by
  simp [personalAllowance, UkTax.personalAllowance, UkTax.Params.pa, UkTax.Params.paLimit, UkTax.gbp, UkTax.ceilDiv]

/-- Step 3 income (pence) of an individual whose only income is `N` pence of non-savings income. -/
def nsStep3 (p : UkTax.Params) (N : Pence) : Pence := pos (N - £ (personalAllowance p N))

theorem nsStep3_val (p : UkTax.Params) (N : Pence) : (nsStep3 p N).val = UkTax.nsStep3 p N.val := by
  simp [nsStep3, UkTax.nsStep3, personalAllowance_val, UkTax.gbp]

/-- The Step 5 tax (ticks) on it: pence in each band times the band's rate in basis points. -/
def nsTax (p : UkTax.Params) (N : Pence) : Ticks :=
  p.rateBasic * overlap 0 (nsStep3 p N) 0 (£ p.brl)
  + p.rateHigher * overlap 0 (nsStep3 p N) (£ p.brl) (£ p.hrl)
  + p.rateAdditional * above 0 (nsStep3 p N) (£ p.hrl)

theorem nsTax_val (p : UkTax.Params) (N : Pence) : (nsTax p N).val = UkTax.nsTax p N.val := by
  simp [nsTax, UkTax.nsTax, nsStep3_val, UkTax.Params.rateBasic, UkTax.Params.rateHigher,
    UkTax.Params.rateAdditional, UkTax.Params.brl, UkTax.Params.hrl, UkTax.gbp]

/-- Step 3 income (pence) for 2025-26 with the numbers written out: £12,570 less half the excess over £100,000,
rounded up to a pound. -/
def step3 (N : Pence) : Pence := pos (N - £ (pos ((2514000 - pos (N - 10000000)).halfCeilPounds)))

theorem step3_val (N : Pence) : (step3 N).val = UkTax.step3 N.val := by
  simp [step3, UkTax.step3]

/-- Tax (ticks) on Step 3 income `t` (pence) at 20 / 40 / 45 %, limits £37,700 and £125,140. -/
def bandTax (t : Pence) : Ticks :=
  (2000 : Bp) * overlap 0 t 0 3770000 + (4000 : Bp) * overlap 0 t 3770000 12514000
  + (4500 : Bp) * above 0 t 12514000

theorem bandTax_val (t : Pence) : (bandTax t).val = UkTax.bandTax t.val := by
  simp [bandTax, UkTax.bandTax]

/-- Primary Class 1 (ticks) for wages `y` (pounds) below pensionable age, 2025-26: 8 % from £12,570 to
£50,270, 2 % above. -/
def class1Of (y : Pounds) : Ticks :=
  (800 : Bp) * overlap 0 (£ y) 1257000 5027000 + (200 : Bp) * above 0 (£ y) 5027000

theorem class1Of_val (y : Pounds) : (class1Of y).val = UkTax.class1Of y.val := by
  simp [class1Of, UkTax.class1Of]

/-- The high income child benefit charge in pence for adjusted net income `a` (pence) on child benefit `cb`
(pence), ITEPA 2003 section 681C: the percentage is a number, the ratio of two amounts of pence, taken of the
benefit in whole pounds. -/
def hicbc (p : UkTax.Params) (a cb : Pence) : Pence :=
  if a ≤ £ p.hicbcL then 0
  else
    let pct : Int := min 100 ((a - £ p.hicbcL) / £ p.hicbcX)
    £ (cb.poundsFloor.percent pct)

theorem hicbc_val (p : UkTax.Params) (a cb : Pence) : (hicbc p a cb).val = UkTax.hicbc p a.val cb.val := by
  unfold hicbc UkTax.hicbc
  simp only [le_def, val_pence, UkTax.Params.hicbcL, UkTax.Params.hicbcX, UkTax.gbp]
  split <;> simp [*]

/-- Child benefit for the year in pence (S.I. 2006/965 regulation 2, as the model computes it). -/
def childBenefit (p : UkTax.Params) (children : List Nat) : Pence := ⟨UkTax.childBenefit p children⟩

/-- The charge (pounds) at adjusted net income £60,000 + £200 j, for child benefit `cb` (pence). -/
def hicbcAt (cb : Pence) (j : Nat) : Pounds := (hicbc p2025 (£ (⟨60000 + 200 * j⟩ : Pounds)) cb).poundsFloor

theorem hicbcAt_val (cb : Pence) (j : Nat) : (hicbcAt cb j).val = UkTax.hicbcAt cb.val j := by
  simp [hicbcAt, UkTax.hicbcAt, hicbc_val]

/-! ## The model's computation on an individual, with its units -/

/-- Income tax (ticks) on `x` under reading `r`, no elections. -/
def liability (r : Reading) (x : Person) : Ticks := ⟨(personCalc p2025 r x {}).liability⟩
/-- Primary Class 1 contributions (ticks). -/
def class1 (r : Reading) (x : Person) : Ticks := ⟨(personCalc p2025 r x {}).class1⟩
/-- Class 4 contributions (ticks). -/
def class4 (r : Reading) (x : Person) : Ticks := ⟨(personCalc p2025 r x {}).class4⟩
/-- Capital gains tax (ticks). -/
def cgt (r : Reading) (x : Person) : Ticks := ⟨(personCalc p2025 r x {}).cgt⟩
/-- The savings allowance given (pence). -/
def psa (r : Reading) (x : Person) : Pence := ⟨(personCalc p2025 r x {}).ch.psa⟩
/-- Total income (pence). -/
def totalIncome (r : Reading) (x : Person) : Pence := ⟨(personCalc p2025 r x {}).totalIncome⟩
/-- A household's income tax (pence). -/
def householdIncomeTax (r : Reading) (h : Household) : Pence := ⟨(householdCalc p2025 r h).incomeTax⟩
/-- An employee's income tax and Class 1 together (pence) for wages `y` (pounds), Scottish or not. -/
def burden (scottish : Bool) (y : Pounds) : Pence := ⟨UkTax.burdenPence scottish y.val⟩
/-- Non-savings income (pence) of `x`. -/
def nonSavings (x : Person) : Pence := ⟨x.nonSavings⟩

@[simp] theorem val_liability (r : Reading) (x : Person) : (liability r x).val = (personCalc p2025 r x {}).liability := rfl
@[simp] theorem val_class1 (r : Reading) (x : Person) : (class1 r x).val = (personCalc p2025 r x {}).class1 := rfl
@[simp] theorem val_class4 (r : Reading) (x : Person) : (class4 r x).val = (personCalc p2025 r x {}).class4 := rfl
@[simp] theorem val_cgt (r : Reading) (x : Person) : (cgt r x).val = (personCalc p2025 r x {}).cgt := rfl
@[simp] theorem val_psa (r : Reading) (x : Person) : (psa r x).val = (personCalc p2025 r x {}).ch.psa := rfl
@[simp] theorem val_totalIncome (r : Reading) (x : Person) :
    (totalIncome r x).val = (personCalc p2025 r x {}).totalIncome := rfl
@[simp] theorem val_householdIncomeTax (r : Reading) (h : Household) :
    (householdIncomeTax r h).val = (householdCalc p2025 r h).incomeTax := rfl
@[simp] theorem val_burden (s : Bool) (y : Pounds) : (burden s y).val = UkTax.burdenPence s y.val := rfl
@[simp] theorem val_nonSavings (x : Person) : (nonSavings x).val = x.nonSavings := rfl

/-- `transport h` proves a typed equation or inequality from the model's own theorem `h`: it passes to the
values and rewrites each typed operation to the integer it computes, so that nothing is evaluated. -/
syntax "transport " term : tactic
macro_rules
  | `(tactic| transport $h) => `(tactic| (
      first | apply Amount.ext | rw [le_def] | rw [lt_def]
      simp only [val_ofNat, val_add, val_sub, val_neg, val_smul, val_divNat, val_pence, val_poundsFloor,
        val_ticks, val_percent, val_ticksPence, val_bp_mul, val_mul_bp, val_pos, val_overlap, val_above,
        val_liability, val_class1, val_class4, val_cgt, val_psa, val_totalIncome, val_householdIncomeTax,
        val_burden, val_nonSavings, hicbc_val, hicbcAt_val, nsTax_val, bandTax_val, step3_val, class1Of_val,
        personalAllowance_val, nsStep3_val, UkTax.Params.pa, UkTax.Params.paLimit, UkTax.Params.hrl, UkTax.gbp]
      exact $h))

/-! ## The theorems, with their units

In the order of `Theorems.lean`. Each is the original, transported: `Amount.ext` turns an equation between
integers into one between amounts, and the hypotheses on amounts unfold to the originals' on integers. -/

/-! ### 2. The bridge -/

/-- The model's liability of an individual with non-savings income only is the closed form on that income. -/
theorem liability_nsOnly (r : Reading) (x : Person) (hx : NsOnly x) :
    liability r x = nsTax p2025 (pos (nonSavings x)) :=
  Amount.ext (UkTax.liability_nsOnly r x hx)

/-- The model's Class 1 is `class1Of` of the wages, below pensionable age. -/
theorem class1_eq (r : Reading) (x : Person) :
    class1 r x = if x.age < 66 then class1Of (pos ⟨x.employment⟩) else 0 := by
  apply Amount.ext
  have h := UkTax.class1_eq r x {}
  by_cases ha : x.age < 66 <;> simp only [ha, ite_true, ite_false] at h ⊢ <;> exact h

/-! ### 3. The closed form for 2025-26 -/

theorem nsTax_2025 (N : Pence) : nsTax p2025 N = bandTax (step3 N) :=
  Amount.ext (by rw [nsTax_val, bandTax_val, step3_val]; exact UkTax.nsTax_2025 N.val)

theorem step3_mono (N N' : Pence) (h : N ≤ N') : step3 N ≤ step3 N' := UkTax.step3_mono N.val N'.val h

theorem step3_le (N : Pence) (h : 0 ≤ N) : 0 ≤ step3 N ∧ step3 N ≤ N := UkTax.step3_le N.val h

theorem bandTax_mono (t t' : Pence) (h : t ≤ t') : bandTax t ≤ bandTax t' := UkTax.bandTax_mono t.val t'.val h

/-- The three bands partition Step 3 income. -/
theorem bands_sum (t : Pence) (h : 0 ≤ t) :
    overlap 0 t 0 3770000 + overlap 0 t 3770000 12514000 + above 0 t 12514000 = t :=
  Amount.ext (UkTax.bands_sum t.val h)

/-- Tax never rises faster than 45 % of the rise in Step 3 income. -/
theorem bandTax_lip45 (t t' : Pence) (h0 : 0 ≤ t) (h : t ≤ t') :
    bandTax t' - bandTax t ≤ (4500 : Bp) * (t' - t) :=
  UkTax.bandTax_lip45 t.val t'.val h0 h

/-- In the higher rate band the tax is 40 % of the income over the basic rate limit, plus the basic band's tax. -/
theorem bandTax_higher (t : Pence) (h1 : 3770000 ≤ t) (h2 : t ≤ 12514000) :
    bandTax t = (2000 : Bp) * (3770000 : Pence) + (4000 : Bp) * (t - 3770000) :=
  Amount.ext (UkTax.bandTax_higher t.val h1 h2)

theorem bandTax_additional (t : Pence) (h1 : 12514000 ≤ t) :
    bandTax t = (2000 : Bp) * (3770000 : Pence) + (4000 : Bp) * ((12514000 : Pence) - 3770000)
      + (4500 : Bp) * (t - 12514000) :=
  Amount.ext (UkTax.bandTax_additional t.val h1)

/-! ### 4. Monotonicity -/

/-- **Income tax is non-decreasing in income** for every individual with non-savings income only. -/
theorem nsTax_mono (N N' : Pence) (h : N ≤ N') : nsTax p2025 N ≤ nsTax p2025 N' :=
  UkTax.nsTax_mono N.val N'.val h

/-- The same on the model: of two individuals with non-savings income only, the one with more pays no less. -/
theorem liability_mono_nsOnly (r : Reading) (x x' : Person) (hx : NsOnly x) (hx' : NsOnly x')
    (h : nonSavings x ≤ nonSavings x') : liability r x ≤ liability r x' :=
  UkTax.liability_mono_nsOnly r x x' hx hx' h

/-! ### 5. The personal allowance taper -/

/-- **The 60 % band.** From £100,000 to £125,140, every £2 more of income costs exactly £1.20 of income tax. -/
theorem taper_60 (y : Pounds) (h1 : 100000 ≤ y) (h2 : y + 2 ≤ 125140) :
    nsTax p2025 (£ (y + 2)) - nsTax p2025 (£ y) = (120 : Pence).ticks :=
  Amount.ext (UkTax.taper_60 y.val h1 h2)

/-- Pound by pound the 60 % is 40p and 80p in turn. -/
theorem taper_one_pound (y : Pounds) (h1 : 100000 ≤ y) (h2 : y + 1 ≤ 125140) :
    nsTax p2025 (£ (y + 1)) - nsTax p2025 (£ y) = (40 : Pence).ticks ∨
    nsTax p2025 (£ (y + 1)) - nsTax p2025 (£ y) = (80 : Pence).ticks :=
  (UkTax.taper_one_pound y.val h1 h2).imp Amount.ext Amount.ext

/-- **Which pound costs which.** The allowance is £12,570 less half the excess over £100,000, rounded up to a
pound (s. 35(2)–(3)), so it falls by £1 exactly when the excess becomes even: from an even number of pounds the
next pound costs 40p, from an odd one 80p. In the model's terms. -/
theorem taper_parity_int (y : Int) (h1 : 100000 ≤ y) (h2 : y + 1 ≤ 125140) :
    UkTax.nsTax p2025 (100 * (y + 1)) - UkTax.nsTax p2025 (100 * y) = if y % 2 = 0 then 400000 else 800000 := by
  rw [UkTax.nsTax_2025, UkTax.nsTax_2025]
  have a1 : 3770000 ≤ UkTax.step3 (100 * y) := by unfold UkTax.step3 UkTax.pos; omega
  have a2 : UkTax.step3 (100 * (y + 1)) ≤ 12514000 := by unfold UkTax.step3 UkTax.pos; omega
  have a3 : (y % 2 = 0 ∧ UkTax.step3 (100 * (y + 1)) = UkTax.step3 (100 * y) + 100) ∨
      (y % 2 ≠ 0 ∧ UkTax.step3 (100 * (y + 1)) = UkTax.step3 (100 * y) + 200) := by
    unfold UkTax.step3 UkTax.pos; omega
  have e1 := UkTax.bandTax_higher (UkTax.step3 (100 * y)) a1 (by omega)
  have e2 := UkTax.bandTax_higher (UkTax.step3 (100 * (y + 1))) (by omega) a2
  rw [e1, e2]
  split <;> omega

/-- The same with the units: 40p from an even number of pounds, 80p from an odd one. -/
theorem taper_parity (y : Pounds) (h1 : 100000 ≤ y) (h2 : y + 1 ≤ 125140) :
    nsTax p2025 (£ (y + 1)) - nsTax p2025 (£ y) =
      if y.val % 2 = 0 then (40 : Pence).ticks else (80 : Pence).ticks := by
  have h := taper_parity_int y.val h1 h2
  by_cases hp : y.val % 2 = 0 <;> simp only [hp, ite_true, ite_false] at h ⊢ <;> exact Amount.ext h

/-- Below the taper (£50,270 to £100,000) each £1 costs 40p. -/
theorem below_taper_40 (y : Pounds) (h1 : 50270 ≤ y) (h2 : y + 1 ≤ 100000) :
    nsTax p2025 (£ (y + 1)) - nsTax p2025 (£ y) = (40 : Pence).ticks :=
  Amount.ext (UkTax.below_taper_40 y.val h1 h2)

/-- From £125,140 each £1 costs 45p. -/
theorem above_taper_45 (y : Pounds) (h1 : 125140 ≤ y) :
    nsTax p2025 (£ (y + 1)) - nsTax p2025 (£ y) = (45 : Pence).ticks :=
  Amount.ext (UkTax.above_taper_45 y.val h1)

/-- **The band is exactly £100,000 to £125,140.** -/
theorem taper_band_exact :
    nsTax p2025 (£ 100000) - nsTax p2025 (£ 99998) = (80 : Pence).ticks ∧
    nsTax p2025 (£ 125142) - nsTax p2025 (£ 125140) = (90 : Pence).ticks ∧
    personalAllowance p2025 (£ 100000) = 12570 ∧ personalAllowance p2025 (£ 125140) = 0 ∧
    personalAllowance p2025 (£ 125138) = 1 :=
  have h := UkTax.taper_band_exact
  ⟨Amount.ext h.1, Amount.ext h.2.1, Amount.ext h.2.2.1, Amount.ext h.2.2.2.1, Amount.ext h.2.2.2.2⟩

/-- **s. 10(5A) is drafted so the additional rate starts where the allowance ends.** -/
theorem hrl_is_taper_end (p : UkTax.Params) (h : p.hrlOverride = none) (hpa : 0 < p.pa) (hl : 0 ≤ p.paLimit) :
    personalAllowance p (£ p.hrl) = 0 ∧ personalAllowance p (£ p.hrl - 200) = 1 :=
  have h := UkTax.hrl_is_taper_end p h hpa hl
  ⟨Amount.ext h.1, Amount.ext h.2⟩

/-- **No notches for a wage earner**: each extra £1 adds between nothing and 80p of income tax. -/
theorem nsTax_step_le_80p (y : Pounds) (hy : 0 ≤ y) :
    0 ≤ nsTax p2025 (£ (y + 1)) - nsTax p2025 (£ y) ∧
    nsTax p2025 (£ (y + 1)) - nsTax p2025 (£ y) ≤ (80 : Pence).ticks :=
  UkTax.nsTax_step_le_80p y.val hy

/-- **Income tax never exceeds 45 % of income.** -/
theorem nsTax_le_45pct (N : Pence) (h : 0 ≤ N) : nsTax p2025 N ≤ (4500 : Bp) * N :=
  UkTax.nsTax_le_45pct N.val h

/-! ### 6. With National Insurance -/

/-- Above the upper earnings limit each £1 of wages bears 2p of Class 1. -/
theorem class1Of_step (y : Pounds) (h : 50270 ≤ y) : class1Of (y + 1) - class1Of y = (2 : Pence).ticks :=
  Amount.ext (UkTax.class1Of_step y.val h)

/-- **62 %**: in the taper band income tax and Class 1 together take £1.24 of every £2. -/
theorem taper_62_with_ni (y : Pounds) (h1 : 100000 ≤ y) (h2 : y + 2 ≤ 125140) :
    (nsTax p2025 (£ (y + 2)) + class1Of (y + 2)) - (nsTax p2025 (£ y) + class1Of y) = (124 : Pence).ticks :=
  Amount.ext (UkTax.taper_62_with_ni y.val h1 h2)

/-- Below the taper an employee above the upper earnings limit pays 42 %, above it 47 %. -/
theorem combined_42_47 (y : Pounds) :
    (50270 ≤ y → y + 1 ≤ 100000 →
      (nsTax p2025 (£ (y + 1)) + class1Of (y + 1)) - (nsTax p2025 (£ y) + class1Of y) = (42 : Pence).ticks) ∧
    (125140 ≤ y →
      (nsTax p2025 (£ (y + 1)) + class1Of (y + 1)) - (nsTax p2025 (£ y) + class1Of y) = (47 : Pence).ticks) :=
  have h := UkTax.combined_42_47 y.val
  ⟨fun h1 h2 => Amount.ext (h.1 h1 h2), fun h1 => Amount.ext (h.2 h1)⟩

/-! ### 7. The high income child benefit charge -/

/-- The charge never exceeds the benefit. -/
theorem hicbc_le_cb (a cb : Pence) (hcb : 0 ≤ cb) : hicbc p2025 a cb ≤ cb := by
  rw [le_def, hicbc_val]; exact UkTax.hicbc_le_cb a.val cb.val hcb

/-- The charge never falls as adjusted net income rises. -/
theorem hicbc_mono (a a' cb : Pence) (hcb : 0 ≤ cb) (h : a ≤ a') : hicbc p2025 a cb ≤ hicbc p2025 a' cb := by
  rw [le_def, hicbc_val, hicbc_val]; exact UkTax.hicbc_mono a.val a'.val cb.val hcb h

/-- Child benefit for 2025-26 by number of children. -/
theorem child_benefit_k :
    childBenefit p2025 [5] = 135460 ∧ childBenefit p2025 [5, 3] = 225160 ∧
    childBenefit p2025 [5, 3, 1] = 314860 ∧ childBenefit p2025 [5, 3, 1, 0] = 404560 :=
  have h := UkTax.child_benefit_k
  ⟨Amount.ext h.1, Amount.ext h.2.1, Amount.ext h.2.2.1, Amount.ext h.2.2.2⟩

/-- **Each £200 step of the charge** is ⌊C/100⌋ or one pound more, C the benefit in pounds. -/
theorem hicbc_steps :
    (∀ j : Fin 100, hicbcAt 135460 (j + 1) - hicbcAt 135460 j ∈ [13, 14]) ∧
    (∀ j : Fin 100, hicbcAt 225160 (j + 1) - hicbcAt 225160 j ∈ [22, 23]) ∧
    (∀ j : Fin 100, hicbcAt 314860 (j + 1) - hicbcAt 314860 j ∈ [31, 32]) ∧
    (∀ j : Fin 100, hicbcAt 404560 (j + 1) - hicbcAt 404560 j ∈ [40, 41]) ∧
    hicbcAt 135460 100 = 1354 ∧ hicbcAt 404560 100 = 4045 ∧ hicbcAt 404560 0 = 0 := by
  decide

/-- The largest step is reached. -/
theorem hicbc_max_steps :
    (∃ j : Fin 100, hicbcAt 135460 (j + 1) - hicbcAt 135460 j = 14) ∧
    (∃ j : Fin 100, hicbcAt 225160 (j + 1) - hicbcAt 225160 j = 23) ∧
    (∃ j : Fin 100, hicbcAt 314860 (j + 1) - hicbcAt 314860 j = 32) ∧
    (∃ j : Fin 100, hicbcAt 404560 (j + 1) - hicbcAt 404560 j = 41) := by
  decide

/-- Income tax and Class 1 over any £200 inside £60,000–£80,000: £84. -/
theorem it_ni_200_in_hicbc_band (y : Pounds) (h1 : 60000 ≤ y) (h2 : y + 200 ≤ 80000) :
    (nsTax p2025 (£ (y + 200)) + class1Of (y + 200)) - (nsTax p2025 (£ y) + class1Of y) = (£ 84).ticks :=
  Amount.ext (UkTax.it_ni_200_in_hicbc_band y.val h1 h2)

/-- **The highest marginal rate an employee family faces**: £124 per £200 in the taper band, and in the HICBC
band with four children a step of £84 + £41 = £125. -/
theorem highest_marginal_four_children (y : Pounds) (h1 : 100000 ≤ y) (h2 : y + 200 ≤ 125140) :
    (nsTax p2025 (£ (y + 200)) + class1Of (y + 200)) - (nsTax p2025 (£ y) + class1Of y) = (£ 124).ticks ∧
    ∃ j : Fin 100, 84 + (hicbcAt 404560 (j + 1) - hicbcAt 404560 j) = 125 :=
  have h := UkTax.highest_marginal_four_children y.val h1 h2
  ⟨Amount.ext h.1, h.2.imp fun _ hj => Amount.ext (by simp only [val_add, val_sub, hicbcAt_val, val_ofNat]; exact hj)⟩

/-- **The £1 notch of the charge.** -/
theorem hicbc_notches :
    hicbc p2025 (£ 60199) 135460 = 0 ∧ hicbc p2025 (£ 60200) 135460 = 1300 ∧
    hicbc p2025 (£ 79999) 404560 - hicbc p2025 (£ 79998) 404560 = 0 ∧
    hicbc p2025 (£ 80000) 404560 - hicbc p2025 (£ 79999) 404560 = 4100 := by
  obtain ⟨h1, h2, h3, h4⟩ := UkTax.hicbc_notches
  exact ⟨by transport h1, by transport h2, by transport h3, by transport h4⟩

/-! ### 8. Tax never exceeds income, and when it does -/

/-- **An employee's income tax, Class 1 and child benefit charge never exceed the wages**: the two taxes are
rounded to pence before they are added to the charge, which is in pence already. -/
theorem burden_le_wages (y : Pounds) (hy : 0 ≤ y) (cb : Pence) (hcb0 : 0 ≤ cb) (hcb : cb ≤ 2800000) :
    (nsTax p2025 (£ y)).pence + (class1Of y).pence + hicbc p2025 (£ y) cb ≤ £ y := by
  rw [le_def]; simp only [val_add, val_ticksPence, hicbc_val]
  exact UkTax.burden_le_wages y.val hy cb.val hcb0 hcb

theorem cb_30_children : childBenefit p2025 (List.replicate 30 3) = 2736760 := Amount.ext UkTax.cb_30_children

/-- **The Gift Aid charge can exceed income.** -/
theorem giftaid_charge_exceeds_income :
    totalIncome Reading.hmrc { giftAid := 800 } = 0 ∧
    (liability Reading.hmrc { giftAid := 800 }).pence = 20000 :=
  have h := UkTax.giftaid_charge_exceeds_income
  ⟨by transport h.1, by transport h.2⟩

/-! ### 9. Cliffs -/

/-- **The savings allowance cliff**: £1 more of wages costs £100.20. -/
theorem psa_cliff :
    (liability Reading.hmrc { employment := 49271, interest := 1000 }).pence
    - (liability Reading.hmrc { employment := 49270, interest := 1000 }).pence = 10020 :=
  by transport UkTax.psa_cliff

/-- The same at the additional rate: £200.45. -/
theorem psa_cliff_additional :
    (liability Reading.hmrc { employment := 124141, interest := 1000 }).pence
    - (liability Reading.hmrc { employment := 124140, interest := 1000 }).pence = 20045 :=
  by transport UkTax.psa_cliff_additional

/-- **The marriage allowance cliff**: the couple's income tax rises by £252.40 for £1. -/
theorem ma_cliff :
    householdIncomeTax Reading.hmrc { adults := [{ wages := 50271 }, { wages := 0 }], married := true }
    - householdIncomeTax Reading.hmrc { adults := [{ wages := 50270 }, { wages := 0 }], married := true } = 25240 :=
  by transport UkTax.ma_cliff

/-! ### 10. Findings -/

/-- **F1**: the savings allowance under HMRC's reading and under the words of s. 12B(8). -/
theorem f1_psa_literal :
    (liability Reading.hmrc { employment := 45000, interest := 10000 }).pence = 923200 ∧
    psa Reading.hmrc { employment := 45000, interest := 10000 } = 50000 ∧
    (liability { psaLiteral := true } { employment := 45000, interest := 10000 }).pence = 903200 ∧
    psa { psaLiteral := true } { employment := 45000, interest := 10000 } = 100000 :=
  have h := UkTax.f1_psa_literal
  ⟨by transport h.1, by transport h.2.1, by transport h.2.2.1, by transport h.2.2.2⟩

/-- **F2**: the band extension of FA 2004 s. 192(4) under HMRC's reading and under the words. -/
theorem f2_ras_literal :
    (liability Reading.hmrc { employment := 50000, dividends := 10000, rasGross := 10000 }).pence = 831725 ∧
    (liability { ras := .mainRatesOnly } { employment := 50000, dividends := 10000, rasGross := 10000 }).pence
      = 1065512 :=
  have h := UkTax.f2_ras_literal
  ⟨by transport h.1, by transport h.2⟩

/-- **Under the literal s. 192(4) income tax is not monotone.** -/
theorem f2_literal_not_monotone :
    (liability { ras := .mainRatesOnly } { employment := 50271, dividends := 10000, rasGross := 10000 }).pence
    < (liability { ras := .mainRatesOnly } { employment := 50270, dividends := 10000, rasGross := 10000 }).pence := by
  transport UkTax.f2_literal_not_monotone

/-- **F2b: the s. 192(4) condition is a cliff even on the generous reading**; not when the bands extend
unconditionally. -/
theorem f2b_condition_cliff :
    (liability Reading.hmrc { employment := 50271, gains := 30000, rasGross := 10000 }
      + cgt Reading.hmrc { employment := 50271, gains := 30000, rasGross := 10000 }).pence
    - (liability Reading.hmrc { employment := 50270, gains := 30000, rasGross := 10000 }
      + cgt Reading.hmrc { employment := 50270, gains := 30000, rasGross := 10000 }).pence = -59974 ∧
    (liability { ras := .unconditional } { employment := 50271, gains := 30000, rasGross := 10000 }
      + cgt { ras := .unconditional } { employment := 50271, gains := 30000, rasGross := 10000 }).pence
    - (liability { ras := .unconditional } { employment := 50270, gains := 30000, rasGross := 10000 }
      + cgt { ras := .unconditional } { employment := 50270, gains := 30000, rasGross := 10000 }).pence = 26 := by
  obtain ⟨h1, h2⟩ := UkTax.f2b_condition_cliff
  exact ⟨by transport h1, by transport h2⟩

/-- **s. 25(2) matters**: the allowance against the dividends saves £437.50 over the usual order. -/
theorem s25_allowance_against_dividends :
    (liability Reading.hmrc { interest := 5000, dividends := 20000 }).pence = 60637 ∧
    (⟨(charged p2025 Reading.hmrc { brl := 3770000, hrl := 12514000 } 0 0 1243000).tax p2025⟩ : Ticks).pence
      = 104387 :=
  have h := UkTax.s25_allowance_against_dividends
  ⟨by transport h.1, by transport h.2⟩

/-- **F3**: the marriage allowance transferred in full saves the couple £141.75. -/
theorem f3_ma_full_transfer :
    householdIncomeTax Reading.hmrc
        { adults := [{ wages := 1603 }, { wages := 6155 }], married := true, dividends := 24437 } = 38806 ∧
    householdIncomeTax { peMaUnused := true }
        { adults := [{ wages := 1603 }, { wages := 6155 }], married := true, dividends := 24437 } = 52981 :=
  have h := UkTax.f3_ma_full_transfer
  ⟨by transport h.1, by transport h.2⟩

/-- **F6**: the pound from £125,140 to £125,141 is charged at the additional rate. -/
theorem f6_pound_125141 : bandTax 12514100 - bandTax 12514000 = (45 : Pence).ticks :=
  Amount.ext UkTax.f6_pound_125141

/-- **Class 4 annual maximum**: £1,127 of Class 4, and £3 more of wages adds 8p of contributions in all. -/
theorem reg100_cap :
    (class4 Reading.hmrc { employment := 30000, trading := 40000 }).pence = 112700 ∧
    (class1 Reading.hmrc { employment := 30003, trading := 40000 }
      + class4 Reading.hmrc { employment := 30003, trading := 40000 }).pence
    - (class1 Reading.hmrc { employment := 30000, trading := 40000 }
      + class4 Reading.hmrc { employment := 30000, trading := 40000 }).pence = 8 :=
  have h := UkTax.reg100_cap
  ⟨by transport h.1, by transport h.2⟩

/-- **Gains and income interact**: £1 more of wages costs 26p of income tax and CGT together. -/
theorem cgt_income_26 :
    (liability Reading.hmrc { employment := 30001, gains := 33000 }
      + cgt Reading.hmrc { employment := 30001, gains := 33000 }).pence
    - (liability Reading.hmrc { employment := 30000, gains := 33000 }
      + cgt Reading.hmrc { employment := 30000, gains := 33000 }).pence = 26 := by
  transport UkTax.cgt_income_26

/-! ### 11. Scottish taxpayers -/

/-- **A Scottish taxpayer earning £50,000 pays £9,013.80.** -/
theorem scot_50000 : (liability Reading.hmrc { employment := 50000, scottish := true }).pence = 901380 :=
  by transport UkTax.scot_50000

/-- **Marginal rates of income tax + Class 1, pence per £1 (per £2 in the taper)**, Scotland and the rest of
the UK. -/
theorem scot_vs_ruk_marginal :
    [burden true 20000 - burden true 19999, burden true 40001 - burden true 40000,
     burden true 45001 - burden true 45000, burden true 60001 - burden true 60000,
     burden true 80001 - burden true 80000, burden true 110002 - burden true 110000,
     burden true 130001 - burden true 130000] = ([28, 29, 50, 44, 47, 139, 50] : List Pence) ∧
    [burden false 20000 - burden false 19999, burden false 40001 - burden false 40000,
     burden false 45001 - burden false 45000, burden false 60001 - burden false 60000,
     burden false 80001 - burden false 80000, burden false 110002 - burden false 110000,
     burden false 130001 - burden false 130000] = ([28, 28, 28, 42, 42, 124, 47] : List Pence) :=
  have h := UkTax.scot_vs_ruk_marginal
  ⟨congrArg (List.map Amount.mk) h.1, congrArg (List.map Amount.mk) h.2⟩

/-! ## What does not typecheck

The layer's point is what it refuses. Each of the following is a unit error the untyped model would accept
as a well-typed `Int`; here each fails to elaborate, as the comments say. They are kept as comments because
a file cannot contain a term that does not typecheck.

```
example (y : Pounds) : Ticks := nsTax p2025 y            -- pounds given where pence are expected
example (t : Ticks) (a : Pence) : Ticks := t + a        -- ticks plus pence
example (y : Pounds) : Pence := class1Of y               -- Class 1 is in ticks, not pence
example (a : Pence) : Pounds := hicbc p2025 a 135460     -- the charge is in pence
example (t : Pence) : Ticks := (4000 : Bp) * (4500 : Bp) -- a rate times a rate
```
-/

end UkTax.Typed
