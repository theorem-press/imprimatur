module

public import Main

/-! # The five theorems

The five theorems that the Lean archive released by Levent Alpöge on
2026-11-20 (https://alpo.ge/remark.pdf) proves, stated with Mathlib's
definitions only. Each is proved in one line from the theorem of the same
name in https://github.com/leanprover-community/riemann-hypothesis, the Lean
community's version of the proof, whose statements are named propositions:
written out here, they are checked by Lean to be the same. -/

@[expose] public section

namespace Riemann

/-- The Riemann Hypothesis, as Mathlib states it: every zero of `riemannZeta`
other than the trivial zeros at the negative even integers, and other than
the point `1` where Mathlib's `riemannZeta` takes a junk value, has real part
one half. -/
theorem riemannHypothesis : RiemannHypothesis := _root_.riemannHypothesis

/-- The Riemann Hypothesis, with the hypotheses written as implications. -/
theorem riemannZeta_eq_zero_re (s : ℂ) (h : riemannZeta s = 0)
    (htriv : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) (hone : s ≠ 1) : s.re = 1 / 2 :=
  _root_.riemannZeta_eq_zero_re s h htriv hone

/-- A Dirichlet L-function has no zero to the right of the critical line,
except that the trivial character's L-function is the zeta function, which
has its pole at `1`. -/
theorem LFunction_ne_zero_of_half_lt_re (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    (s : ℂ) (hs : 1 / 2 < s.re) (h : χ ≠ 1 ∨ s ≠ 1) :
    DirichletCharacter.LFunction χ s ≠ 0 :=
  _root_.LFunction_ne_zero_of_half_lt_re N χ s hs h

/-- The Generalized Riemann Hypothesis: every zero of a Dirichlet L-function
in the critical strip lies on the critical line. -/
theorem LFunction_eq_zero_re (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ)
    (h₀ : 0 < s.re) (h₁ : s.re < 1) (h : DirichletCharacter.LFunction χ s = 0) :
    s.re = 1 / 2 :=
  _root_.LFunction_eq_zero_re N χ s h₀ h₁ h

/-- The Generalized Riemann Hypothesis for primitive characters. -/
theorem LFunction_eq_zero_re_of_isPrimitive (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ.IsPrimitive) (s : ℂ) (h₀ : 0 < s.re) (h₁ : s.re < 1)
    (h : DirichletCharacter.LFunction χ s = 0) : s.re = 1 / 2 :=
  _root_.LFunction_eq_zero_re_of_isPrimitive N χ hχ s h₀ h₁ h

end Riemann
