import Mathlib

/-!
# Fixed-codimension polynomial-phase algebra

This module checks the finite-dimensional scalar algebra in
`todo/R7_FIXED_CODIMENSION_POLYNOMIAL_PHASE_BLUEPRINT_20260915.md`.
It does not assert a Gaussian integration formula, root asymptotics,
integrability, total-variation convergence, or a priority claim.
-/

namespace VPSP.R7FixedCodimensionPolynomialPhaseLeanAtoms

noncomputable section

/-- The polynomial-tail exponent after integrating a fixed `d`-dimensional
normal Gaussian coordinate. -/
def phaseExponent (d : ℕ) (beta : ℝ) : ℝ := d * beta

/-- The regular-variation exponent in the nonintegrable branch. -/
def kappa (d : ℕ) (beta : ℝ) : ℝ := 1 / 2 - phaseExponent d beta

theorem twice_kappa (d : ℕ) (beta : ℝ) :
    2 * kappa d beta = 1 - 2 * phaseExponent d beta := by
  unfold kappa
  ring

theorem density_exponent_from_kappa (d : ℕ) (beta : ℝ) :
    2 * kappa d beta - 1 = -2 * phaseExponent d beta := by
  unfold kappa
  ring

theorem phaseExponent_lt_half_iff (d : ℕ) (beta : ℝ) (hd : 0 < d) :
    phaseExponent d beta < 1 / 2 ↔ beta < 1 / (2 * (d : ℝ)) := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have htwo : 0 < 2 * (d : ℝ) := by positivity
  unfold phaseExponent
  constructor
  · intro h
    apply (lt_div_iff₀ htwo).2
    nlinarith
  · intro h
    have h' := (lt_div_iff₀ htwo).1 h
    nlinarith

theorem phaseExponent_eq_half_iff (d : ℕ) (beta : ℝ) (hd : 0 < d) :
    phaseExponent d beta = 1 / 2 ↔ beta = 1 / (2 * (d : ℝ)) := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have htwo : 0 < 2 * (d : ℝ) := by positivity
  unfold phaseExponent
  constructor
  · intro h
    apply (eq_div_iff htwo.ne').2
    nlinarith
  · intro h
    have h' := (eq_div_iff htwo.ne').1 h
    nlinarith

theorem half_lt_phaseExponent_iff (d : ℕ) (beta : ℝ) (hd : 0 < d) :
    1 / 2 < phaseExponent d beta ↔ 1 / (2 * (d : ℝ)) < beta := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have htwo : 0 < 2 * (d : ℝ) := by positivity
  unfold phaseExponent
  constructor
  · intro h
    apply (div_lt_iff₀ htwo).2
    nlinarith
  · intro h
    have h' := (div_lt_iff₀ htwo).1 h
    nlinarith

theorem phaseExponent_one (beta : ℝ) : phaseExponent 1 beta = beta := by
  norm_num [phaseExponent]

theorem kappa_one (beta : ℝ) : kappa 1 beta = 1 / 2 - beta := by
  simp [kappa, phaseExponent_one]

theorem phaseExponent_zero (d : ℕ) : phaseExponent d 0 = 0 := by
  simp [phaseExponent]

theorem kappa_zero (d : ℕ) : kappa d 0 = 1 / 2 := by
  simp [kappa, phaseExponent_zero]

end

end VPSP.R7FixedCodimensionPolynomialPhaseLeanAtoms

#print axioms VPSP.R7FixedCodimensionPolynomialPhaseLeanAtoms.twice_kappa
#print axioms VPSP.R7FixedCodimensionPolynomialPhaseLeanAtoms.phaseExponent_lt_half_iff
#print axioms VPSP.R7FixedCodimensionPolynomialPhaseLeanAtoms.phaseExponent_eq_half_iff
#print axioms VPSP.R7FixedCodimensionPolynomialPhaseLeanAtoms.half_lt_phaseExponent_iff
#print axioms VPSP.R7FixedCodimensionPolynomialPhaseLeanAtoms.phaseExponent_one
#print axioms VPSP.R7FixedCodimensionPolynomialPhaseLeanAtoms.kappa_zero
