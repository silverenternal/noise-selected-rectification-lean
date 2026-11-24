import Mathlib

/-!
# Algebraic atoms for the beta log-tail phase calculation

This module checks only exact scalar algebra used by the analysis note
`R2_BETA_LOG_TAIL_CRITICAL_PHASE_20260914.md`.  It contains no integral
estimate, cutoff existence theorem, asymptotic statement, or probability-law
claim.
-/

namespace VPSP.R2BetaLogTailLeanAtoms

open Real

noncomputable section

/-- The regular-variation exponent in the nonintegrable log-tail regime. -/
def kappa (alpha : Real) : Real := 1 / 2 - alpha

/-- The scalar expression whose positive root is used as the analytic cutoff. -/
def cutoffEquation (alpha L T : Real) : Real :=
  T - 2 * alpha * log (1 + T) - 2 * L

theorem integrable_iff_kappa_negative {alpha : Real} :
    1 / 2 < alpha ↔ kappa alpha < 0 := by
  unfold kappa
  constructor <;> intro h <;> linarith

theorem critical_iff_kappa_zero {alpha : Real} :
    alpha = 1 / 2 ↔ kappa alpha = 0 := by
  unfold kappa
  constructor <;> intro h <;> linarith

theorem nonintegrable_iff_kappa_positive {alpha : Real} :
    alpha < 1 / 2 ↔ 0 < kappa alpha := by
  unfold kappa
  constructor <;> intro h <;> linarith

theorem kappa_add_alpha {alpha : Real} : kappa alpha + alpha = 1 / 2 := by
  unfold kappa
  ring

theorem twice_kappa {alpha : Real} : 2 * kappa alpha = 1 - 2 * alpha := by
  unfold kappa
  ring

theorem alpha_zero_kappa : kappa 0 = 1 / 2 := by
  norm_num [kappa]

theorem alpha_zero_cutoffEquation {L T : Real} :
    cutoffEquation 0 L T = T - 2 * L := by
  simp [cutoffEquation]

theorem alpha_zero_cutoff_iff {L T : Real} :
    cutoffEquation 0 L T = 0 ↔ T = 2 * L := by
  rw [alpha_zero_cutoffEquation]
  constructor <;> intro h <;> linarith

/-- At `alpha = 0`, the general cutoff scale is literally `T = 2L`. -/
theorem alpha_zero_cutoff_value {L : Real} :
    cutoffEquation 0 L (2 * L) = 0 := by
  exact alpha_zero_cutoff_iff.mpr rfl

theorem critical_cutoffEquation {L T : Real} :
    cutoffEquation (1 / 2) L T = T - log (1 + T) - 2 * L := by
  norm_num [cutoffEquation]

/-- The elementary constant conversion behind the `alpha = 0` evidence
coefficient: `sqrt 2 / ((1/2) * sqrt (2*pi)) = 2 / sqrt pi`. -/
theorem alpha_zero_evidence_constant :
    Real.sqrt 2 / ((1 / 2 : Real) * Real.sqrt (2 * Real.pi)) =
      2 / Real.sqrt Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt_two : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 hpi
  rw [Real.sqrt_mul (by positivity : 0 ≤ (2 : Real))]
  field_simp [hsqrt_two.ne', hsqrt_pi.ne']

/-- The exponent in the rescaled `X/sqrt(T)` density is exactly the beta
parameter exponent after changing from `t=X^2` to `X`. -/
theorem density_exponent_from_kappa {alpha : Real} :
    2 * kappa alpha - 1 = -2 * alpha := by
  unfold kappa
  ring

end

end VPSP.R2BetaLogTailLeanAtoms

#print axioms VPSP.R2BetaLogTailLeanAtoms.nonintegrable_iff_kappa_positive
#print axioms VPSP.R2BetaLogTailLeanAtoms.alpha_zero_cutoff_iff
#print axioms VPSP.R2BetaLogTailLeanAtoms.alpha_zero_evidence_constant
