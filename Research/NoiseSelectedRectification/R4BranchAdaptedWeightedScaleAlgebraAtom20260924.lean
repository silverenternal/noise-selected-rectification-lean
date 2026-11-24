import Mathlib
import Research.NoiseSelectedRectification.R4BranchAdaptedRightHalflineIntegralAtom20260924

/-!
# Weighted scale algebra for the R4 branch coordinates

The dilation Jacobian and a power weight have one common explicit scale
factor.  This atom records that factor for the two R4 contact-order scales.
It contains no integral, normalized ratio, or display-(13) assembly.
-/

namespace VPSP.R4BranchAdaptedWeightedScaleAlgebraAtom20260924

noncomputable section

open VPSP.R4BranchAdaptedLeftHalflineTransportAtom20260924
open VPSP.R4BranchAdaptedRightHalflineIntegralAtom20260924

/-- A positive real power scale combines its inverse Jacobian and an
`α`-weight into one base-`L` power. -/
theorem inv_mul_inv_rpow_eq_rpow_neg_one_add_mul {L q α : ℝ} (hL : 0 < L) :
    (L ^ q)⁻¹ * ((L ^ q)⁻¹) ^ α = L ^ (-(1 + α) * q) := by
  rw [← Real.rpow_neg hL.le q]
  rw [← Real.rpow_mul hL.le]
  rw [← Real.rpow_add hL]
  congr 1
  ring

/-- On the left branch, `s = L^(n/m)` contributes the explicit weighted
Jacobian power `L^(-(1+α)n/m)`. -/
theorem leftPowerScale_inv_mul_inv_rpow {L α : ℝ} {m n : ℕ}
    (hL : 0 < L) :
    (leftPowerScale L m n)⁻¹ * ((leftPowerScale L m n)⁻¹) ^ α =
      L ^ (-(1 + α) * ((n : ℝ) / (m : ℝ))) := by
  unfold leftPowerScale
  exact inv_mul_inv_rpow_eq_rpow_neg_one_add_mul hL

/-- On the right branch, `t = L^(m/n)` contributes the explicit weighted
Jacobian power `L^(-(1+α)m/n)`. -/
theorem rightPowerScale_inv_mul_inv_rpow {L α : ℝ} {m n : ℕ}
    (hL : 0 < L) :
    (rightPowerScale L m n)⁻¹ * ((rightPowerScale L m n)⁻¹) ^ α =
      L ^ (-(1 + α) * ((m : ℝ) / (n : ℝ))) := by
  unfold rightPowerScale leftPowerScale
  exact inv_mul_inv_rpow_eq_rpow_neg_one_add_mul hL

#print axioms inv_mul_inv_rpow_eq_rpow_neg_one_add_mul
#print axioms leftPowerScale_inv_mul_inv_rpow
#print axioms rightPowerScale_inv_mul_inv_rpow

end

end VPSP.R4BranchAdaptedWeightedScaleAlgebraAtom20260924
