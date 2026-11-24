import Research.NoiseSelectedRectification.R7DiagonalGaussianIntegral

/-!
# Scalar Gaussian-prior fibre normalizer for the active R7 log-tail model

For the literal scalar fixed-codimension member of the active manuscript
family, this module integrates the product of the standard Gaussian prior and
the Gaussian likelihood.  It is the one-dimensional `A = 1` calculation
behind the determinant expression in equation (49) of
`log_tail_fixed_matrix_polynomial_phase_extension.tex`.
-/

namespace VPSP.R7LogTailScalarGaussianNormalizer

open MeasureTheory
open VPSP.R7DiagonalGaussianIntegral

noncomputable section

/-- The scalar standard-Gaussian prior density, written against Lebesgue
volume. -/
def scalarStandardGaussianDensity (y : ℝ) : ℝ :=
  Real.exp (-y ^ 2 / 2) / Real.sqrt (2 * Real.pi)

/-- At a fixed tangential point, the scalar member `F(x,y)=a*y` of the
active fixed-matrix phase family contributes this likelihood. -/
def scalarLogTailFibreLikelihood (a ε y : ℝ) : ℝ :=
  Real.exp (-((a / ε) ^ 2 * y ^ 2) / 2)

/-- Exact integration of the scalar Gaussian prior times the scalar fibre
likelihood.  The formula is the literal `d=1, A=1` special case of the
manuscript's Gaussian normal-coordinate integration, before its remaining
`t=x^2` tail integral is considered. -/
theorem integral_scalarStandardGaussian_mul_scalarLogTailFibreLikelihood
    (a ε : ℝ) :
    (∫ y : ℝ,
      scalarStandardGaussianDensity y * scalarLogTailFibreLikelihood a ε y) =
      (1 + (a / ε) ^ 2) ^ (-((1 : ℝ) / 2)) := by
  let b : ℝ := Real.sqrt (1 + (a / ε) ^ 2)
  have hb_sq : b ^ 2 = 1 + (a / ε) ^ 2 := by
    dsimp [b]
    rw [Real.sq_sqrt]
    positivity
  have hb_pos : 0 < b := by
    dsimp [b]
    positivity
  have hkernel : ∀ y : ℝ,
      scalarStandardGaussianDensity y * scalarLogTailFibreLikelihood a ε y =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(b ^ 2 * y ^ 2) / 2) := by
    intro y
    unfold scalarStandardGaussianDensity scalarLogTailFibreLikelihood
    rw [hb_sq]
    calc
      Real.exp (-y ^ 2 / 2) / Real.sqrt (2 * Real.pi) *
          Real.exp (-((a / ε) ^ 2 * y ^ 2) / 2) =
          (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp (-y ^ 2 / 2) * Real.exp (-((a / ε) ^ 2 * y ^ 2) / 2)) := by
              ring
      _ = _ := by
        rw [← Real.exp_add]
        congr 1
        ring
  rw [show (∫ y : ℝ,
      scalarStandardGaussianDensity y * scalarLogTailFibreLikelihood a ε y) =
        ∫ y : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-(b ^ 2 * y ^ 2) / 2) by
      apply integral_congr_ae
      filter_upwards [] with y
      exact hkernel y,
    integral_const_mul,
    integral_scalarDiagonalGaussian (ne_of_gt hb_pos)]
  rw [abs_of_pos hb_pos]
  have htwopi : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hsqrt_twopi : Real.sqrt (2 * Real.pi) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 htwopi)
  have hleft :
      (Real.sqrt (2 * Real.pi))⁻¹ * ((2 * Real.pi) ^ ((1 : ℝ) / 2) / b) = b⁻¹ := by
    rw [← Real.sqrt_eq_rpow]
    field_simp
  rw [hleft]
  have hbase : 0 ≤ 1 + (a / ε) ^ 2 := by positivity
  have hb_rpow : b = (1 + (a / ε) ^ 2) ^ ((1 : ℝ) / 2) := by
    dsimp [b]
    rw [Real.sqrt_eq_rpow]
  rw [hb_rpow, ← Real.rpow_neg hbase]


end

end VPSP.R7LogTailScalarGaussianNormalizer

#print axioms VPSP.R7LogTailScalarGaussianNormalizer.integral_scalarStandardGaussian_mul_scalarLogTailFibreLikelihood
