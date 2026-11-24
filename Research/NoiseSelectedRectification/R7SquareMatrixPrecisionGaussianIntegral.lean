import Research.NoiseSelectedRectification.R7SquareMatrixGaussianIntegral

/-!
# Positive-precision square-matrix Gaussian normalization for R7

This is the positive scalar-precision extension of the exact Euclidean R7
square-matrix Gaussian integral.  The precision is represented by scaling the
Euclidean matrix map by `sqrt s`.
-/

namespace VPSP.R7SquareMatrixPrecisionGaussianIntegral

open Matrix MeasureTheory
open VPSP.P1RectangularNormalGram
open VPSP.P2LinearNormalGaussianMass
open VPSP.R7MatrixGaussianKernelReduction
open VPSP.R7SquareMatrixGaussianIntegral

noncomputable section

/-- The square-root precision scaling changes the norm square by exactly the
positive scalar precision. -/
theorem norm_sq_sqrt_smul_euclideanMatrixMap_eq_precision_gramEnergy
    {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) {s : ℝ} (hs : 0 < s)
    (x : EuclideanSpace ℝ (Fin q)) :
    ‖(Real.sqrt s • euclideanMatrixMap A) x‖ ^ 2 =
      s * gramEnergy A (WithLp.ofLp x) := by
  rw [ContinuousLinearMap.smul_apply, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    (Real.sqrt s * ‖euclideanMatrixMap A x‖) ^ 2 =
        (Real.sqrt s) ^ 2 * ‖euclideanMatrixMap A x‖ ^ 2 := by ring
    _ = s * gramEnergy A (WithLp.ofLp x) := by
      rw [Real.sq_sqrt hs.le, norm_sq_euclideanMatrixMap_eq_gramEnergy]

/-- Positive precision preserves injectivity of a nondegenerate square
matrix map. -/
theorem sqrt_smul_euclideanMatrixMap_injective {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℝ} {s : ℝ} (hs : 0 < s) (hdet : A.det ≠ 0) :
    Function.Injective (Real.sqrt s • euclideanMatrixMap A) := by
  intro x y hxy
  apply euclideanMatrixMap_injective hdet
  have hsqrt : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hs)
  have hscaled := congrArg (fun z : EuclideanSpace ℝ (Fin q) => (Real.sqrt s)⁻¹ • z) hxy
  simpa only [ContinuousLinearMap.smul_apply, smul_smul, inv_mul_cancel₀ hsqrt, one_smul]
    using hscaled

/-- The scaled normal Gram factor is the original absolute determinant times
the literal finite product of the positive square-root precision. -/
theorem normalGramFactor_sqrt_smul_euclideanMatrixMap {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℝ) {s : ℝ} (hs : 0 < s) :
    normalGramFactor (Real.sqrt s • euclideanMatrixMap A) =
      (Real.sqrt s) ^ q * |A.det| := by
  unfold normalGramFactor
  rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.normDet_smul,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    ← normalGramFactor_euclideanMatrixMap]
  rw [finrank_euclideanSpace_fin]
  rfl

/-- Exact positive-precision Gaussian mass for a finite nondegenerate real
square R7 matrix, on Euclidean coordinate volume. -/
theorem integral_exp_neg_precision_half_gramEnergy_euclidean {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℝ) {s : ℝ} (hs : 0 < s) (hdet : A.det ≠ 0) :
    (∫ x : EuclideanSpace ℝ (Fin q),
      Real.exp (-(s * gramEnergy A (WithLp.ofLp x)) / 2)) =
      (2 * Real.pi) ^ ((q : ℝ) / 2) / ((Real.sqrt s) ^ q * |A.det|) := by
  have h := integral_gaussian_square (Real.sqrt s • euclideanMatrixMap A)
    (sqrt_smul_euclideanMatrixMap_injective hs hdet)
  rw [normalGramFactor_sqrt_smul_euclideanMatrixMap A hs,
    finrank_euclideanSpace_fin] at h
  convert h using 1
  congr 1
  ext x
  rw [norm_sq_sqrt_smul_euclideanMatrixMap_eq_precision_gramEnergy A hs]

end

end VPSP.R7SquareMatrixPrecisionGaussianIntegral

#print axioms VPSP.R7SquareMatrixPrecisionGaussianIntegral.norm_sq_sqrt_smul_euclideanMatrixMap_eq_precision_gramEnergy
#print axioms VPSP.R7SquareMatrixPrecisionGaussianIntegral.sqrt_smul_euclideanMatrixMap_injective
#print axioms VPSP.R7SquareMatrixPrecisionGaussianIntegral.normalGramFactor_sqrt_smul_euclideanMatrixMap
#print axioms VPSP.R7SquareMatrixPrecisionGaussianIntegral.integral_exp_neg_precision_half_gramEnergy_euclidean
