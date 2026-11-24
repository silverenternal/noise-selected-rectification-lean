import Research.NoiseSelectedRectification.P2LinearNormalGaussianMass
import Research.NoiseSelectedRectification.R7MatrixGaussianKernelReduction

/-!
# One-dimensional diagonal Gaussian mass for R7

This is the smallest nontrivial integral instance of the explicit diagonal
family.  It specializes the proved finite-dimensional Gaussian change of
variables theorem to scalar multiplication, and separately records the
coordinate exponent used by the R7 diagonal Gram reduction.
-/

namespace VPSP.R7DiagonalGaussianIntegral

open MeasureTheory
open VPSP.P1RectangularNormalGram
open VPSP.P2LinearNormalGaussianMass

noncomputable section

/-- The one-coordinate member of the explicit diagonal family. -/
def scalarDiagonalMap (b : ℝ) : ℝ →L[ℝ] ℝ :=
  b • ContinuousLinearMap.id ℝ ℝ

@[simp] theorem scalarDiagonalMap_apply (b x : ℝ) :
    scalarDiagonalMap b x = b * x := by
  simp [scalarDiagonalMap, smul_eq_mul]

/-- Its normal Gram factor is the absolute value of its diagonal channel. -/
theorem normalGramFactor_scalarDiagonalMap (b : ℝ) :
    normalGramFactor (scalarDiagonalMap b) = |b| := by
  unfold normalGramFactor scalarDiagonalMap
  change (b • (ContinuousLinearMap.id ℝ ℝ).toLinearMap).normDet = |b|
  rw [LinearMap.normDet_smul]
  simp [Real.norm_eq_abs]

/-- The scalar diagonal map is injective exactly when its channel is nonzero. -/
theorem scalarDiagonalMap_injective {b : ℝ} (hb : b ≠ 0) :
    Function.Injective (scalarDiagonalMap b) := by
  intro x y hxy
  apply (mul_left_cancel₀ hb)
  simpa using hxy

/-- The one-coordinate R7 exponent is the square-weighted coordinate
exponent, written with the scalar diagonal map. -/
theorem scalarDiagonalMap_gaussianExponent (b x : ℝ) :
    Real.exp (-‖scalarDiagonalMap b x‖ ^ 2 / 2) =
      Real.exp (-(b ^ 2 * x ^ 2) / 2) := by
  congr 1
  rw [scalarDiagonalMap_apply, Real.norm_eq_abs, sq_abs]
  ring

/-- Exact whole-line mass of the one-coordinate explicit diagonal Gaussian.
The real-power normalization is inherited from Mathlib's proved finite-
dimensional Gaussian integral theorem. -/
theorem integral_scalarDiagonalGaussian {b : ℝ} (hb : b ≠ 0) :
    (∫ x : ℝ, Real.exp (-(b ^ 2 * x ^ 2) / 2)) =
      (2 * Real.pi) ^ ((1 : ℝ) / 2) / |b| := by
  have h := integral_gaussian_square (scalarDiagonalMap b)
    (scalarDiagonalMap_injective hb)
  rw [normalGramFactor_scalarDiagonalMap] at h
  simpa only [Module.finrank_self, Nat.cast_one,
    scalarDiagonalMap_gaussianExponent] using h

end

end VPSP.R7DiagonalGaussianIntegral

#print axioms VPSP.R7DiagonalGaussianIntegral.normalGramFactor_scalarDiagonalMap
#print axioms VPSP.R7DiagonalGaussianIntegral.scalarDiagonalMap_gaussianExponent
#print axioms VPSP.R7DiagonalGaussianIntegral.integral_scalarDiagonalGaussian
