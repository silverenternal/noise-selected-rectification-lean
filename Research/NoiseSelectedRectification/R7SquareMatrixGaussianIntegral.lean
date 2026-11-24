import Research.NoiseSelectedRectification.P2LinearNormalGaussianMass
import Research.NoiseSelectedRectification.R7MatrixGaussianKernelReduction

/-!
# Exact square-matrix Gaussian normalization for R7

This module works on Mathlib's Euclidean coordinate space, whose inner
product and volume are explicit.  It connects an arbitrary finite square real
matrix to the R7 Gram energy and applies the existing verified linear
change-of-variables Gaussian theorem.
-/

namespace VPSP.R7SquareMatrixGaussianIntegral

open Matrix MeasureTheory
open VPSP.P1RectangularNormalGram
open VPSP.P2LinearNormalGaussianMass
open VPSP.R7MatrixGaussianKernelReduction

noncomputable section

/-- The continuous Euclidean linear map represented by a finite square real
matrix. -/
def euclideanMatrixMap {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) :
    EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
  A.toEuclideanLin.toContinuousLinearMap

/-- A nonzero square matrix determinant makes the represented Euclidean map
injective. -/
theorem euclideanMatrixMap_injective {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ}
    (hdet : A.det ≠ 0) : Function.Injective (euclideanMatrixMap A) := by
  have hunit : IsUnit A.det := (isUnit_iff_ne_zero).mpr hdet
  change Function.Injective (Matrix.toEuclideanLin A)
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact (Matrix.toLinearEquiv (EuclideanSpace.basisFun (Fin q) ℝ).toBasis A hunit).injective

/-- The Euclidean matrix-map norm square is the R7 coordinate Gram energy. -/
theorem norm_sq_euclideanMatrixMap_eq_gramEnergy {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℝ) (x : EuclideanSpace ℝ (Fin q)) :
    ‖euclideanMatrixMap A x‖ ^ 2 = gramEnergy A (WithLp.ofLp x) := by
  change ‖Matrix.toEuclideanLin A x‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2]
  rw [Matrix.ofLp_toEuclideanLin_apply]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [← pushedNormalEnergy_eq_gramEnergy]
  unfold pushedNormalEnergy normalEnergy dotProduct
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The normal Gram factor of the Euclidean map is the absolute determinant
of the literal square matrix. -/
theorem normalGramFactor_euclideanMatrixMap {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℝ) :
    normalGramFactor (euclideanMatrixMap A) = |A.det| := by
  rw [normalGramFactor_eq_abs_det_square]
  change |(Matrix.toEuclideanLin A).toContinuousLinearMap.det| = |A.det|
  rw [LinearMap.det_toContinuousLinearMap, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.det_toLin]

/-- Exact Gaussian mass for every finite square real R7 matrix with nonzero
determinant, stated on the actual Euclidean coordinate space.  It has no
claim about a transport to a differently normed function-space integral. -/
theorem integral_exp_neg_half_gramEnergy_euclidean {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℝ) (hdet : A.det ≠ 0) :
    (∫ x : EuclideanSpace ℝ (Fin q),
      Real.exp (-(gramEnergy A (WithLp.ofLp x)) / 2)) =
      (2 * Real.pi) ^ ((q : ℝ) / 2) / |A.det| := by
  have h := integral_gaussian_square (euclideanMatrixMap A)
    (euclideanMatrixMap_injective hdet)
  rw [normalGramFactor_euclideanMatrixMap] at h
  rw [finrank_euclideanSpace_fin] at h
  convert h using 1
  congr 1
  ext x
  rw [norm_sq_euclideanMatrixMap_eq_gramEnergy]

end

end VPSP.R7SquareMatrixGaussianIntegral

#print axioms VPSP.R7SquareMatrixGaussianIntegral.euclideanMatrixMap_injective
#print axioms VPSP.R7SquareMatrixGaussianIntegral.norm_sq_euclideanMatrixMap_eq_gramEnergy
#print axioms VPSP.R7SquareMatrixGaussianIntegral.normalGramFactor_euclideanMatrixMap
#print axioms VPSP.R7SquareMatrixGaussianIntegral.integral_exp_neg_half_gramEnergy_euclidean
