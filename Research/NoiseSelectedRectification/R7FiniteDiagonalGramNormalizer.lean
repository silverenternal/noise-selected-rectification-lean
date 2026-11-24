import Research.NoiseSelectedRectification.R7FiniteDiagonalGaussianProduct
import Research.NoiseSelectedRectification.R7MatrixGaussianKernelReduction

/-!
# Finite diagonal Gaussian normalizer in R7 Gram notation

The finite literal-coordinate integral is connected here to the actual
matrix diagonal Gram energy and to its literal matrix determinant.  This file
does not provide a diagonalization procedure for arbitrary matrices.
-/

namespace VPSP.R7FiniteDiagonalGramNormalizer

open Matrix MeasureTheory
open scoped BigOperators
open VPSP.R7FiniteDiagonalGaussianProduct
open VPSP.R7MatrixGaussianKernelReduction

noncomputable section

/-- The literal determinant of a finite diagonal R7 matrix is the product of
its channels, including the exact absolute-value normalizer used below. -/
theorem abs_det_diagonal_eq_prod_abs {q : ℕ} (b : Fin q -> ℝ) :
    |(Matrix.diagonal b).det| = ∏ i, |b i| := by
  rw [Matrix.det_diagonal, Finset.abs_prod]

/-- The R7 matrix Gram Gaussian for a literal diagonal matrix has its exact
finite-coordinate normalizer, expressed by the actual diagonal matrix
determinant.  The nonzero-channel hypothesis keeps this reciprocal
normalizer finite. -/
theorem integral_exp_neg_half_gramEnergy_diagonal {q : ℕ} (b : Fin q -> ℝ)
    (hb : ∀ i, b i ≠ 0) :
    (∫ z : Fin q -> ℝ,
      Real.exp (-(gramEnergy (Matrix.diagonal b) z) / 2)) =
      (∏ _i : Fin q, (2 * Real.pi) ^ ((1 : ℝ) / 2)) /
        |(Matrix.diagonal b).det| := by
  calc
    (∫ z : Fin q -> ℝ,
      Real.exp (-(gramEnergy (Matrix.diagonal b) z) / 2)) =
        ∫ z : Fin q -> ℝ,
          Real.exp (-(∑ i, b i ^ 2 * z i ^ 2) / 2) := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [gramEnergy_diagonal_eq_sum_sq_mul_sq]
    _ = ∏ i, (2 * Real.pi) ^ ((1 : ℝ) / 2) / |b i| :=
      integral_exp_neg_sum_sq_mul_sq b hb
    _ = (∏ _i : Fin q, (2 * Real.pi) ^ ((1 : ℝ) / 2)) /
        |(Matrix.diagonal b).det| := by
      rw [Finset.prod_div_distrib, abs_det_diagonal_eq_prod_abs]

end

end VPSP.R7FiniteDiagonalGramNormalizer

#print axioms VPSP.R7FiniteDiagonalGramNormalizer.abs_det_diagonal_eq_prod_abs
#print axioms VPSP.R7FiniteDiagonalGramNormalizer.integral_exp_neg_half_gramEnergy_diagonal
