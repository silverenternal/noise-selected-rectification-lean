import Mathlib.MeasureTheory.Integral.Pi
import Research.NoiseSelectedRectification.R7LogTailScalarGaussianNormalizer
import Research.NoiseSelectedRectification.R7MatrixGaussianKernelReduction

/-!
# Diagonal finite-dimensional Gaussian-prior fibre normalizer for active R7

This proves the exact high-dimensional prior-times-likelihood normalizer for
an *explicitly diagonal* fixed normal matrix.  It is the literal-coordinate
case of equation (49): no spectral theorem or arbitrary-matrix square-root
factorization is claimed here.
-/

namespace VPSP.R7LogTailDiagonalGaussianPriorNormalizer

open MeasureTheory Matrix
open scoped BigOperators
open VPSP.R7LogTailScalarGaussianNormalizer
open VPSP.R7MatrixGaussianKernelReduction

noncomputable section

/-- Product standard-Gaussian prior on literal finite coordinates. -/
def diagonalStandardGaussianPrior {q : ℕ} (y : Fin q → ℝ) : ℝ :=
  ∏ i, scalarStandardGaussianDensity (y i)

/-- Likelihood for the literal diagonal normal map `diag a`, with precision
`s`.  The active application has `s = (a₀ / ε)^2`; keeping `s` explicit
isolates the exact Gaussian integration atom. -/
def diagonalFixedMatrixLikelihood {q : ℕ} (a : Fin q → ℝ) (s : ℝ)
    (y : Fin q → ℝ) : ℝ :=
  ∏ i, Real.exp (-(s * a i ^ 2 * y i ^ 2) / 2)

/-- The prior times diagonal likelihood factorizes into the scalar normalizers. -/
theorem diagonal_prior_mul_likelihood_eq_product {q : ℕ} (a : Fin q → ℝ)
    {s : ℝ} (hs : 0 ≤ s) (y : Fin q → ℝ) :
    diagonalStandardGaussianPrior y * diagonalFixedMatrixLikelihood a s y =
      ∏ i, scalarStandardGaussianDensity (y i) *
        scalarLogTailFibreLikelihood (Real.sqrt s * a i) 1 (y i) := by
  unfold diagonalStandardGaussianPrior diagonalFixedMatrixLikelihood
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  unfold scalarLogTailFibreLikelihood
  congr 2
  rw [div_one, mul_pow, Real.sq_sqrt hs]

/-- Exact finite-dimensional Gaussian-prior fibre integral for an explicitly
specified diagonal fixed matrix. -/
theorem integral_diagonalStandardGaussianPrior_mul_diagonalFixedMatrixLikelihood
    {q : ℕ} (a : Fin q → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (∫ y : Fin q → ℝ,
      diagonalStandardGaussianPrior y * diagonalFixedMatrixLikelihood a s y) =
      ∏ i, (1 + s * a i ^ 2) ^ (-((1 : ℝ) / 2)) := by
  rw [show (∫ y : Fin q → ℝ,
      diagonalStandardGaussianPrior y * diagonalFixedMatrixLikelihood a s y) =
        ∫ y : Fin q → ℝ, ∏ i, scalarStandardGaussianDensity (y i) *
          scalarLogTailFibreLikelihood (Real.sqrt s * a i) 1 (y i) by
      apply integral_congr_ae
      filter_upwards [] with y
      exact diagonal_prior_mul_likelihood_eq_product a hs y,
    volume_pi]
  calc
    (∫ y : Fin q → ℝ, ∏ i, scalarStandardGaussianDensity (y i) *
        scalarLogTailFibreLikelihood (Real.sqrt s * a i) 1 (y i)
        ∂Measure.pi (fun _ : Fin q => volume)) =
        ∏ i, ∫ x : ℝ, scalarStandardGaussianDensity x *
          scalarLogTailFibreLikelihood (Real.sqrt s * a i) 1 x := by
      exact integral_fintype_prod_eq_prod (μ := fun _ : Fin q => volume)
        (fun i : Fin q => fun x : ℝ => scalarStandardGaussianDensity x *
          scalarLogTailFibreLikelihood (Real.sqrt s * a i) 1 x)
    _ = ∏ i, (1 + s * a i ^ 2) ^ (-((1 : ℝ) / 2)) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [integral_scalarStandardGaussian_mul_scalarLogTailFibreLikelihood]
      congr 2
      rw [div_one, mul_pow, Real.sq_sqrt hs]

/-- The literal matrix determinant in the diagonal formula is the product of
its coordinate normalizer bases. -/
theorem det_one_add_smul_diagonal_gram {q : ℕ} (a : Fin q → ℝ) (s : ℝ) :
    (1 + s • ((Matrix.diagonal a).transpose * Matrix.diagonal a)).det =
      ∏ i, (1 + s * a i ^ 2) := by
  have hgram : (Matrix.diagonal a).transpose * Matrix.diagonal a =
      Matrix.diagonal (fun i => a i ^ 2) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.diagonal_apply_eq, pow_two]
    · simp [hij]
  rw [hgram]
  have hdiag : 1 + s • Matrix.diagonal (fun i : Fin q => a i ^ 2) =
      Matrix.diagonal (fun i => 1 + s * a i ^ 2) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.diagonal_apply_eq]
    · simp [hij]
  rw [hdiag, Matrix.det_diagonal]

/-- Equation (49) for a literal diagonal fixed normal matrix: integrating the
standard Gaussian prior times the likelihood gives the inverse square root of
`det (I + s AᵀA)`. -/
theorem integral_diagonalStandardGaussianPrior_mul_diagonalFixedMatrixLikelihood_eq_inv_sqrt_det
    {q : ℕ} (a : Fin q → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (∫ y : Fin q → ℝ,
      diagonalStandardGaussianPrior y * diagonalFixedMatrixLikelihood a s y) =
      (Real.sqrt ((1 + s • ((Matrix.diagonal a).transpose * Matrix.diagonal a)).det))⁻¹ := by
  rw [integral_diagonalStandardGaussianPrior_mul_diagonalFixedMatrixLikelihood a hs,
    det_one_add_smul_diagonal_gram]
  rw [Real.sqrt_prod Finset.univ]
  · rw [← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity : 0 ≤ 1 + s * a i ^ 2)]
  · intro i _
    positivity

end
end VPSP.R7LogTailDiagonalGaussianPriorNormalizer

#print axioms VPSP.R7LogTailDiagonalGaussianPriorNormalizer.integral_diagonalStandardGaussianPrior_mul_diagonalFixedMatrixLikelihood
#print axioms VPSP.R7LogTailDiagonalGaussianPriorNormalizer.det_one_add_smul_diagonal_gram
#print axioms VPSP.R7LogTailDiagonalGaussianPriorNormalizer.integral_diagonalStandardGaussianPrior_mul_diagonalFixedMatrixLikelihood_eq_inv_sqrt_det
