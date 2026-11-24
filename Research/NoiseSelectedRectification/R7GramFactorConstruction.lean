import Mathlib.Analysis.Matrix.Order
import Research.NoiseSelectedRectification.R7GeneralMatrixGaussianPriorConditional

/-!
# Gram factor construction for a prior plus Gaussian likelihood

The positive definite matrix `I + s Aᵀ A` has the concrete CFC positive
square root as a Gram factor. This closes the factor-existence hypothesis in
the arbitrary fixed-matrix Gaussian-prior fibre normalizer.
-/

namespace VPSP.R7GramFactorConstruction

open Matrix
open scoped MatrixOrder
open VPSP.R7MatrixGaussianKernelReduction
open VPSP.R7GeneralMatrixGaussianPriorConditional

noncomputable section

/-- The CFC positive square root of a real positive-semidefinite matrix is a
literal transpose Gram factor. -/
theorem cfcSqrt_transpose_mul_self_eq
    {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ) (hM : M.PosSemidef) :
    (CFC.sqrt M).transpose * CFC.sqrt M = M := by
  have hsqrt_psd : (CFC.sqrt M).PosSemidef :=
    (CFC.sqrt_nonneg M).posSemidef
  have hsymmetric : (CFC.sqrt M).transpose = CFC.sqrt M := by
    have hstar : star (CFC.sqrt M) = CFC.sqrt M := hsqrt_psd.isHermitian.star_eq
    simpa [Matrix.star_eq_conjTranspose] using hstar
  rw [hsymmetric]
  simpa [pow_two] using (CFC.sq_sqrt M hM.nonneg)

/-- A nonnegative likelihood precision gives a concrete Gram factor for the
prior-plus-likelihood quadratic form. -/
theorem exists_priorLikelihood_gramFactor
    {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ∃ B : Matrix (Fin q) (Fin q) ℝ,
      B.transpose * B = 1 + s • (A.transpose * A) := by
  have hpsd : (s • (A.transpose * A)).PosSemidef := by
    simpa using (Matrix.posSemidef_conjTranspose_mul_self A).smul hs
  have hM : (1 + s • (A.transpose * A)).PosSemidef :=
    Matrix.PosDef.one.add_posSemidef hpsd |>.posSemidef
  refine ⟨CFC.sqrt (1 + s • (A.transpose * A)), ?_⟩
  exact cfcSqrt_transpose_mul_self_eq _ hM

/-- The arbitrary-coordinate Gaussian-prior fibre normalizer has no remaining
factor hypothesis when the likelihood precision is nonnegative. -/
theorem integral_euclideanStandardGaussianDensity_mul_matrixLikelihood_eq_inv_sqrt_det
    {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (∫ x : EuclideanSpace ℝ (Fin q),
      euclideanStandardGaussianDensity x *
        Real.exp (-(s * gramEnergy A (WithLp.ofLp x)) / 2)) =
      (Real.sqrt ((1 + s • (A.transpose * A)).det))⁻¹ := by
  obtain ⟨B, hB⟩ := exists_priorLikelihood_gramFactor A hs
  exact integral_euclideanStandardGaussianDensity_mul_matrixLikelihood_eq_inv_sqrt_det_of_nonneg
    A B hs hB

end
end VPSP.R7GramFactorConstruction

#print axioms VPSP.R7GramFactorConstruction.cfcSqrt_transpose_mul_self_eq
#print axioms VPSP.R7GramFactorConstruction.exists_priorLikelihood_gramFactor
#print axioms VPSP.R7GramFactorConstruction.integral_euclideanStandardGaussianDensity_mul_matrixLikelihood_eq_inv_sqrt_det
