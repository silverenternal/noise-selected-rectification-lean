import Research.NoiseSelectedRectification.R7SquareMatrixGaussianIntegral
import Research.NoiseSelectedRectification.R7MatrixGramDeterminantLeanAtom

/-!
# General fixed-matrix Gaussian-prior normalizer: factorization interface

This module proves the arbitrary-coordinate Gaussian-prior fibre formula
conditional only on a concrete square Gram factor `BᵀB = I + s AᵀA`.
The factorization hypothesis is the exact algebraic interface discharged by
an LDL/Cholesky construction; no diagonal-coordinate assumption remains in
the integration theorem itself.
-/

namespace VPSP.R7GeneralMatrixGaussianPriorConditional

open Matrix MeasureTheory
open VPSP.R7MatrixGaussianKernelReduction
open VPSP.R7SquareMatrixGaussianIntegral
open VPSP.R7MatrixGramDeterminantLeanAtom

noncomputable section

/-- Standard Gaussian density on the finite Euclidean coordinate space. -/
def euclideanStandardGaussianDensity {q : ℕ} (x : EuclideanSpace ℝ (Fin q)) : ℝ :=
  Real.exp (-‖x‖ ^ 2 / 2) / (2 * Real.pi) ^ ((q : ℝ) / 2)

/-- Euclidean norm squared is the literal normal energy after `WithLp` coercion. -/
theorem norm_sq_eq_normalEnergy {q : ℕ} (x : EuclideanSpace ℝ (Fin q)) :
    ‖x‖ ^ 2 = normalEnergy (WithLp.ofLp x) := by
  change ‖x‖ ^ 2 = dotProduct (WithLp.ofLp x) (WithLp.ofLp x)
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [dotProduct, Real.norm_eq_abs, pow_two]
  apply Finset.sum_congr rfl
  intro i _
  calc
    |x.ofLp i| * |x.ofLp i| = |x.ofLp i| ^ 2 := by ring
    _ = x.ofLp i ^ 2 := sq_abs _
    _ = x.ofLp i * x.ofLp i := by ring

/-- A certified Gram factor combines the prior energy and the matrix likelihood
into one ordinary square-matrix Gaussian energy. -/
theorem prior_likelihood_kernel_eq_factor_kernel
    {q : ℕ} (A B : Matrix (Fin q) (Fin q) ℝ) (s : ℝ)
    (hfactor : B.transpose * B = 1 + s • (A.transpose * A))
    (x : EuclideanSpace ℝ (Fin q)) :
    Real.exp (-‖x‖ ^ 2 / 2) *
        Real.exp (-(s * gramEnergy A (WithLp.ofLp x)) / 2) =
      Real.exp (-(gramEnergy B (WithLp.ofLp x)) / 2) := by
  rw [← Real.exp_add]
  congr 1
  rw [norm_sq_eq_normalEnergy]
  unfold gramEnergy normalEnergy
  rw [hfactor]
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp only [dotProduct_add, dotProduct_smul]
  ring

/-- The determinant of a certified Gram factor is exactly the determinant
appearing in the arbitrary fixed-matrix prior normalizer. -/
theorem sqrt_det_factor_eq_abs_det
    {q : ℕ} (A B : Matrix (Fin q) (Fin q) ℝ) (s : ℝ)
    (hfactor : B.transpose * B = 1 + s • (A.transpose * A)) :
    Real.sqrt ((1 + s • (A.transpose * A)).det) = |B.det| := by
  rw [← hfactor]
  exact sqrt_det_transpose_mul_self B


/-- Nonnegative likelihood precision makes the prior-plus-Gram matrix positive
 definite, so every certified factor is automatically nonsingular. -/
theorem factor_det_ne_zero_of_nonneg_precision
    {q : ℕ} (A B : Matrix (Fin q) (Fin q) ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hfactor : B.transpose * B = 1 + s • (A.transpose * A)) : B.det ≠ 0 := by
  have hpsd : (s • (A.transpose * A)).PosSemidef := by
    simpa using (Matrix.posSemidef_conjTranspose_mul_self A).smul hs
  have hpd : (1 + s • (A.transpose * A)).PosDef :=
    Matrix.PosDef.one.add_posSemidef hpsd
  have hpos : 0 < (B.transpose * B).det := by
    rw [hfactor]
    exact hpd.det_pos
  rw [Matrix.det_mul, Matrix.det_transpose] at hpos
  intro hzero
  rw [hzero] at hpos
  norm_num at hpos

/-- Full arbitrary-coordinate Gaussian-prior fibre integral, once an explicit
Gram factor is supplied.  This is the matrix form needed by manuscript (49):
no coordinate diagonality is used in the analytic calculation. -/
theorem integral_euclideanStandardGaussianDensity_mul_matrixLikelihood_eq_inv_sqrt_det
    {q : ℕ} (A B : Matrix (Fin q) (Fin q) ℝ) (s : ℝ)
    (hfactor : B.transpose * B = 1 + s • (A.transpose * A))
    (hBdet : B.det ≠ 0) :
    (∫ x : EuclideanSpace ℝ (Fin q),
      euclideanStandardGaussianDensity x *
        Real.exp (-(s * gramEnergy A (WithLp.ofLp x)) / 2)) =
      (Real.sqrt ((1 + s • (A.transpose * A)).det))⁻¹ := by
  have hkernel : ∀ x : EuclideanSpace ℝ (Fin q),
      euclideanStandardGaussianDensity x *
          Real.exp (-(s * gramEnergy A (WithLp.ofLp x)) / 2) =
        ((2 * Real.pi) ^ ((q : ℝ) / 2))⁻¹ *
          Real.exp (-(gramEnergy B (WithLp.ofLp x)) / 2) := by
    intro x
    unfold euclideanStandardGaussianDensity
    rw [div_eq_mul_inv]
    calc
      Real.exp (-‖x‖ ^ 2 / 2) * ((2 * Real.pi) ^ ((q : ℝ) / 2))⁻¹ *
          Real.exp (-(s * gramEnergy A (WithLp.ofLp x)) / 2) =
          ((2 * Real.pi) ^ ((q : ℝ) / 2))⁻¹ *
            (Real.exp (-‖x‖ ^ 2 / 2) *
              Real.exp (-(s * gramEnergy A (WithLp.ofLp x)) / 2)) := by ring
      _ = _ := by rw [prior_likelihood_kernel_eq_factor_kernel A B s hfactor]
  rw [show (∫ x : EuclideanSpace ℝ (Fin q),
      euclideanStandardGaussianDensity x *
        Real.exp (-(s * gramEnergy A (WithLp.ofLp x)) / 2)) =
      ∫ x : EuclideanSpace ℝ (Fin q),
        ((2 * Real.pi) ^ ((q : ℝ) / 2))⁻¹ *
          Real.exp (-(gramEnergy B (WithLp.ofLp x)) / 2) by
      apply integral_congr_ae
      filter_upwards [] with x
      exact hkernel x,
    integral_const_mul,
    integral_exp_neg_half_gramEnergy_euclidean B hBdet]
  rw [sqrt_det_factor_eq_abs_det A B s hfactor]
  have hpow : (2 * Real.pi) ^ ((q : ℝ) / 2) ≠ 0 := by positivity
  field_simp


/-- The preceding fibre formula needs no separately supplied nonsingularity
certificate when the likelihood precision is nonnegative. -/
theorem integral_euclideanStandardGaussianDensity_mul_matrixLikelihood_eq_inv_sqrt_det_of_nonneg
    {q : ℕ} (A B : Matrix (Fin q) (Fin q) ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hfactor : B.transpose * B = 1 + s • (A.transpose * A)) :
    (∫ x : EuclideanSpace ℝ (Fin q),
      euclideanStandardGaussianDensity x *
        Real.exp (-(s * gramEnergy A (WithLp.ofLp x)) / 2)) =
      (Real.sqrt ((1 + s • (A.transpose * A)).det))⁻¹ :=
  integral_euclideanStandardGaussianDensity_mul_matrixLikelihood_eq_inv_sqrt_det A B s hfactor
    (factor_det_ne_zero_of_nonneg_precision A B hs hfactor)

end
end VPSP.R7GeneralMatrixGaussianPriorConditional

#print axioms VPSP.R7GeneralMatrixGaussianPriorConditional.prior_likelihood_kernel_eq_factor_kernel
#print axioms VPSP.R7GeneralMatrixGaussianPriorConditional.sqrt_det_factor_eq_abs_det
#print axioms VPSP.R7GeneralMatrixGaussianPriorConditional.integral_euclideanStandardGaussianDensity_mul_matrixLikelihood_eq_inv_sqrt_det

#print axioms VPSP.R7GeneralMatrixGaussianPriorConditional.factor_det_ne_zero_of_nonneg_precision
#print axioms VPSP.R7GeneralMatrixGaussianPriorConditional.integral_euclideanStandardGaussianDensity_mul_matrixLikelihood_eq_inv_sqrt_det_of_nonneg
