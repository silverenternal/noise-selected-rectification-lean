import Mathlib

/-!
# Pointwise matrix Gaussian-kernel reduction for R7

This module proves only finite-dimensional, pointwise identities and a
conditional soft-cutoff comparison.  It does not assert a change-of-variables
formula, Gaussian integral, or asymptotic statement.
-/

namespace VPSP.R7MatrixGaussianKernelReduction

noncomputable section

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The unnormalised squared Euclidean coordinate energy. -/
def normalEnergy (x : n -> ℝ) : ℝ := dotProduct x x

/-- The energy after the fixed normal linear matrix `A`. -/
def pushedNormalEnergy (A : Matrix n n ℝ) (x : n -> ℝ) : ℝ :=
  normalEnergy (A.mulVec x)

/-- The Gram quadratic form written in the original normal coordinates. -/
def gramEnergy (A : Matrix n n ℝ) (x : n -> ℝ) : ℝ :=
  dotProduct x ((A.transpose * A).mulVec x)

/-- The fixed-matrix normal energy is exactly its transpose-Gram quadratic
form.  This is the pointwise exponent reduction before any integration. -/
theorem pushedNormalEnergy_eq_gramEnergy (A : Matrix n n ℝ) (x : n -> ℝ) :
    pushedNormalEnergy A x = gramEnergy A x := by
  unfold pushedNormalEnergy normalEnergy gramEnergy
  rw [<- Matrix.mulVec_mulVec]
  exact (Matrix.dotProduct_transpose_mulVec A x (A.mulVec x)).symm

/-- For an explicitly diagonal matrix, the pushed energy is the displayed
sum of coordinate squares.  This is a coordinate calculation, with no
diagonalization assertion for a general matrix. -/
theorem pushedNormalEnergy_diagonal_eq_sum_sq_mul_sq (b x : n → ℝ) :
    pushedNormalEnergy (diagonal b) x = ∑ i, b i ^ 2 * x i ^ 2 := by
  unfold pushedNormalEnergy normalEnergy
  simp only [dotProduct, mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The Gram energy of an explicitly diagonal matrix is the corresponding
coordinate-weighted square sum. -/
theorem gramEnergy_diagonal_eq_sum_sq_mul_sq (b x : n → ℝ) :
    gramEnergy (diagonal b) x = ∑ i, b i ^ 2 * x i ^ 2 := by
  rw [← pushedNormalEnergy_eq_gramEnergy]
  exact pushedNormalEnergy_diagonal_eq_sum_sq_mul_sq b x

/-- The corresponding unnormalised Gaussian kernel has the exact Gram-form
exponent. -/
theorem gaussianKernel_matrix_eq_gram (A : Matrix n n ℝ) (x : n -> ℝ) (s : ℝ) :
    Real.exp (-s * pushedNormalEnergy A x) =
      Real.exp (-s * gramEnergy A x) := by
  rw [pushedNormalEnergy_eq_gramEnergy]

/-- A coercive Gram lower bound gives a pointwise soft-cutoff upper bound for
the matrix Gaussian kernel.  The lower-bound hypothesis is intentionally
explicit: deriving it from matrix invertibility is a separate analytic node. -/
theorem gaussianKernel_le_of_gram_lower
    {A : Matrix n n ℝ} {x : n -> ℝ} {s c : ℝ}
    (hs : 0 <= s) (hcoercive : c * normalEnergy x <= gramEnergy A x) :
    Real.exp (-s * pushedNormalEnergy A x) <=
      Real.exp (-s * (c * normalEnergy x)) := by
  apply Real.exp_le_exp.mpr
  rw [pushedNormalEnergy_eq_gramEnergy]
  nlinarith

/-- Every matrix-induced Gram energy is nonnegative, with no invertibility
assumption. -/
theorem gramEnergy_nonneg (A : Matrix n n ℝ) (x : n -> ℝ) :
    0 <= gramEnergy A x := by
  rw [<- pushedNormalEnergy_eq_gramEnergy]
  unfold pushedNormalEnergy normalEnergy
  exact Finset.sum_nonneg fun i _ => by
    simpa [pow_two] using sq_nonneg ((A.mulVec x) i)

end

end VPSP.R7MatrixGaussianKernelReduction

#print axioms VPSP.R7MatrixGaussianKernelReduction.pushedNormalEnergy_eq_gramEnergy
#print axioms VPSP.R7MatrixGaussianKernelReduction.pushedNormalEnergy_diagonal_eq_sum_sq_mul_sq
#print axioms VPSP.R7MatrixGaussianKernelReduction.gramEnergy_diagonal_eq_sum_sq_mul_sq
#print axioms VPSP.R7MatrixGaussianKernelReduction.gaussianKernel_matrix_eq_gram
#print axioms VPSP.R7MatrixGaussianKernelReduction.gaussianKernel_le_of_gram_lower
#print axioms VPSP.R7MatrixGaussianKernelReduction.gramEnergy_nonneg
