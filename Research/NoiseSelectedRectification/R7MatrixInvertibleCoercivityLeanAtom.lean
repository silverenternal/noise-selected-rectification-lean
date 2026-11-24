import Research.NoiseSelectedRectification.R7MatrixGramCoercivityLeanAtom

/-!
# Explicit invertible-matrix coercivity for the R7 phase family

For a finite real matrix with nonzero determinant, this module constructs its
inverse from the adjugate and feeds it into the existing Frobenius--Gram
estimate.  It is a pointwise finite-dimensional result only: it contains no
Gaussian integration, cutoff asymptotics, or total-variation assertion.
-/

namespace VPSP.R7MatrixInvertibleCoercivityLeanAtom

noncomputable section

open Matrix
open VPSP.R7MatrixGaussianKernelReduction
open VPSP.R7MatrixGramCoercivityLeanAtom

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The adjugate formula for the inverse of a nonsingular real matrix. -/
def adjugateInverse (A : Matrix n n ℝ) : Matrix n n ℝ :=
  A.det⁻¹ • A.adjugate

/-- The adjugate inverse is a left inverse whenever the determinant is nonzero. -/
theorem adjugateInverse_mul {A : Matrix n n ℝ} (hA : A.det ≠ 0) :
    adjugateInverse A * A = 1 := by
  rw [adjugateInverse, smul_mul, adjugate_mul]
  simp [hA]

/-- The same explicit matrix is also a right inverse. -/
theorem mul_adjugateInverse {A : Matrix n n ℝ} (hA : A.det ≠ 0) :
    A * adjugateInverse A = 1 := by
  rw [adjugateInverse, mul_smul_comm, mul_adjugate, smul_smul]
  simp [hA]

/-- Nonsingularity supplies the exact left-inverse hypothesis required by the
existing finite Frobenius--Gram estimate. -/
theorem normalEnergy_le_adjugateInverse_frobenius_mul_gramEnergy
    {A : Matrix n n ℝ} (hA : A.det ≠ 0) (x : n → ℝ) :
    normalEnergy x ≤ frobeniusEnergy (adjugateInverse A) * gramEnergy A x := by
  exact normalEnergy_le_frobeniusEnergy_mul_gramEnergy (adjugateInverse_mul hA) x

/-- Any reciprocal bound for the explicit adjugate inverse is a coercivity
constant for a matrix with nonzero determinant. -/
theorem gramEnergy_coercive_of_det_ne_zero_frobenius_bound
    {A : Matrix n n ℝ} {c : ℝ} (hA : A.det ≠ 0) (hc : 0 ≤ c)
    (hbound : c * frobeniusEnergy (adjugateInverse A) ≤ 1) (x : n → ℝ) :
    c * normalEnergy x ≤ gramEnergy A x := by
  exact gramEnergy_coercive_of_leftInverse_frobenius_bound (adjugateInverse_mul hA)
    hc hbound x

/-- The corresponding fixed-matrix Gaussian kernel bound now follows directly
from the nonsingularity assumption and an explicit finite coefficient bound. -/
theorem gaussianKernel_le_of_det_ne_zero_frobenius_bound
    {A : Matrix n n ℝ} {x : n → ℝ} {s c : ℝ} (hA : A.det ≠ 0) (hs : 0 ≤ s)
    (hc : 0 ≤ c) (hbound : c * frobeniusEnergy (adjugateInverse A) ≤ 1) :
    Real.exp (-s * pushedNormalEnergy A x) ≤
      Real.exp (-s * (c * normalEnergy x)) := by
  exact gaussianKernel_le_of_gram_lower hs
    (gramEnergy_coercive_of_det_ne_zero_frobenius_bound hA hc hbound x)

end

end VPSP.R7MatrixInvertibleCoercivityLeanAtom

#print axioms VPSP.R7MatrixInvertibleCoercivityLeanAtom.adjugateInverse_mul
#print axioms VPSP.R7MatrixInvertibleCoercivityLeanAtom.mul_adjugateInverse
#print axioms VPSP.R7MatrixInvertibleCoercivityLeanAtom.normalEnergy_le_adjugateInverse_frobenius_mul_gramEnergy
#print axioms VPSP.R7MatrixInvertibleCoercivityLeanAtom.gramEnergy_coercive_of_det_ne_zero_frobenius_bound
#print axioms VPSP.R7MatrixInvertibleCoercivityLeanAtom.gaussianKernel_le_of_det_ne_zero_frobenius_bound
