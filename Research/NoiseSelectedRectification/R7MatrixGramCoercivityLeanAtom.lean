import Research.NoiseSelectedRectification.R7MatrixGaussianKernelReduction

/-!
# Explicit finite-matrix Gram coercivity for the R7 phase family

For a supplied left inverse `B` of `A`, the squared Frobenius coefficient of
`B` gives a concrete lower bound for the Gram energy of `A`.  This is a
finite-dimensional estimate only; it contains no Gaussian integration or
asymptotic assertion.
-/

namespace VPSP.R7MatrixGramCoercivityLeanAtom

noncomputable section

open Matrix
open VPSP.R7MatrixGaussianKernelReduction

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Squared Frobenius coefficient, written as a finite coordinate sum. -/
def frobeniusEnergy (A : Matrix n n ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j) ^ 2

theorem normalEnergy_eq_sum_sq (x : n → ℝ) :
    normalEnergy x = ∑ i, x i ^ 2 := by
  unfold normalEnergy dotProduct
  simp_rw [pow_two]

/-- One row of a matrix obeys the finite Cauchy--Schwarz estimate. -/
theorem mulVec_component_sq_le_frobenius_row_mul_normalEnergy
    (B : Matrix n n ℝ) (y : n → ℝ) (i : n) :
    (B.mulVec y i) ^ 2 ≤ (∑ j, (B i j) ^ 2) * normalEnergy y := by
  rw [normalEnergy_eq_sum_sq]
  simpa only [Matrix.mulVec, dotProduct, Finset.sum_const_zero, Finset.sum_mul] using
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => B i j) y)

/-- The concrete Frobenius coefficient bounds the energy after any matrix. -/
theorem normalEnergy_mulVec_le_frobeniusEnergy_mul_normalEnergy
    (B : Matrix n n ℝ) (y : n → ℝ) :
    normalEnergy (B.mulVec y) ≤ frobeniusEnergy B * normalEnergy y := by
  rw [normalEnergy_eq_sum_sq (B.mulVec y), normalEnergy_eq_sum_sq y]
  unfold frobeniusEnergy
  calc
    ∑ i, (B.mulVec y i) ^ 2 ≤ ∑ i, ((∑ j, (B i j) ^ 2) * ∑ j, y j ^ 2) := by
          gcongr with i
          simpa only [normalEnergy_eq_sum_sq] using
            mulVec_component_sq_le_frobenius_row_mul_normalEnergy B y i
    _ = (∑ i, ∑ j, (B i j) ^ 2) * ∑ j, y j ^ 2 := by
          rw [Finset.sum_mul]

/-- A left inverse converts the explicit Frobenius bound into a Gram lower
bound.  The coefficient is fully concrete once an inverse matrix is supplied. -/
theorem normalEnergy_le_frobeniusEnergy_mul_gramEnergy
    {A B : Matrix n n ℝ} (hleft : B * A = 1) (x : n → ℝ) :
    normalEnergy x ≤ frobeniusEnergy B * gramEnergy A x := by
  rw [← pushedNormalEnergy_eq_gramEnergy]
  have h := normalEnergy_mulVec_le_frobeniusEnergy_mul_normalEnergy B (A.mulVec x)
  simpa only [Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec, pushedNormalEnergy] using h

/-- Any positive reciprocal upper bound for the supplied inverse coefficient
is a Gram coercivity constant. -/
theorem gramEnergy_coercive_of_leftInverse_frobenius_bound
    {A B : Matrix n n ℝ} {c : ℝ} (hleft : B * A = 1)
    (hc : 0 ≤ c) (hbound : c * frobeniusEnergy B ≤ 1) (x : n → ℝ) :
    c * normalEnergy x ≤ gramEnergy A x := by
  have henergy := normalEnergy_le_frobeniusEnergy_mul_gramEnergy hleft x
  have hgram := gramEnergy_nonneg A x
  calc
    c * normalEnergy x ≤ c * (frobeniusEnergy B * gramEnergy A x) :=
      mul_le_mul_of_nonneg_left henergy hc
    _ = (c * frobeniusEnergy B) * gramEnergy A x := by ring
    _ ≤ 1 * gramEnergy A x := mul_le_mul_of_nonneg_right hbound hgram
    _ = gramEnergy A x := one_mul _

/-- In particular, the reciprocal squared-Frobenius coefficient is a valid
coercivity constant when it is nonzero. -/
theorem inv_frobeniusEnergy_mul_normalEnergy_le_gramEnergy_of_leftInverse
    {A B : Matrix n n ℝ} (hleft : B * A = 1) (hB : frobeniusEnergy B ≠ 0)
    (x : n → ℝ) :
    (frobeniusEnergy B)⁻¹ * normalEnergy x ≤ gramEnergy A x := by
  apply gramEnergy_coercive_of_leftInverse_frobenius_bound hleft
  · exact inv_nonneg.mpr (by
      unfold frobeniusEnergy
      exact Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => sq_nonneg (B i j))
  · field_simp
    exact le_rfl
  
end

end VPSP.R7MatrixGramCoercivityLeanAtom

#print axioms VPSP.R7MatrixGramCoercivityLeanAtom.normalEnergy_mulVec_le_frobeniusEnergy_mul_normalEnergy
#print axioms VPSP.R7MatrixGramCoercivityLeanAtom.normalEnergy_le_frobeniusEnergy_mul_gramEnergy
#print axioms VPSP.R7MatrixGramCoercivityLeanAtom.gramEnergy_coercive_of_leftInverse_frobenius_bound
#print axioms VPSP.R7MatrixGramCoercivityLeanAtom.inv_frobeniusEnergy_mul_normalEnergy_le_gramEnergy_of_leftInverse
