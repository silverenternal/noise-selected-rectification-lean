import Research.NoiseSelectedRectification.R7MatrixGramCoercivityLeanAtom

/-!
# Positive inverse Frobenius coefficient for R7

For a nonempty finite coordinate space, a left inverse cannot have zero
Frobenius energy.  This removes the extra nonzero-coefficient premise from
the fixed-matrix R7 Gram coercivity bound.  The result is pointwise finite
dimensional and contains no integration or asymptotic claim.
-/

namespace VPSP.R7MatrixInverseFrobeniusPositiveLeanAtom

noncomputable section

open Matrix
open VPSP.R7MatrixGaussianKernelReduction
open VPSP.R7MatrixGramCoercivityLeanAtom

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- A left inverse has strictly positive squared Frobenius coefficient on a
nonempty finite coordinate space. -/
theorem frobeniusEnergy_pos_of_mul_eq_one
    {A B : Matrix n n ℝ} (hleft : B * A = 1) :
    0 < frobeniusEnergy B := by
  have hnonneg : 0 ≤ frobeniusEnergy B := by
    unfold frobeniusEnergy
    exact Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg (B i j)
  by_contra hpos
  have hzero : frobeniusEnergy B = 0 :=
    le_antisymm (le_of_not_gt hpos) hnonneg
  have hB : B = 0 := by
    ext i j
    have hrow : ∑ j, (B i j) ^ 2 = 0 := by
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        Finset.sum_nonneg fun l _ => sq_nonneg (B k l))).mp
        (by simpa only [frobeniusEnergy] using hzero) i (Finset.mem_univ _)
    have hentry_sq : (B i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (B i k))).mp
        hrow j (Finset.mem_univ _)
    exact sq_eq_zero_iff.mp hentry_sq
  rw [hB] at hleft
  norm_num at hleft

/-- The existing reciprocal-Frobenius Gram coercivity estimate therefore
needs no separate nonzero-energy premise for a left inverse. -/
theorem inv_frobeniusEnergy_mul_normalEnergy_le_gramEnergy_of_mul_eq_one
    {A B : Matrix n n ℝ} (hleft : B * A = 1) (x : n → ℝ) :
    (frobeniusEnergy B)⁻¹ * normalEnergy x ≤ gramEnergy A x := by
  exact inv_frobeniusEnergy_mul_normalEnergy_le_gramEnergy_of_leftInverse hleft
    (ne_of_gt (frobeniusEnergy_pos_of_mul_eq_one hleft)) x

end

end VPSP.R7MatrixInverseFrobeniusPositiveLeanAtom

#print axioms VPSP.R7MatrixInverseFrobeniusPositiveLeanAtom.frobeniusEnergy_pos_of_mul_eq_one
#print axioms VPSP.R7MatrixInverseFrobeniusPositiveLeanAtom.inv_frobeniusEnergy_mul_normalEnergy_le_gramEnergy_of_mul_eq_one
