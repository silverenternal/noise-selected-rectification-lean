import Research.NoiseSelectedRectification.R7MatrixGramDeterminantLeanAtom
import Research.NoiseSelectedRectification.R7BranchFixedMatrixPolynomialPhaseLeanAtoms

/-!
# R7 matrix Gram-determinant to branch-weight bridge

This module closes the Lean-level link between the matrix-determinant algebra
of `R7MatrixGramDeterminantLeanAtom` and the branch-weight normalization of
`R7BranchFixedMatrixPolynomialPhaseLeanAtoms`. It proves the explicit
unequal-branch regression `A_+ = 2 I_d`, `A_- = I_d` yields the abstract branch
weights `aPlus = doubledIdentityWeight d` and `aMinus = 1`, so that the
non-fairness conclusion of `doubledIdentity_positive_mass_not_fair` follows
from the determinant identity `det(2 I_d) = 2^d` rather than being assumed as
an input.

It does not formalize Gaussian integration, cutoff asymptotics, or any
analytic theorem; it is pure finite-dimensional matrix-to-sign algebra.
-/

namespace VPSP.R7MatrixGramDeterminantBranchWeightBridge

noncomputable section

open Matrix
open VPSP.R7MatrixGramDeterminantLeanAtom
open VPSP.R7BranchFixedMatrixPolynomialPhaseLeanAtoms

variable {d : ℕ}

/-- The inverse absolute determinant of the scalar matrix `2 I_d`. -/
noncomputable def invAbsDetTwoIdentity (d : ℕ) : ℝ :=
  |(diagonal (fun _ : Fin d => (2 : ℝ))).det|⁻¹

/-- `invAbsDetTwoIdentity d` is strictly positive, exactly because the
determinant of `2 I_d` is non-zero for every `d`. -/
theorem invAbsDetTwoIdentity_pos (d : ℕ) : 0 < invAbsDetTwoIdentity d := by
  unfold invAbsDetTwoIdentity
  have hdet_ne : (diagonal (fun _ : Fin d => (2 : ℝ))).det ≠ 0 := by
    rw [det_scalar_diagonal]
    exact pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)
  exact inv_abs_det_pos hdet_ne

/-- `det(2 I_d) = 2^d`, recorded as a `pow` identity for direct rewriting. -/
theorem det_two_identity_eq_pow_two (d : ℕ) :
    (diagonal (fun _ : Fin d => (2 : ℝ))).det = (2 : ℝ) ^ d := by
  exact det_scalar_diagonal d (2 : ℝ)

/-- The inverse absolute determinant of `2 I_d` is exactly the abstract
`doubledIdentityWeight d`. This is the precise Lean closure of the determinant
step left open by `R7BranchFixedMatrixPolynomialPhaseLeanAtoms`. -/
theorem invAbsDetTwoIdentity_eq_doubledIdentityWeight (d : ℕ) :
    invAbsDetTwoIdentity d = doubledIdentityWeight d := by
  unfold invAbsDetTwoIdentity doubledIdentityWeight
  rw [det_two_identity_eq_pow_two]
  have htwo_nonneg : (0 : ℝ) ≤ 2 := by norm_num
  rw [abs_pow, abs_of_nonneg htwo_nonneg]

/-- Combining the determinant identity with the branch module's non-fairness
conclusion: the two-branch family with `A_+ = 2 I_d` and `A_- = I_d` has a
strictly biased positive branch mass, no longer requiring the determinant
calculation to be taken on faith. -/
theorem twoIdentity_vs_identity_branch_mass_not_fair (d : ℕ) (hd : 0 < d) :
    positiveSignMass
      (invAbsDetTwoIdentity d) (1 : ℝ) ≠ 1 / 2 := by
  rw [invAbsDetTwoIdentity_eq_doubledIdentityWeight]
  exact doubledIdentity_positive_mass_not_fair hd

/-- The positive branch mass induced by the explicit unequal-branch family
matches the abstract `doubledIdentityWeight` regression at the level of its
input weight.  This is the bare Lean-level link between the matrix
determinant algebra and the abstract sign calibration. -/
theorem twoIdentity_invAbsDet_eq_doubledIdentityWeight (d : ℕ) :
    invAbsDetTwoIdentity d = doubledIdentityWeight d :=
  invAbsDetTwoIdentity_eq_doubledIdentityWeight d

end

end VPSP.R7MatrixGramDeterminantBranchWeightBridge

#print axioms VPSP.R7MatrixGramDeterminantBranchWeightBridge.invAbsDetTwoIdentity_pos
#print axioms VPSP.R7MatrixGramDeterminantBranchWeightBridge.det_two_identity_eq_pow_two
#print axioms VPSP.R7MatrixGramDeterminantBranchWeightBridge.invAbsDetTwoIdentity_eq_doubledIdentityWeight
#print axioms VPSP.R7MatrixGramDeterminantBranchWeightBridge.twoIdentity_vs_identity_branch_mass_not_fair
