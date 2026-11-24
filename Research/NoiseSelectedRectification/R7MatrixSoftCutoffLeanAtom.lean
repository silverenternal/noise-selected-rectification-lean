import Mathlib

/-!
# Scalar spectral soft-cutoff atom for the R7 fixed-matrix phase family

This module proves the two pointwise inequalities used for one positive
spectral channel of `det (I + exp s * C^-1)^(-1/2)`.  It contains no spectral
decomposition, determinant factorization, Gaussian integration, asymptotic,
or total-variation statement.
-/

namespace VPSP.R7MatrixSoftCutoffLeanAtom

noncomputable section

/-- The positive scalar channel appearing after diagonalizing a positive Gram
inverse. -/
def spectralSoftCutoff (s a : ℝ) : ℝ :=
  (Real.sqrt (1 + Real.exp s * a))⁻¹

/-- A nonnegative spectral channel never increases the cutoff factor above
one. -/
theorem spectralSoftCutoff_nonneg {s a : ℝ} (_ha : 0 ≤ a) :
    0 ≤ spectralSoftCutoff s a := by
  unfold spectralSoftCutoff
  exact inv_nonneg.mpr (Real.sqrt_nonneg _)

theorem spectralSoftCutoff_le_one {s a : ℝ} (ha : 0 ≤ a) :
    spectralSoftCutoff s a ≤ 1 := by
  unfold spectralSoftCutoff
  have hinside : 1 ≤ 1 + Real.exp s * a := by
    nlinarith [Real.exp_pos s]
  have hsqrt : 1 ≤ Real.sqrt (1 + Real.exp s * a) :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by simpa using hinside)
  exact inv_le_one_of_one_le₀ hsqrt

/-- The scalar negative-side cutoff loss has the exact first-order constant
`a / 2`.  Substituting `u = exp s * a` is the one-channel form of the first
inequality in the R7 static-anisotropic blueprint. -/
theorem one_sub_spectralSoftCutoff_le_exp_mul {s a : ℝ} (ha : 0 ≤ a) :
    1 - spectralSoftCutoff s a ≤ Real.exp s * a / 2 := by
  unfold spectralSoftCutoff
  let r : ℝ := Real.sqrt (1 + Real.exp s * a)
  have hexp : 0 < Real.exp s := Real.exp_pos s
  have hinside : 0 ≤ 1 + Real.exp s * a := by positivity
  have hr0 : 0 < r := by
    dsimp [r]
    positivity
  have hr_sq : r ^ 2 = 1 + Real.exp s * a := by
    dsimp [r]
    rw [Real.sq_sqrt hinside]
  have hr1 : 1 ≤ r := by
    nlinarith
  have hfactor : 0 ≤ (r - 1) ^ 2 * (r + 2) := by positivity
  have hmult : (1 - r⁻¹) * 2 * r ≤ (Real.exp s * a) * r := by
    rw [show Real.exp s * a = r ^ 2 - 1 by nlinarith [hr_sq]]
    field_simp
    nlinarith [hfactor]
  rw [show Real.sqrt (1 + Real.exp s * a) = r by rfl]
  rw [div_eq_mul_inv]
  apply le_of_mul_le_mul_right _ hr0
  have hmult' : 2 * (r - 1) ≤ (Real.exp s * a) * r := by
    calc
      2 * (r - 1) = (1 - r⁻¹) * 2 * r := by field_simp [hr0.ne']
      _ ≤ (Real.exp s * a) * r := hmult
  nlinarith [hmult']

/- A positive spectral channel gives a denominator-cleared positive-side
tail inequality.  This is the finite algebraic form from which the usual
exponential decay is recovered after factorizing the finite determinant. -/
theorem spectralSoftCutoff_sq_mul_exp_mul_le_one {s a : ℝ}
    (ha : 0 < a) :
    (spectralSoftCutoff s a) ^ 2 * (Real.exp s * a) ≤ 1 := by
  unfold spectralSoftCutoff
  have hexp : 0 < Real.exp s := Real.exp_pos s
  have hinside : 0 < 1 + Real.exp s * a := by positivity
  have hsquare : (Real.sqrt (1 + Real.exp s * a)) ^ 2 =
      1 + Real.exp s * a := by
    rw [Real.sq_sqrt hinside.le]
  have hne : Real.sqrt (1 + Real.exp s * a) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 hinside)
  field_simp
  nlinarith [hsquare]

/-- Combining nonnegativity with the negative-side estimate gives the exact
one-channel soft-cutoff sandwich used below a cutoff. -/
theorem spectralSoftCutoff_loss_sandwich {s a : ℝ} (ha : 0 ≤ a) :
    0 ≤ 1 - spectralSoftCutoff s a ∧
      1 - spectralSoftCutoff s a ≤ Real.exp s * a / 2 := by
  constructor
  · linarith [spectralSoftCutoff_le_one (s := s) ha]
  · exact one_sub_spectralSoftCutoff_le_exp_mul ha

end

end VPSP.R7MatrixSoftCutoffLeanAtom

#print axioms VPSP.R7MatrixSoftCutoffLeanAtom.spectralSoftCutoff_le_one
#print axioms VPSP.R7MatrixSoftCutoffLeanAtom.one_sub_spectralSoftCutoff_le_exp_mul
#print axioms VPSP.R7MatrixSoftCutoffLeanAtom.spectralSoftCutoff_sq_mul_exp_mul_le_one
