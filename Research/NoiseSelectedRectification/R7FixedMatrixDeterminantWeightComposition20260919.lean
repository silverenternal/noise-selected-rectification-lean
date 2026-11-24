import Research.NoiseSelectedRectification.R7AffineBranchFixedMatrixPhaseBridge

/-!
# Composition law for fixed anisotropic determinant weights (R7)

The exact fibre coefficient of a composed fixed normal map factors into the
coefficients of its two stages.  This is a finite-dimensional algebraic atom:
it uses only determinant multiplicativity and positivity of nondegenerate
absolute determinants.  It does not assert any moving-matrix, phase, or
posterior asymptotic statement.
-/

namespace VPSP.R7FixedMatrixDeterminantWeightComposition20260919

open Matrix
open VPSP.R7AffineBranchFixedMatrixPhaseBridge

noncomputable section

/-- Inverse absolute determinant weights multiply under composition of two
fixed square normal maps. -/
theorem inverseDeterminantWeight_mul
    {q : ℕ} (A B : Matrix (Fin q) (Fin q) ℝ)
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    inverseDeterminantWeight (A * B) =
      inverseDeterminantWeight A * inverseDeterminantWeight B := by
  unfold inverseDeterminantWeight
  rw [Matrix.det_mul]
  rw [abs_mul]
  field_simp [abs_ne_zero.mpr hA, abs_ne_zero.mpr hB]

/-- The corresponding scaled fibre normalizer for a composed map factors into
its two determinant weights, with the common Gaussian scale appearing once. -/
theorem scaled_composed_weight_eq_product
    {q : ℕ} (A B : Matrix (Fin q) (Fin q) ℝ)
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) {s : ℝ} (hs : 0 < s) :
    (Real.sqrt s) ^ q *
        (commonPrecisionNormalizer q s * inverseDeterminantWeight (A * B)) =
      (2 * Real.pi) ^ ((q : ℝ) / 2) *
        (inverseDeterminantWeight A * inverseDeterminantWeight B) := by
  rw [inverseDeterminantWeight_mul A B hA hB]
  unfold commonPrecisionNormalizer
  have hsqrt : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hs)
  field_simp [hsqrt]

/-- Equal determinant magnitudes at both stages are preserved by composition
of the corresponding weights. -/
theorem composed_weight_eq_of_equal_abs_dets
    {q : ℕ} (A A' B B' : Matrix (Fin q) (Fin q) ℝ)
    (hA : A.det ≠ 0) (hA' : A'.det ≠ 0)
    (hB : B.det ≠ 0) (hB' : B'.det ≠ 0)
    (hAA' : |A.det| = |A'.det|) (hBB' : |B.det| = |B'.det|) :
    inverseDeterminantWeight (A * B) =
      inverseDeterminantWeight (A' * B') := by
  rw [inverseDeterminantWeight_mul A B hA hB,
    inverseDeterminantWeight_mul A' B' hA' hB']
  unfold inverseDeterminantWeight at *
  rw [hAA', hBB']

end
end VPSP.R7FixedMatrixDeterminantWeightComposition20260919

#print axioms VPSP.R7FixedMatrixDeterminantWeightComposition20260919.inverseDeterminantWeight_mul
#print axioms VPSP.R7FixedMatrixDeterminantWeightComposition20260919.scaled_composed_weight_eq_product
#print axioms VPSP.R7FixedMatrixDeterminantWeightComposition20260919.composed_weight_eq_of_equal_abs_dets
