import Research.NoiseSelectedRectification.R7AffineBranchFixedMatrixPhaseBridge

/-!
# Exact fixed-matrix scaled physical normalizer identity (R7)

For a fixed invertible normal matrix `A`, the physical Gaussian fibre mass at
precision `s` has the exact finite-scale determinant law.  Multiplying by the
natural scale `(sqrt s)^q` removes the precision dependence.  This is an
auxiliary fixed-matrix result: it does not identify an x-dependent matrix field
or the nonlinear NSR-S normalizer.
-/

namespace VPSP.R7FixedMatrixScaledNormalizerIdentity20260919

open MeasureTheory Matrix
open VPSP.R7AffineBranchFixedMatrixPhaseBridge

noncomputable section

/-- The unnormalised physical fixed-matrix fibre mass. -/
def fixedMatrixPhysicalNormalizer {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℝ) (s : ℝ)
    (c : EuclideanSpace ℝ (Fin q)) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin q), affinePrecisionKernel A s c x

/-- Exact finite-scale formula for the physical fixed-matrix normalizer. -/
theorem fixedMatrixPhysicalNormalizer_eq_common_scale_det
    {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) {s : ℝ}
    (hs : 0 < s) (hdet : A.det ≠ 0)
    (c : EuclideanSpace ℝ (Fin q)) :
    fixedMatrixPhysicalNormalizer A s c =
      commonPrecisionNormalizer q s * inverseDeterminantWeight A := by
  unfold fixedMatrixPhysicalNormalizer
  exact integral_affinePrecisionKernel_eq_commonNormalizer_mul_inverseDeterminantWeight
    A hs hdet c

/-- The precision-scaled normalizer is exactly independent of the finite
precision parameter.  This is the matrix analogue of the scalar physical
scale cancellation used in the R7 moving-root calculation. -/
theorem scaled_fixedMatrixPhysicalNormalizer_eq_det_weight
    {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) {s : ℝ}
    (hs : 0 < s) (hdet : A.det ≠ 0)
    (c : EuclideanSpace ℝ (Fin q)) :
    (Real.sqrt s) ^ q * fixedMatrixPhysicalNormalizer A s c =
      (2 * Real.pi) ^ ((q : ℝ) / 2) * inverseDeterminantWeight A := by
  rw [fixedMatrixPhysicalNormalizer_eq_common_scale_det A hs hdet c]
  unfold commonPrecisionNormalizer
  have hsqrt : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hs)
  field_simp [hsqrt]

/-- Expanded determinant form of the same exact scale identity. -/
theorem scaled_fixedMatrixPhysicalNormalizer_eq_inv_abs_det
    {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) {s : ℝ}
    (hs : 0 < s) (hdet : A.det ≠ 0)
    (c : EuclideanSpace ℝ (Fin q)) :
    (Real.sqrt s) ^ q * fixedMatrixPhysicalNormalizer A s c =
      (2 * Real.pi) ^ ((q : ℝ) / 2) / |A.det| := by
  rw [scaled_fixedMatrixPhysicalNormalizer_eq_det_weight A hs hdet c]
  rfl

end
end VPSP.R7FixedMatrixScaledNormalizerIdentity20260919

#print axioms VPSP.R7FixedMatrixScaledNormalizerIdentity20260919.scaled_fixedMatrixPhysicalNormalizer_eq_det_weight
#print axioms VPSP.R7FixedMatrixScaledNormalizerIdentity20260919.scaled_fixedMatrixPhysicalNormalizer_eq_inv_abs_det
