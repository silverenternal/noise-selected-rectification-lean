import Research.NoiseSelectedRectification.R7FixedMatrixScaledNormalizerIdentity20260919

/-!
# Moving-scale/centre fixed-matrix phase bridge (R7)

The fixed-matrix physical Gaussian branch law remains exact when precision and
branch centres vary with the cutoff index.  This is a finite-dimensional
bridge atom for moving-head arguments; it does not identify a nonlinear or
x-dependent NSR-S matrix field.
-/

namespace VPSP.R7FixedMatrixMovingScalePhaseBridge20260919

open Filter Topology MeasureTheory Matrix
open VPSP.R7AffineBranchFixedMatrixPhaseBridge
open VPSP.R7FixedMatrixScaledNormalizerIdentity20260919
open VPSP.R7BranchFixedMatrixPolynomialPhaseLeanAtoms

noncomputable section

/-- The exact positive branch ratio at index `n`, allowing arbitrary moving
precision and moving branch centres while keeping both matrices fixed. -/
def movingFixedMatrixPositiveSignRatio {q : ℕ}
    (APlus AMinus : Matrix (Fin q) (Fin q) ℝ)
    (s : ℕ → ℝ) (cPlus cMinus : ℕ → EuclideanSpace ℝ (Fin q)) (n : ℕ) : ℝ :=
  (fixedMatrixPhysicalNormalizer APlus (s n) (cPlus n)) /
    (fixedMatrixPhysicalNormalizer APlus (s n) (cPlus n) +
      fixedMatrixPhysicalNormalizer AMinus (s n) (cMinus n))

/-- The moving-scale ratio is exactly the determinant-weight ratio at every
index, hence no asymptotic argument is needed for this fixed-matrix model. -/
theorem movingFixedMatrixPositiveSignRatio_eq_det_weight
    {q : ℕ} (APlus AMinus : Matrix (Fin q) (Fin q) ℝ)
    (s : ℕ → ℝ) (cPlus cMinus : ℕ → EuclideanSpace ℝ (Fin q))
    (hs : ∀ n, 0 < s n) (hdetPlus : APlus.det ≠ 0)
    (hdetMinus : AMinus.det ≠ 0) (n : ℕ) :
    movingFixedMatrixPositiveSignRatio APlus AMinus s cPlus cMinus n =
      positiveSignMass (inverseDeterminantWeight APlus)
        (inverseDeterminantWeight AMinus) := by
  unfold movingFixedMatrixPositiveSignRatio
  change
    (∫ x : EuclideanSpace ℝ (Fin q), affinePrecisionKernel APlus (s n) (cPlus n) x) /
      ((∫ x : EuclideanSpace ℝ (Fin q), affinePrecisionKernel APlus (s n) (cPlus n) x) +
        ∫ x : EuclideanSpace ℝ (Fin q), affinePrecisionKernel AMinus (s n) (cMinus n) x) = _
  exact affineKernel_positive_branch_mass_ratio_eq_positiveSignMass
    APlus AMinus (hs n) hdetPlus hdetMinus (cPlus n) (cMinus n)

/-- The moving-scale fixed-matrix ratio therefore converges to its exact
 determinant law along any cutoff sequence. -/
theorem tendsto_movingFixedMatrixPositiveSignRatio
    {q : ℕ} (APlus AMinus : Matrix (Fin q) (Fin q) ℝ)
    (s : ℕ → ℝ) (cPlus cMinus : ℕ → EuclideanSpace ℝ (Fin q))
    (hs : ∀ n, 0 < s n) (hdetPlus : APlus.det ≠ 0)
    (hdetMinus : AMinus.det ≠ 0) :
    Tendsto (movingFixedMatrixPositiveSignRatio APlus AMinus s cPlus cMinus)
      atTop (𝓝 (positiveSignMass (inverseDeterminantWeight APlus)
        (inverseDeterminantWeight AMinus))) := by
  have hEq : movingFixedMatrixPositiveSignRatio APlus AMinus s cPlus cMinus =ᶠ[atTop]
      (fun _ : ℕ => positiveSignMass (inverseDeterminantWeight APlus)
        (inverseDeterminantWeight AMinus)) := by
    filter_upwards [] with n
    exact movingFixedMatrixPositiveSignRatio_eq_det_weight
      APlus AMinus s cPlus cMinus hs hdetPlus hdetMinus n
  exact (tendsto_congr' hEq).2 tendsto_const_nhds

/-- With branch-dependent precisions, the exact ratio retains the two common
scale factors.  Thus a determinant-only law requires a common precision (or
an additional scale-balancing hypothesis). -/
theorem fixedMatrixUnequalPrecisionRatio_eq_exact_scale_weights
    {q : ℕ} (APlus AMinus : Matrix (Fin q) (Fin q) ℝ)
    {sPlus sMinus : ℝ} (hsPlus : 0 < sPlus) (hsMinus : 0 < sMinus)
    (hdetPlus : APlus.det ≠ 0) (hdetMinus : AMinus.det ≠ 0)
    (cPlus cMinus : EuclideanSpace ℝ (Fin q)) :
    (fixedMatrixPhysicalNormalizer APlus sPlus cPlus) /
      (fixedMatrixPhysicalNormalizer APlus sPlus cPlus +
        fixedMatrixPhysicalNormalizer AMinus sMinus cMinus) =
      (commonPrecisionNormalizer q sPlus * inverseDeterminantWeight APlus) /
        (commonPrecisionNormalizer q sPlus * inverseDeterminantWeight APlus +
          commonPrecisionNormalizer q sMinus * inverseDeterminantWeight AMinus) := by
  rw [fixedMatrixPhysicalNormalizer_eq_common_scale_det APlus hsPlus hdetPlus cPlus,
    fixedMatrixPhysicalNormalizer_eq_common_scale_det AMinus hsMinus hdetMinus cMinus]

/-- The unequal-precision ratio written as a determinant weight with an
explicit relative precision correction. -/
theorem fixedMatrixUnequalPrecisionRatio_eq_relative_precision_correction
    {q : ℕ} (APlus AMinus : Matrix (Fin q) (Fin q) ℝ)
    {sPlus sMinus : ℝ} (hsPlus : 0 < sPlus) (hsMinus : 0 < sMinus)
    (hdetPlus : APlus.det ≠ 0) (hdetMinus : AMinus.det ≠ 0)
    (cPlus cMinus : EuclideanSpace ℝ (Fin q)) :
    (fixedMatrixPhysicalNormalizer APlus sPlus cPlus) /
      (fixedMatrixPhysicalNormalizer APlus sPlus cPlus +
        fixedMatrixPhysicalNormalizer AMinus sMinus cMinus) =
      inverseDeterminantWeight APlus /
        (inverseDeterminantWeight APlus +
          (commonPrecisionNormalizer q sMinus /
            commonPrecisionNormalizer q sPlus) * inverseDeterminantWeight AMinus) := by
  rw [fixedMatrixUnequalPrecisionRatio_eq_exact_scale_weights APlus AMinus
    hsPlus hsMinus hdetPlus hdetMinus cPlus cMinus]
  have hplus : commonPrecisionNormalizer q sPlus ≠ 0 := by
    unfold commonPrecisionNormalizer
    positivity
  field_simp [hplus]

/-- Under a common precision, the fixed-matrix branch is fair exactly when
the two absolute determinants agree. -/
theorem fixedMatrixCommonPrecisionRatio_eq_half_iff_abs_det_eq
    {q : ℕ} (APlus AMinus : Matrix (Fin q) (Fin q) ℝ) {s : ℝ}
    (hs : 0 < s) (hdetPlus : APlus.det ≠ 0) (hdetMinus : AMinus.det ≠ 0)
    (cPlus cMinus : EuclideanSpace ℝ (Fin q)) :
    (fixedMatrixPhysicalNormalizer APlus s cPlus) /
      (fixedMatrixPhysicalNormalizer APlus s cPlus +
        fixedMatrixPhysicalNormalizer AMinus s cMinus) = (1 / 2 : ℝ) ↔
      |APlus.det| = |AMinus.det| := by
  have hratio :
      (fixedMatrixPhysicalNormalizer APlus s cPlus) /
        (fixedMatrixPhysicalNormalizer APlus s cPlus +
          fixedMatrixPhysicalNormalizer AMinus s cMinus) =
        positiveSignMass (inverseDeterminantWeight APlus)
          (inverseDeterminantWeight AMinus) := by
    unfold fixedMatrixPhysicalNormalizer
    exact affineKernel_positive_branch_mass_ratio_eq_positiveSignMass
      APlus AMinus hs hdetPlus hdetMinus cPlus cMinus
  rw [hratio]
  rw [fair_sign_iff_equal_weights
    (inverseDeterminantWeight_pos APlus hdetPlus)
    (inverseDeterminantWeight_pos AMinus hdetMinus)]
  exact inverseDeterminantWeight_eq_iff_abs_det_eq APlus AMinus

end
end VPSP.R7FixedMatrixMovingScalePhaseBridge20260919

#print axioms VPSP.R7FixedMatrixMovingScalePhaseBridge20260919.movingFixedMatrixPositiveSignRatio_eq_det_weight
#print axioms VPSP.R7FixedMatrixMovingScalePhaseBridge20260919.tendsto_movingFixedMatrixPositiveSignRatio
