import Research.NoiseSelectedRectification.N1AffineGaussianTailIntrinsicConstraint20260924

/-!
# Explicit Gaussian lower bounds for the affine intrinsic charge

The normalized cylinder theorem says that the exact standard-Gaussian window
mass is at most `C_R * intrinsic / pi`.  Since `pi` is finite and nonzero, this
first gives the denominator-free inequality

`pi * GaussianMass([-R,R]) <= C_R * intrinsic`.

For `R > 0`, the literal normal-window constant `C_R = ofReal (2*R)` is also
finite and nonzero, so it can be divided out.  At `R = 1` this produces an
explicit strictly positive lower certificate for every affine zero-fibre
intrinsic charge.
-/

namespace VPSP.N1AffineExplicitGaussianIntrinsicLowerBound20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCountableOwnershipCover VPSP.P2NSRSIntrinsicGqBudget
open VPSP.P2NSRSCanonicalSliceCharge
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetCanonicalLabelDimension20260924
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.N1AffineUniformNormalConstant20260924
open VPSP.N1AffineExplicitFirstCoordinateGaussianMarginal20260924
open VPSP.N1AffineNormalizedIntrinsicCylinderBudget20260924
open VPSP.N1AffineGaussianTailIntrinsicConstraint20260924

noncomputable section

/-- Denominator-free form of the exact Gaussian cylinder constraint.  This
form only cancels `pi`; it is valid also at radius zero. -/
theorem pi_mul_lintegral_standardGaussian_Icc_le_constant_mul_intrinsic
    (qIntrinsic : ℕ)
    (qPhysical : affineSheetPlaneStratum ()) (R : ℝ) (hR : 0 ≤ R)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    ENNReal.ofReal Real.pi *
        (∫⁻ a in Set.Icc (-R) R,
          affineFirstCoordinateGaussianDensity a ∂volume) ≤
      affineUniformNormalDeterminantConstant R *
        intrinsicMeasure qIntrinsic affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility affineSheetStratumDim
          affineSheetNSRSSkeleton.zeroFibre := by
  have hpi0 : ENNReal.ofReal Real.pi ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr Real.pi_pos)
  have h := lintegral_standardGaussian_Icc_le_intrinsic
    qIntrinsic qPhysical R hR A hnonescape hne
  have hmul := (ENNReal.le_div_iff_mul_le
    (Or.inl hpi0) (Or.inl ENNReal.ofReal_ne_top)).mp h
  simpa only [mul_comm] using hmul

/-- For every positive radius, division by the same finite positive literal
window constant yields an explicit intrinsic lower bound. -/
theorem gaussian_Icc_lowerBound_le_intrinsic
    (qIntrinsic : ℕ)
    (qPhysical : affineSheetPlaneStratum ()) (R : ℝ) (hR : 0 < R)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    (ENNReal.ofReal Real.pi *
        (∫⁻ a in Set.Icc (-R) R,
          affineFirstCoordinateGaussianDensity a ∂volume)) /
        affineUniformNormalDeterminantConstant R ≤
      intrinsicMeasure qIntrinsic affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility affineSheetStratumDim
        affineSheetNSRSSkeleton.zeroFibre := by
  have hC0 : affineUniformNormalDeterminantConstant R ≠ 0 := by
    unfold affineUniformNormalDeterminantConstant
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) hR))
  have hCtop : affineUniformNormalDeterminantConstant R ≠ ∞ :=
    (affineUniformNormalDeterminantConstant_lt_top R).ne
  apply (ENNReal.div_le_iff hC0 hCtop).2
  simpa only [mul_comm] using
    (pi_mul_lintegral_standardGaussian_Icc_le_constant_mul_intrinsic
      qIntrinsic qPhysical R hR.le A hnonescape hne)

/-- The explicit unit-window lower-bound scalar. -/
def affineUnitGaussianIntrinsicLowerBound : ℝ≥0∞ :=
  (ENNReal.ofReal Real.pi *
      (∫⁻ a in Set.Icc (-(1 : ℝ)) 1,
        affineFirstCoordinateGaussianDensity a ∂volume)) /
    affineUniformNormalDeterminantConstant 1

theorem affineUnitGaussianIntrinsicLowerBound_pos :
    0 < affineUnitGaussianIntrinsicLowerBound := by
  unfold affineUnitGaussianIntrinsicLowerBound
  apply ENNReal.div_pos
  · exact (ENNReal.mul_pos
      (ne_of_gt (ENNReal.ofReal_pos.mpr Real.pi_pos))
      (ne_of_gt (by
        simpa only [affineUniformNormalWindow] using
          lintegral_affineFirstCoordinateGaussianDensity_unitWindow_pos))).ne'
  · exact (affineUniformNormalDeterminantConstant_lt_top 1).ne

/-- The unit-window certificate is an explicit nonzero lower bound for the
same zero-fibre intrinsic measure at every intrinsic scale. -/
theorem affineUnitGaussianIntrinsicLowerBound_le_intrinsic
    (qIntrinsic : ℕ)
    (qPhysical : affineSheetPlaneStratum ())
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    affineUnitGaussianIntrinsicLowerBound ≤
      intrinsicMeasure qIntrinsic affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility affineSheetStratumDim
        affineSheetNSRSSkeleton.zeroFibre := by
  exact gaussian_Icc_lowerBound_le_intrinsic
    qIntrinsic qPhysical 1 (by norm_num) A hnonescape hne

/-- Packaged nontriviality certificate: the displayed scalar is strictly
positive and is below the literal intrinsic zero-fibre charge. -/
theorem affineUnitGaussianIntrinsicLowerBound_certificate
    (qIntrinsic : ℕ)
    (qPhysical : affineSheetPlaneStratum ())
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    0 < affineUnitGaussianIntrinsicLowerBound ∧
      affineUnitGaussianIntrinsicLowerBound ≤
        intrinsicMeasure qIntrinsic affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility affineSheetStratumDim
          affineSheetNSRSSkeleton.zeroFibre :=
  ⟨affineUnitGaussianIntrinsicLowerBound_pos,
    affineUnitGaussianIntrinsicLowerBound_le_intrinsic
      qIntrinsic qPhysical A hnonescape hne⟩

end
end VPSP.N1AffineExplicitGaussianIntrinsicLowerBound20260924

#print axioms VPSP.N1AffineExplicitGaussianIntrinsicLowerBound20260924.pi_mul_lintegral_standardGaussian_Icc_le_constant_mul_intrinsic
#print axioms VPSP.N1AffineExplicitGaussianIntrinsicLowerBound20260924.gaussian_Icc_lowerBound_le_intrinsic
#print axioms VPSP.N1AffineExplicitGaussianIntrinsicLowerBound20260924.affineUnitGaussianIntrinsicLowerBound_certificate
