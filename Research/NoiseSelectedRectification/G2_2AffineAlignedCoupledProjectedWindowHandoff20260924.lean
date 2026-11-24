import Research.NoiseSelectedRectification.G2_2AffineAlignedCoupledEnvelopeMiddleware20260924
import Research.NoiseSelectedRectification.G2_2AffineAlignedNormalWindowIntegral20260924

/-!
# Coupled envelope on the literal aligned projected normal window

This one-way handoff identifies the scalar affine Gaussian envelope with the
intrinsic centred envelope at the exact aligned zero-fibre centre.  It then
transfers the independently proved constant-rescaling bound to the exact
normal projection used by the cylinder.
-/

namespace VPSP.G2_2AffineAlignedCoupledProjectedWindowHandoff20260924

open Set MeasureTheory Metric
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSSourceLocalNormalSectionEstimate
open VPSP.P2NSRSCanonicalCellCover
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineAlignedFirstCylinderSaturation20260924
open VPSP.G2_2AffineCoupledNormalEnvelope20260923
open VPSP.G2_2AffineAlignedCoupledEnvelopeMiddleware20260924
open VPSP.P2NSRSPositiveWitnessOwnership

noncomputable section

set_option maxHeartbeats 1200000

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane
abbrev Line := VPSP.G2_2AffineSheetSkeleton20260923.Line

/-- The normal centre of the cylinder projection is zero at the exact
zero-fibre anchor stored by `P`. -/
theorem affineAlignedNormalCenter_eq_zero
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    VPSP.G2_2AffineAlignedNormalWindowIntegral20260924.affineAlignedNormalCenter P = 0 := by
  unfold VPSP.G2_2AffineAlignedNormalWindowIntegral20260924.affineAlignedNormalCenter
  have hxres := (P.R.A.allocation.anchored.center 0).property
  change affineSheetNSRSSkeleton.residual
    (P.R.A.allocation.anchored.center 0 : Plane) = 0 at hxres
  have hforward : affineSheetNSRSSkeleton.forward
      (P.R.A.allocation.anchored.center 0 : Plane) = 0 := by
    change affineSheetNSRSSkeleton.forward
      (P.R.A.allocation.anchored.center 0 : Plane) -
        affineSheetNSRSSkeleton.target = 0 at hxres
    rw [sub_eq_zero] at hxres
    have htarget : affineSheetNSRSSkeleton.target = 0 := by
      change scalarToLine 0 = 0
      ext i
      fin_cases i
      simp [scalarToLine]
    exact hxres.trans htarget
  rw [hforward, map_zero]

/-- The Euclidean norm on the one-dimensional affine codomain is the absolute
value of its literal scalar coordinate. -/
theorem norm_line_eq_abs_lineToScalar (y : Line) :
    ‖y‖ = |lineToScalar y| := by
  unfold lineToScalar
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_one, Real.norm_eq_abs]
  rw [sq_abs, Real.sqrt_sq_eq_abs]
  rfl

/-- The scalar Gaussian from square completion is exactly the intrinsic
centred Gaussian on the dependent normal subtype. -/
theorem affineNormalEnvelope_eq_intrinsicAligned
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    (a : SourceNormal affineSheetNSRSSkeleton
      (P.R.A.allocation.anchored.center 0 : Plane)) :
    affineNormalEnvelope (lineToScalar (a : Line)) =
      VPSP.G2_2AffineAlignedNormalWindowIntegral20260924.affineAlignedNormalEnvelope P a := by
  unfold affineNormalEnvelope
  unfold VPSP.G2_2AffineAlignedNormalWindowIntegral20260924.affineAlignedNormalEnvelope
  rw [affineAlignedNormalCenter_eq_zero P, sub_zero]
  rw [show ‖a‖ = |lineToScalar (a : Line)| by
    exact norm_line_eq_abs_lineToScalar (a : Line)]
  rw [sq_abs]

/-- The complete coupled middleware envelope is the reciprocal retained scale
times the intrinsic envelope on the exact same normal subtype. -/
theorem affineAlignedNormalEnvelope_eq_scaleInv_mul_intrinsic
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    (a : SourceNormal affineSheetNSRSSkeleton
      (P.R.A.allocation.anchored.center 0 : Plane)) :
    affineAlignedNormalEnvelope P a =
      (alignedEnvelopeBaseScale P)⁻¹ *
        VPSP.G2_2AffineAlignedNormalWindowIntegral20260924.affineAlignedNormalEnvelope P a := by
  unfold affineAlignedNormalEnvelope
  rw [affineNormalEnvelope_eq_intrinsicAligned P a]

/-- The finite projected-window constant for the scaled coupled envelope. -/
def affineAlignedProjectedCoupledNormalConstant
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) : ℝ≥0∞ :=
  (alignedEnvelopeBaseScale P)⁻¹ *
    VPSP.G2_2AffineAlignedNormalWindowIntegral20260924.alignedNormalIntegralConstant P

/-- Exact handoff: the coupled middleware envelope has a finite bound on the
literal projection-defined normal window consumed by the cylinder theorem. -/
theorem lintegral_affineAlignedNormalEnvelope_alignedNormalWindow_le
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    (∫⁻ a in alignedNormalWindow P,
      affineAlignedNormalEnvelope P a ∂volume) ≤
        affineAlignedProjectedCoupledNormalConstant P := by
  simp_rw [affineAlignedNormalEnvelope_eq_scaleInv_mul_intrinsic P]
  exact VPSP.G2_2AffineAlignedNormalWindowIntegral20260924.lintegral_const_mul_affineAlignedNormalEnvelope_alignedNormalWindow_le
    P (alignedEnvelopeBaseScale P)⁻¹

theorem affineAlignedProjectedCoupledNormalConstant_ne_top
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    affineAlignedProjectedCoupledNormalConstant P ≠ ⊤ := by
  unfold affineAlignedProjectedCoupledNormalConstant
  apply ENNReal.mul_ne_top
  · exact ENNReal.inv_ne_top.mpr (alignedEnvelopeBaseScale_pos P).ne'
  · exact (VPSP.G2_2AffineAlignedNormalWindowIntegral20260924.alignedNormalIntegralConstant_lt_top P).ne

end
end VPSP.G2_2AffineAlignedCoupledProjectedWindowHandoff20260924

#print axioms VPSP.G2_2AffineAlignedCoupledProjectedWindowHandoff20260924.affineAlignedNormalCenter_eq_zero
#print axioms VPSP.G2_2AffineAlignedCoupledProjectedWindowHandoff20260924.affineAlignedNormalEnvelope_eq_scaleInv_mul_intrinsic
#print axioms VPSP.G2_2AffineAlignedCoupledProjectedWindowHandoff20260924.lintegral_affineAlignedNormalEnvelope_alignedNormalWindow_le
#print axioms VPSP.G2_2AffineAlignedCoupledProjectedWindowHandoff20260924.affineAlignedProjectedCoupledNormalConstant_ne_top
