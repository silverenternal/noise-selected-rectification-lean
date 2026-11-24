import Research.NoiseSelectedRectification.G2_2AffineCanonicalFirstChildNeighborhood20260924
import Research.NoiseSelectedRectification.G2_2AffineCertifiedNormalTubeChargeClosure20260924

/-!
# Aligned first canonical normal-tube cell

This module packages the label-zero selected square produced at the literal
first affine canonical child with exactly the local-COV and same-cross-image
certificates consumed by the certified normal-tube charge theorem.
-/

namespace VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924

open Filter Set Topology MeasureTheory Metric
open scoped ENNReal BigOperators
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSCanonicalCellCover VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSPhysicalBaseIncidence
open VPSP.P2NSRSSourceLocalNormalSectionEstimate
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalSliceCharge VPSP.P2NSRSClosedGridTaylor
open VPSP.P2NSRSCylindricalNormalDomain VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G1_2AffineJointCanonicalChildBridge20260924
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineContinuousJointRefinementInterface20260924
open VPSP.G2_2AffineCommonWindowRetainedAllocation20260924
open VPSP.G2_2AffineRetainedRadiusAreaCertificate20260924
open VPSP.G2_2AffineSelectedSquareAreaBallShrink20260924
open VPSP.G2_2AffineSelectedSquareRawFrozenCOV20260924
open VPSP.G2_2AffineSameCrossImageAreaCertificate20260924
open VPSP.G2_2AffineCanonicalFirstChildNeighborhood20260924
open VPSP.G2_2AffineCertifiedNormalTubeChargeClosure20260924
open VPSP.G2_2AffineSelectedGlobalCoordinateRectangle20260924
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineSheetCanonicalLabelDimension20260924
open VPSP.G2_2FrozenHaarGaussianDensityMatch20260923
open VPSP.G2_2FrozenHaarCoupledNormalTube20260923

noncomputable section

set_option maxHeartbeats 800000

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- The exact retained label-zero square, equipped simultaneously with the
local-COV payload and the same-`(0,0)` canonical-child area certificate. -/
structure AffineAlignedFirstNormalTubeCell
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership) where
  R : AffineCommonWindowRetainedAllocation q
  covRadius : ℝ
  covShift : ℝ
  squareRadius : ℝ
  window : AffineSelectedSquareCommonCertifiedWindow R.A 0
    (R.commonInverseWindow 0)
    (Classical.choice (exists_affineAnchoredCertifiedAreaWindow R.A 0))
    covRadius covShift squareRadius
  areaCertificate : AffineSameCrossImageAreaCertificate R.A hnonescape
    affineSheet_zeroFibre_nonempty
    (affineSquareAmbientPullback
      (affineSheetGlobalProductCoordinate
        (R.A.allocation.anchored.center 0 : Plane)) squareRadius) 0 0

/-- The physical square stored in an aligned first normal-tube cell. -/
abbrev AffineAlignedFirstNormalTubeCell.cell
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) : Set Plane :=
  affineSquareAmbientPullback
    (affineSheetGlobalProductCoordinate
      (P.R.A.allocation.anchored.center 0 : Plane)) P.squareRadius

/-- The prescribed-centre producer supplies the complete aligned package. -/
theorem exists_affineAlignedFirstNormalTubeCell
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership) :
    Nonempty (AffineAlignedFirstNormalTubeCell q hnonescape) := by
  obtain ⟨R, r, c, δ, H, C⟩ :=
    exists_aligned_labelZero_firstCanonicalChild_areaCertificate q hnonescape
  exact ⟨⟨R, r, c, δ, H, C⟩⟩

/-- The stored square is measurable as the preimage of an open rectangle
under the literal global affine coordinate. -/
theorem AffineAlignedFirstNormalTubeCell.cell_measurable
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    MeasurableSet P.cell := by
  exact measurableSet_affineSquareAmbientPullback _ _

/-- The stored square lies in the source of its stored local COV certificate.
This is a literal projection from the selected-window criterion. -/
theorem AffineAlignedFirstNormalTubeCell.cell_subset_localSource
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    P.cell ⊆ localCOVCellSource
      (affineAnchoredStratumCenter P.R.A 0 : Plane) P.covRadius := by
  exact P.window.criterion.square_subset_local

/-- The aligned package closes the base-charge side of the frozen-Haar
normal-tube estimate on its exact physical square and canonical child zero.
Only the genuinely normal/physical hypotheses remain explicit. -/
theorem AffineAlignedFirstNormalTubeCell.lintegral_cell_le_normalConstant_mul_sliceCharge
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    (physicalWeight rho : Plane → ℝ≥0∞)
    (hCOV :
      ∫⁻ y in P.cell, physicalWeight y ∂volume =
        ∫⁻ p in canonicalOwnedCoordinateSubcell affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          (affineAnchoredStratumCenter P.R.A 0 : Plane) P.cell,
          frozenHaarPulledProductDensity
            (euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward
              (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
              (affineAnchoredStratumCenter P.R.A 0 : Plane)) rho p ∂
            ((volume : Measure (SourceNormal affineSheetNSRSSkeleton
              (affineAnchoredStratumCenter P.R.A 0 : Plane))).prod volume))
    (normalWindow : Set (SourceNormal affineSheetNSRSSkeleton
      (affineAnchoredStratumCenter P.R.A 0 : Plane)))
    (hwindow : MeasurableSet normalWindow)
    (hcylinder : IsCylindricalNormalDomain affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (affineAnchoredStratumCenter P.R.A 0 : Plane) P.cell normalWindow)
    (normalEnvelope : SourceNormal affineSheetNSRSSkeleton
      (affineAnchoredStratumCenter P.R.A 0 : Plane) → ℝ≥0∞)
    (baseWeight : SourceTangent affineSheetNSRSSkeleton
      (affineAnchoredStratumCenter P.R.A 0 : Plane) → ℝ≥0∞)
    (henvelope : ∀ p ∈ normalWindow ×ˢ
      canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (affineAnchoredStratumCenter P.R.A 0 : Plane) P.cell,
      frozenHaarPulledProductDensity
        (euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (affineAnchoredStratumCenter P.R.A 0 : Plane)) rho p ≤
        normalEnvelope p.1 * baseWeight p.2)
    (hnormal : Measurable normalEnvelope) (hbase : Measurable baseWeight)
    (normalConstant : ℝ≥0∞)
    (hnormal_bound : ∫⁻ a in normalWindow, normalEnvelope a ∂volume ≤ normalConstant)
    (hweight : ∀ t ∈ affineBaseFootprint P.R.A P.cell 0,
      baseWeight t ≤ P.R.c 0) :
    ∫⁻ y in P.cell, physicalWeight y ∂volume ≤ normalConstant *
      sliceCharge q affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape
        affineSheet_zeroFibre_nonempty affineSheetStratumDim 0 := by
  exact lintegral_cell_le_normalConstant_mul_sameCanonical_sliceCharge_of_areaCertificate
    q P.R.A P.R.c P.R.floor_lower hnonescape affineSheet_zeroFibre_nonempty
    0 0 P.covRadius P.covShift P.window.criterion.canonical
    P.cell_measurable P.cell_subset_localSource physicalWeight rho hCOV
    normalWindow hwindow hcylinder normalEnvelope baseWeight henvelope
    hnormal hbase normalConstant hnormal_bound hweight P.areaCertificate

end
end VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924

#print axioms VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924.exists_affineAlignedFirstNormalTubeCell
#print axioms VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924.AffineAlignedFirstNormalTubeCell.lintegral_cell_le_normalConstant_mul_sliceCharge
