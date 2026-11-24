import Research.NoiseSelectedRectification.G2_2AffineC1CompactSandwichFinalComposition20260924
import Research.NoiseSelectedRectification.G2_2AffineAlignedGaussianSameCrossImage20260924

/-!
# Compact-sandwich affine Gaussian bound retaining the same cross-image

The compact-sandwich construction already produces one C1-refined cell, a
finite selected-inverse determinant bound, and all measurability and
integrability inputs for the aligned Gaussian normal-tube calculation.  This
module feeds those exact producers to the sharper same-cross-image consumer,
retaining the literal weighted `(0,0)` image instead of weakening it to a
whole canonical-child charge.
-/

namespace VPSP.G2_2AffineC1CompactSandwichSameCrossImage20260924

open Set Metric Topology MeasureTheory
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSSourceLocalNormalSectionEstimate
open VPSP.P2NSRSPhysicalBaseIncidence VPSP.P2NSRSCanonicalSliceCharge
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.G1_2AffineCrossIndexedOneTimeImageReassembly20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetCanonicalLabelDimension20260924
open VPSP.G2_2CanonicalEuclideanCoordinateIdentification20260921
open VPSP.G2_2FrozenHaarGaussianDensityMatch20260923
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineAlignedFirstCylinderSaturation20260924
open VPSP.G2_2AffineAlignedPhysicalInverseCOV20260924
open VPSP.G2_2AffineAlignedCoupledEnvelopeMiddleware20260924
open VPSP.G2_2AffineAlignedNormalWindowIntegral20260924
open VPSP.G2_2AffineC1AlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineAlignedLiveDensityDeterminantEnvelope20260924
open VPSP.G2_2AffineC1AlignedIntegrabilityMiddleware20260924
open VPSP.G2_2AffineC1HalfRadiusCompactSandwich20260924
open VPSP.G2_2AffineC1DeterminantGaussianNormalTube20260924
open VPSP.G2_2AffineAlignedLiveProductMeasurable20260924
open VPSP.G2_2AffineC1CompactSandwichFinalComposition20260924
open VPSP.G2_2AffineAlignedGaussianSameCrossImage20260924

noncomputable section

set_option maxHeartbeats 1600000

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- One half-radius compact-sandwich witness has a finite normal constant and
is bounded by the weighted area of its exact `(0,0)` cross-image.  `Q'.P.R.A`,
the anchored centre, physical cell, coefficient, and both indices are
unchanged through the conclusion. -/
theorem AffineC1AlignedFirstNormalTubeCell.exists_compactSandwich_refinement_gaussianPhysical_le_finiteNormalConstant_mul_sameCrossImage
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (Q : AffineC1AlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ Q' : AffineC1AlignedFirstNormalTubeCell q hnonescape,
      ∃ H N : ℝ≥0∞,
        Q'.P.R = Q.P.R ∧
        Q'.P.squareRadius = Q.P.squareRadius / 2 ∧
        Q'.P.cell ⊆ Q.P.cell ∧
        H ≠ ⊤ ∧ N ≠ ⊤ ∧
        (∫⁻ y in Q'.P.cell,
            affineAlignedPhysicalWeight Q'.P prior epsilon y ∂volume) ≤
          N * (Q'.P.R.c 0 * Measure.euclideanHausdorffMeasure 1
            (affineJointImage Q'.P.R.A hnonescape affineSheet_zeroFibre_nonempty
              (0, 0))) := by
  obtain ⟨Q', hR, hradius, hcell, ⟨S⟩⟩ :=
    AffineC1AlignedFirstNormalTubeCell.exists_halfRadius_compactSandwich Q
  obtain ⟨H, hH, hdet⟩ :=
    AffineC1AlignedFirstNormalTubeCell.exists_finite_determinantBound_of_compactSandwich
      Q' S
  let N : ℝ≥0∞ :=
    (affineAlignedLiveEnvelopeConstant Q'.P prior H *
      (alignedEnvelopeBaseScale Q'.P)⁻¹) *
        alignedNormalIntegralConstant Q'.P
  have hN : N ≠ ⊤ :=
    AffineC1AlignedFirstNormalTubeCell.determinantNormalConstant_ne_top
      Q' prior H hH
  have hphysical :=
    AffineC1AlignedFirstNormalTubeCell.integrableOn_physicalGaussianLikelihood
      Q' prior epsilon hepsilon
  have hcoordinate :=
    AffineC1AlignedFirstNormalTubeCell.integrableOn_coordinateGaussianCOV_of_compactContainment
      Q' prior epsilon hepsilon S.K S.isCompact_K S.chartImage_subset_K
        S.K_subset_inverseBall
  have hcoordinateCell :=
    AffineC1AlignedFirstNormalTubeCell.measurableSet_coordinatePreimage Q'
  have hproduct :=
    measurable_frozenHaarPulled_affineAlignedLiveInverseCOVDensity
      Q'.P prior epsilon
  rcases Q'.inverseCOV_window with ⟨hwindow, htarget, hagree, hc1⟩
  have henvelope :=
    affineAligned_liveDensity_productEnvelope_of_determinantBound
      Q'.P prior hepsilon H hdet
  obtain ⟨hnormal, hbase⟩ :=
    affineAligned_liveEnvelope_measurable Q'.P prior H
  refine ⟨Q', H, N, hR, hradius, hcell, hH, hN, ?_⟩
  exact
    AffineAlignedFirstNormalTubeCell.lintegral_gaussianPhysical_le_normalConstant_mul_sameCrossImage
      Q'.P prior
      (ball
        (euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (Q'.P.R.A.allocation.anchored.center 0 : Plane)
          (Q'.P.R.A.allocation.anchored.center 0 : Plane)) Q'.inverseRadius)
      hwindow htarget hagree hc1 epsilon hphysical hcoordinate hcoordinateCell hproduct
      (alignedNormalWindow Q'.P)
      (measurableSet_alignedNormalWindow Q'.P)
      (AffineAlignedFirstNormalTubeCell.cylindricalNormalDomain Q'.P)
      (affineAlignedLiveNormalEnvelope Q'.P prior H)
      (affineAlignedLiveBaseWeight Q'.P)
      henvelope hnormal hbase N
      (lintegral_affineAlignedLiveNormalEnvelope_alignedNormalWindow_le
        Q'.P prior H)
      (affineAlignedBaseWeight_le_retainedCoeff Q'.P)

end
end VPSP.G2_2AffineC1CompactSandwichSameCrossImage20260924

#print axioms VPSP.G2_2AffineC1CompactSandwichSameCrossImage20260924.AffineC1AlignedFirstNormalTubeCell.exists_compactSandwich_refinement_gaussianPhysical_le_finiteNormalConstant_mul_sameCrossImage
