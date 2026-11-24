import Research.NoiseSelectedRectification.N1AffinePairC1ExactLiveCOVClosure20260924
import Research.NoiseSelectedRectification.N1AffineAllChildLiveMeasureCOV20260924
import Research.NoiseSelectedRectification.N1AffineLiveMeasureCOVSubsetInterface20260924
import Research.NoiseSelectedRectification.N1AffinePhysicalToSelectedProductMeasurability20260924

/-!
# Lossless subset-COV wrapper for pair-specific literal cells

The pair-specific C1 closure returns equality of the pushforward measure on a
literal child-independent COV view.  This file exposes that equality through
the existing measurable-subset predicate, without changing the map, cell,
density, or normalizer.  The result intentionally targets
`HasAffineAllChildMeasurableSubsetCOV`: a pair cell carries an external child
certificate and does not itself have the label-zero `AffineAlignedFirstNormalTubeCell`
certificate required by `HasAffineAlignedMeasurableSubsetCOV`.
-/

namespace VPSP.N1AffinePairC1SubsetCOVWrapper20260926

open Set MeasureTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.G2_2AffineSheetSkeleton20260923
abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.N1AffineSetwiseRelativeInteriorCoreCoverObstruction20260924
open VPSP.N1AffineAllChildLiveMeasureCOV20260924
open VPSP.N1AffineLiveMeasureCOVSubsetInterface20260924
open VPSP.N1AffinePhysicalToSelectedProductMeasurability20260924
open VPSP.N1AffinePairC1ExactLiveCOVClosure20260924
open VPSP.N1AffinePairSpecificRelativeInteriorCentres20260924
open VPSP.P2NSRSGaussianPriorCompatibility

noncomputable section

/-- The exact pair-C1 refinement closure yields measurable-subset COV on
its unchanged child-independent literal view. -/
theorem exists_affinePair_refinement_allChildMeasurableSubsetCOV
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {p : ℕ × ℕ} {q : ℕ}
    (P : AffinePairAlignedNormalTubeCell A hnonescape hne p q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ Q : AffinePairAlignedNormalTubeCell A hnonescape hne p q,
      Q.R = P.R ∧ Q.squareRadius ≤ P.squareRadius ∧
      (affinePairAlignedNormalTubeCellToCOVData Q).cell ⊆
        (affinePairAlignedNormalTubeCellToCOVData P).cell ∧
      HasAffineAllChildMeasurableSubsetCOV
        (affinePairAlignedNormalTubeCellToCOVData Q) prior epsilon := by
  obtain ⟨Q, hR, hrad, hcell, hCOV⟩ :=
    exists_affinePair_refinement_exact_live_measureCOV P prior epsilon hepsilon
  refine ⟨Q, hR, hrad, hcell, ?_⟩
  exact (hasAffineAllChildMeasurableSubsetCOV_iff_map_eq
    (affinePairAlignedNormalTubeCellToCOVData Q) prior epsilon).mpr hCOV.1

end
end VPSP.N1AffinePairC1SubsetCOVWrapper20260926

#print axioms VPSP.N1AffinePairC1SubsetCOVWrapper20260926.exists_affinePair_refinement_allChildMeasurableSubsetCOV

namespace VPSP.N1AffinePairC1SubsetCOVWrapper20260926

open Set MeasureTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.N1AffineSetwiseRelativeInteriorCoreCoverObstruction20260924
open VPSP.N1AffineAllChildLiveMeasureCOV20260924
open VPSP.N1AffineLiveMeasureCOVSubsetInterface20260924
open VPSP.N1AffinePhysicalToSelectedProductMeasurability20260924
open VPSP.N1AffinePairC1ExactLiveCOVClosure20260924
open VPSP.N1AffinePairSpecificRelativeInteriorCentres20260924
open VPSP.P2NSRSGaussianPriorCompatibility

/-- Label-zero specialization: when the external pair child is literally
`0`, the pair cell can be repackaged as the old first-cell type without
changing its COV data. -/
theorem exists_affinePair_refinement_alignedMeasurableSubsetCOV_of_child_zero
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {p : ℕ × ℕ} {q : ℕ}
    (hp : p.2 = 0)
    (P : AffinePairAlignedNormalTubeCell A hnonescape hne p q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ Q : AffineAlignedFirstNormalTubeCell q hnonescape,
      Q.R = P.R ∧ Q.squareRadius ≤ P.squareRadius ∧
      Q.cell ⊆ (affinePairAlignedNormalTubeCellToCOVData P).cell ∧
      HasAffineAlignedMeasurableSubsetCOV Q prior epsilon := by
  obtain ⟨Qp, hR, hrad, hcell, hCOV⟩ :=
    exists_affinePair_refinement_exact_live_measureCOV P prior epsilon hepsilon
  let Q : AffineAlignedFirstNormalTubeCell q hnonescape := {
    R := Qp.R
    covRadius := Qp.covRadius
    covShift := Qp.covShift
    squareRadius := Qp.squareRadius
    window := Qp.window
    areaCertificate := by
      simpa [hp] using Qp.areaCertificate }
  have hmap :
      Measure.map (AffineAlignedNormalTubeCOVData.physicalToSelected
        (affineAlignedFirstNormalTubeCellToCOVData Q))
        ((affineAlignedFirstNormalTubeCellToCOVData Q).correctedExplicitCellMeasure
          prior epsilon) =
      (affineAlignedFirstNormalTubeCellToCOVData Q).liveSelectedCellMeasure prior epsilon := by
    exact hCOV.1
  refine ⟨Q, hR, hrad, ?_, ?_⟩
  · exact hcell
  · exact (hasAffineAlignedMeasurableSubsetCOV_iff_map_eq Q prior epsilon
      (measurable_affineAlignedPhysicalToSelectedProduct Q)).mpr hmap

end VPSP.N1AffinePairC1SubsetCOVWrapper20260926

#print axioms VPSP.N1AffinePairC1SubsetCOVWrapper20260926.exists_affinePair_refinement_alignedMeasurableSubsetCOV_of_child_zero
