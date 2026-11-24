import Research.NoiseSelectedRectification.N1AffineCountableCorePhysicalTubeCover20260924
import Research.NoiseSelectedRectification.N1AffineAllChildOwnedRestrictionCOV20260924

/-!
# Literal bridge from pair tubes to corrected physical cells

The pair-specific core construction carries an all-child tube `P`, while the
corrected measure is exposed through the child-independent COV view.  This
module records the literal set identification and the resulting support and
restriction facts.  It does not assert that an entire tube is contained in
the relative-interior core; that stronger geometric statement remains an
independent caller premise.
-/
namespace VPSP.N1AffinePairCoreCorrectedCellBridge20260926

open Set MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1AffineSetwiseRelativeInteriorCoreCoverObstruction20260924
open VPSP.N1AffineCountableCorePhysicalTubeCover20260924
open VPSP.N1AffineAllChildLiveMeasureCOV20260924
open VPSP.N1AffineAllChildOwnedRestrictionCOV20260924
open VPSP.P2NSRSGaussianPriorCompatibility

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- The physical set stored by a pair tube is definitionally the physical
square of its child-independent corrected-measure COV view. -/
theorem pairTube_cell_eq_correctedCOVCell
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {p : ℕ × ℕ} {q : ℕ}
    (P : AffinePairAlignedNormalTubeCell A hnonescape hne p q) :
    affinePairAlignedNormalTubeCell P =
      (affinePairAlignedNormalTubeCellToCOVData P).cell := by
  rfl

/-- The corrected physical measure of a pair tube is concentrated on that
same literal pair cell. -/
theorem pairTube_correctedMeasure_ae_mem_cell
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
    (epsilon : ℝ) :
    ∀ᵐ z ∂((affinePairAlignedNormalTubeCellToCOVData P).correctedExplicitCellMeasure
      prior epsilon), z ∈ affinePairAlignedNormalTubeCell P := by
  rw [pairTube_cell_eq_correctedCOVCell P]
  exact correctedExplicitCellMeasure_ae_mem_cell
    (affinePairAlignedNormalTubeCellToCOVData P) prior epsilon

/-- Any measurable subset of a pair tube can be inserted as the literal
physical restriction in the corrected measure without changing it. -/
theorem pairTube_restrict_correctedPhysicalSubset_eq_preimage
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
    (epsilon : ℝ) (T : Set (affinePairAlignedNormalTubeCellToCOVData P).SelectedProductSpace) :
    ((affinePairAlignedNormalTubeCellToCOVData P).correctedExplicitCellMeasure
      prior epsilon).restrict
        ((affinePairAlignedNormalTubeCellToCOVData P).physicalSubset T) =
      ((affinePairAlignedNormalTubeCellToCOVData P).correctedExplicitCellMeasure
        prior epsilon).restrict
        ((affinePairAlignedNormalTubeCellToCOVData P).physicalToSelected ⁻¹' T) := by
  exact restrict_corrected_physicalSubset_eq_preimage
    (affinePairAlignedNormalTubeCellToCOVData P) prior epsilon T

end
end VPSP.N1AffinePairCoreCorrectedCellBridge20260926

#print axioms VPSP.N1AffinePairCoreCorrectedCellBridge20260926.pairTube_cell_eq_correctedCOVCell
#print axioms VPSP.N1AffinePairCoreCorrectedCellBridge20260926.pairTube_correctedMeasure_ae_mem_cell
#print axioms VPSP.N1AffinePairCoreCorrectedCellBridge20260926.pairTube_restrict_correctedPhysicalSubset_eq_preimage
