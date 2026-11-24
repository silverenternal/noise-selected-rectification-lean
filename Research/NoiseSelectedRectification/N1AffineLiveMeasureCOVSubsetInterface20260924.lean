import Research.NoiseSelectedRectification.N1AffineVariableCorrectionNormalizedTransport20260924

/-!
# Measurable-subset interface for the affine live measure COV

The existing aligned inverse-COV theorem identifies only the total mass of
one physical cell and one selected product cell.  This module states the
smallest extensional strengthening: equality on the preimage of every
measurable selected subset.  It proves that this family is exactly equivalent
to the missing measure pushforward, and then closes normalized transport.
-/

namespace VPSP.N1AffineLiveMeasureCOVSubsetInterface20260924

open Set MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- The minimal measurable-set family missing from the current total-mass
inverse-COV theorem.  All objects are the literal corrected/live measures and
selected map already fixed by the preceding module. -/
def HasAffineAlignedMeasurableSubsetCOV
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) : Prop :=
  ∀ S : Set (AffineAlignedSelectedProductSpace P), MeasurableSet S →
    affineCorrectedExplicitCellMeasure P prior epsilon
        (affineAlignedPhysicalToSelectedProduct P ⁻¹' S) =
      affineLiveSelectedCellMeasure P prior epsilon S

/-- Equality on every measurable selected subset is exactly the missing
measure-level COV. -/
theorem hasAffineAlignedMeasurableSubsetCOV_iff_map_eq
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ)
    (hmapMeasurable : Measurable (affineAlignedPhysicalToSelectedProduct P)) :
    HasAffineAlignedMeasurableSubsetCOV P prior epsilon ↔
      Measure.map (affineAlignedPhysicalToSelectedProduct P)
          (affineCorrectedExplicitCellMeasure P prior epsilon) =
        affineLiveSelectedCellMeasure P prior epsilon := by
  constructor
  · intro hsubset
    ext S hS
    rw [Measure.map_apply hmapMeasurable hS]
    exact hsubset S hS
  · intro hmeasure S hS
    rw [← hmeasure, Measure.map_apply hmapMeasurable hS]

/-- The measurable-subset family closes the already registered normalized
transport theorem without changing any map, cell, density, or normalizer. -/
theorem map_affineNormalize_correctedExplicit_eq_normalized_liveSelected_of_subsetCOV
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ)
    (hmapMeasurable : Measurable (affineAlignedPhysicalToSelectedProduct P))
    (hsubset : HasAffineAlignedMeasurableSubsetCOV P prior epsilon) :
    Measure.map (affineAlignedPhysicalToSelectedProduct P)
        (affineNormalizeMeasure
          (affineCorrectedExplicitCellMeasure P prior epsilon)) =
      affineNormalizeMeasure (affineLiveSelectedCellMeasure P prior epsilon) := by
  apply map_affineNormalize_correctedExplicit_eq_normalized_liveSelected
    P prior epsilon hmapMeasurable
  exact (hasAffineAlignedMeasurableSubsetCOV_iff_map_eq
    P prior epsilon hmapMeasurable).mp hsubset

/-- The existing whole-cell equality is only the `univ` member of the
measurable-subset family. -/
theorem HasAffineAlignedMeasurableSubsetCOV.total_mass
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {P : AffineAlignedFirstNormalTubeCell q hnonescape}
    {priorMeasure : Measure Plane}
    {prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure}
    {epsilon : ℝ}
    (hsubset : HasAffineAlignedMeasurableSubsetCOV P prior epsilon) :
    affineCorrectedExplicitCellMeasure P prior epsilon Set.univ =
      affineLiveSelectedCellMeasure P prior epsilon Set.univ := by
  simpa using hsubset Set.univ MeasurableSet.univ

end
end VPSP.N1AffineLiveMeasureCOVSubsetInterface20260924

#print axioms VPSP.N1AffineLiveMeasureCOVSubsetInterface20260924.hasAffineAlignedMeasurableSubsetCOV_iff_map_eq
#print axioms VPSP.N1AffineLiveMeasureCOVSubsetInterface20260924.map_affineNormalize_correctedExplicit_eq_normalized_liveSelected_of_subsetCOV
#print axioms VPSP.N1AffineLiveMeasureCOVSubsetInterface20260924.HasAffineAlignedMeasurableSubsetCOV.total_mass
