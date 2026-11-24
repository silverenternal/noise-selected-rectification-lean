import Research.NoiseSelectedRectification.N1AffinePairSpecificRelativeInteriorCentres20260924
import Research.NoiseSelectedRectification.N1AffineC1LivePositiveMassComposition20260924

/-!
# Retaining one positive affine witness in pair ownership

Least-index ownership can erase an arbitrary positive candidate completely.
There is, however, one literal slot on which no subtraction occurs: the pair
`(0, 0)`, whose `Nat.pair` encoding is zero.  This file records the minimal
handoff required from a future pair-specific atlas producer.  If it puts the
already certified positive aligned cell in that first candidate and the
source-measure family uses the same corrected measure at the same index, then
the owned cell is unchanged and the countable global assembly receives its
required positive component.

The placement hypothesis is intentional.  The current single-cell producer
does not prove that its independently selected centre belongs to row zero of
an arbitrary pre-existing anchored allocation.
-/

namespace VPSP.N1AffinePairOwnedPositiveMassWitness20260924

open Set MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineAlignedFirstCylinderSaturation20260924
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924
open VPSP.N1AffineLiveMeasureCOVSubsetInterface20260924
open VPSP.N1AffineC1LivePositiveMassComposition20260924
open VPSP.N1AffinePairIndexedC1CoverAwareRepartition20260924
open VPSP.N1AffinePairSpecificRelativeInteriorCentres20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- The first pair-owned cell loses nothing: its natural-number encoding is
zero, so the union of earlier candidates is empty. -/
theorem pairOwnedC1Cell_zero_zero
    {X : Type*} (candidate : ℕ × ℕ → Set X) :
    pairOwnedC1Cell candidate (0, 0) = candidate (0, 0) := by
  simp [pairOwnedC1Cell, pairEncodedCandidate,
    VPSP.P2NSRSCountableOwnershipCover.disjointifyCover, Nat.pair]
  rfl

/-- If the first candidate is the registered aligned cell, the concrete owned
cover retains that exact physical cell at the same pair index. -/
theorem PairSpecificAffineC1CandidateAtlas.first_owned_cell_eq
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {target : Set Plane} {LocalCOV : (ℕ × ℕ) → Set Plane → Prop}
    (G : PairSpecificAffineC1CandidateAtlas A hnonescape hne target LocalCOV)
    {q : ℕ} (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    (hfirst : G.candidate (0, 0) = P.cell) :
    G.toOwnedCover.cell (0, 0) = P.cell := by
  change pairOwnedC1Cell G.candidate (0, 0) = P.cell
  rw [pairOwnedC1Cell_zero_zero, hfirst]

/-- A nonempty aligned cell placed in the first candidate forces `(0,0)` to
be a genuine relative-interior pair; it cannot be one of the atlas's inactive
empty slots. -/
theorem PairSpecificAffineC1CandidateAtlas.first_pair_active_of_cell
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {target : Set Plane} {LocalCOV : (ℕ × ℕ) → Set Plane → Prop}
    (G : PairSpecificAffineC1CandidateAtlas A hnonescape hne target LocalCOV)
    {q : ℕ} (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    (hfirst : G.candidate (0, 0) = P.cell) :
    Nonempty (AffinePairRelativeInteriorCentre A hnonescape hne (0, 0)) := by
  by_contra hinactive
  have hempty := G.candidate_empty_of_no_relativeInterior (0, 0) hinactive
  have hcenter : (P.R.A.allocation.anchored.center 0 : Plane) ∈
      G.candidate (0, 0) := by
    rw [hfirst]
    exact AffineAlignedFirstNormalTubeCell.center_mem_cell P
  rw [hempty] at hcenter
  exact hcenter

/-- Same-index positive-mass handoff for the global countable caller.  The
conclusion includes the exact owned-cell identity, active-index certificate,
both registered single-cell mass facts, and the source-family existential
`∃ i, 0 < μ i univ` consumed by global assembly. -/
theorem PairSpecificAffineC1CandidateAtlas.exists_positive_component_of_first_cell
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {target : Set Plane} {LocalCOV : (ℕ × ℕ) → Set Plane → Prop}
    (G : PairSpecificAffineC1CandidateAtlas A hnonescape hne target LocalCOV)
    {q : ℕ} (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ)
    (hsubset : HasAffineAlignedMeasurableSubsetCOV P prior epsilon)
    (mu : (ℕ × ℕ) → Measure Plane)
    (hfirst : G.candidate (0, 0) = P.cell)
    (hmu : mu (0, 0) = affineCorrectedExplicitCellMeasure P prior epsilon) :
    G.toOwnedCover.cell (0, 0) = P.cell ∧
      Nonempty (AffinePairRelativeInteriorCentre A hnonescape hne (0, 0)) ∧
      0 < affineCorrectedExplicitCellMeasure P prior epsilon Set.univ ∧
      0 < affineLiveSelectedCellMeasure P prior epsilon Set.univ ∧
      ∃ i, 0 < mu i Set.univ := by
  have hcorrected :
      0 < affineCorrectedExplicitCellMeasure P prior epsilon Set.univ :=
    affineCorrectedExplicitCellMeasure_univ_pos P prior epsilon
  have hlive : 0 < affineLiveSelectedCellMeasure P prior epsilon Set.univ :=
    affineLiveSelectedCellMeasure_univ_pos_of_subsetCOV
      P prior epsilon hsubset
  refine ⟨PairSpecificAffineC1CandidateAtlas.first_owned_cell_eq G P hfirst,
    PairSpecificAffineC1CandidateAtlas.first_pair_active_of_cell G P hfirst,
    hcorrected, hlive, ?_⟩
  refine ⟨(0, 0), ?_⟩
  rw [hmu]
  exact hcorrected

end
end VPSP.N1AffinePairOwnedPositiveMassWitness20260924

#print axioms VPSP.N1AffinePairOwnedPositiveMassWitness20260924.pairOwnedC1Cell_zero_zero
#print axioms VPSP.N1AffinePairOwnedPositiveMassWitness20260924.PairSpecificAffineC1CandidateAtlas.first_owned_cell_eq
#print axioms VPSP.N1AffinePairOwnedPositiveMassWitness20260924.PairSpecificAffineC1CandidateAtlas.first_pair_active_of_cell
#print axioms VPSP.N1AffinePairOwnedPositiveMassWitness20260924.PairSpecificAffineC1CandidateAtlas.exists_positive_component_of_first_cell
