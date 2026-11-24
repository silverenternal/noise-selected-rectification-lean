import Research.NoiseSelectedRectification.N1AffineC1LiveFullPhysicalNumeratorBridge20260924
import Research.NoiseSelectedRectification.P2NSRSNearLevelFrozenGramInterface

/-!
# Exact producer boundary for promoted-region coverage by refined tubes

An active refined candidate retains containment in its own local COV source.
Its same-child area certificate concerns the canonical base footprint and its
zero-slice image; it does not identify the whole two-dimensional tube with a
promoted near-level allocation cell.

The structure below records the minimal missing pointwise producer: for each
point of each promoted allocated cell, it returns an index of a literal
refined candidate containing that point.  The final theorem proves that the
existence of precisely this producer is equivalent to the desired containment
of the promoted near-level region in the refined candidate union.
-/

namespace VPSP.N1AffineC1LiveNearLevelCandidateContainmentBoundary20260924

open Set MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924
open VPSP.N1AffineCountableC1LiveCoreTubeCover20260924
open VPSP.N1AffineC1LiveTripleOwnedGlobalInstantiation20260924
open VPSP.N1AffineC1LiveFullPhysicalNumeratorBridge20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane
abbrev PairIndex := ℕ × ℕ

/-- Every active refined candidate is confined to the local COV source stored
by that same refined tube.  This is the strongest whole-cell localization
field retained by the current construction. -/
theorem active_affineC1LiveCoreTubePairCandidate_subset_localCOVCellSource
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (p : ℕ × ℕ)
    (hp : (affineAnchoredCanonicalCoreCrossImage A hnonescape hne p).Nonempty)
    (n : ℕ) :
    let P := (affinePairCountableExactLiveTubeCover p prior hepsilon hp).tube n
    affineC1LiveCoreTubePairCandidate (A := A) (hnonescape := hnonescape)
        (hne := hne) prior hepsilon
        (encodeAffineC1LiveCoreTubeTriple (p, n)) ⊆
      localCOVCellSource (P.R.A.allocation.anchored.center 0 : Plane) P.covRadius := by
  dsimp only
  rw [affineC1LiveCoreTubePairCandidate_encode]
  simp only [affineC1LiveCoreTubeTripleCandidate, dif_pos hp]
  exact
    ((affinePairCountableExactLiveTubeCover p prior hepsilon hp).tube n).window.criterion.square_subset_local

/-- Minimal additional data needed to cover the promoted two-dimensional
allocation by the already fixed refined candidates. -/
structure AffineC1LiveNearLevelCandidateProducer
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) where
  candidateIndex : ∀ n,
    nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n → PairIndex
  point_mem_candidate : ∀ n z,
    (z : Plane) ∈ affineC1LiveCoreTubePairCandidate
      (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon
      (candidateIndex n z)

/-- A pointwise producer immediately gives the required promoted-region
containment, with no appeal to a zero-fibre or Hausdorff cover. -/
theorem AffineC1LiveNearLevelCandidateProducer.region_subset_candidateUnion
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {priorMeasure : Measure Plane}
    {prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure}
    {epsilon : ℝ} {hepsilon : 0 < epsilon}
    (P : AffineC1LiveNearLevelCandidateProducer
      A hnonescape hne prior hepsilon) :
    nearLevelCanonicalAllocatedRegion affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne ⊆
      affineC1LivePhysicalCandidateUnion
        (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon := by
  intro z hz
  rcases Set.mem_iUnion.mp hz with ⟨n, hzn⟩
  let zn : nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n := ⟨z, hzn⟩
  exact Set.mem_iUnion.mpr ⟨P.candidateIndex n zn, P.point_mem_candidate n zn⟩

/-- The pointwise producer is exact rather than merely sufficient: by
classical choice it exists if and only if the desired global containment
already holds.  This identifies the precise new construction required from a
future geometry argument. -/
theorem nonempty_affineC1LiveNearLevelCandidateProducer_iff_region_subset
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Nonempty (AffineC1LiveNearLevelCandidateProducer
        A hnonescape hne prior hepsilon) ↔
      nearLevelCanonicalAllocatedRegion affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne ⊆
        affineC1LivePhysicalCandidateUnion
          (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon := by
  constructor
  · rintro ⟨P⟩
    exact P.region_subset_candidateUnion
  · intro hcontain
    classical
    have hwitness : ∀ (n : ℕ)
        (z : nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n),
        ∃ i : PairIndex, (z : Plane) ∈ affineC1LiveCoreTubePairCandidate
          (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon i := by
      intro n z
      have hzregion : (z : Plane) ∈ nearLevelCanonicalAllocatedRegion
          affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne :=
        Set.mem_iUnion.mpr ⟨n, z.property⟩
      exact Set.mem_iUnion.mp (hcontain hzregion)
    exact ⟨{
      candidateIndex := fun n z => Classical.choose (hwitness n z)
      point_mem_candidate := fun n z => Classical.choose_spec (hwitness n z) }⟩

end
end VPSP.N1AffineC1LiveNearLevelCandidateContainmentBoundary20260924

#print axioms VPSP.N1AffineC1LiveNearLevelCandidateContainmentBoundary20260924.active_affineC1LiveCoreTubePairCandidate_subset_localCOVCellSource
#print axioms VPSP.N1AffineC1LiveNearLevelCandidateContainmentBoundary20260924.AffineC1LiveNearLevelCandidateProducer.region_subset_candidateUnion
#print axioms VPSP.N1AffineC1LiveNearLevelCandidateContainmentBoundary20260924.nonempty_affineC1LiveNearLevelCandidateProducer_iff_region_subset
