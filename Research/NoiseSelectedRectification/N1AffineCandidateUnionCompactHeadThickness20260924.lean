import Research.NoiseSelectedRectification.N1AffineC1LiveFullPhysicalNumeratorBridge20260924
import Research.NoiseSelectedRectification.N1AffineHorizontalGaussianTransport20260924
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Compact-head thickness inside the literal refined candidate union

This module records the exact topological consequence available from the
existing open refined candidates.  A compact set literally contained in their
union has both a finite candidate subcover and a uniform positive ambient
thickening inside the same union.

The containment hypothesis is essential: the safe relative-interior cores
cover the affine zero fibre only almost everywhere and may omit allocation
boundary points.
-/

namespace VPSP.N1AffineCandidateUnionCompactHeadThickness20260924

open Set Metric Topology MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1AffineC1LiveTripleOwnedGlobalInstantiation20260924
open VPSP.N1AffineC1LiveFullPhysicalNumeratorBridge20260924
open VPSP.N1AffineHorizontalGaussianTransport20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane
abbrev PairIndex := ℕ × ℕ

/-- The literal refined candidate union is open, not merely measurable. -/
theorem isOpen_affineC1LivePhysicalCandidateUnion
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    IsOpen (affineC1LivePhysicalCandidateUnion
      (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon) := by
  apply isOpen_iUnion
  intro i
  exact isOpen_affineC1LiveCoreTubeTripleCandidate
    (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon
    (decodeAffineC1LiveCoreTubePair i)

/-- Compactness extracts finitely many literal refined candidates. -/
theorem exists_finite_refinedCandidate_subcover
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    {head : Set Plane} (hcompact : IsCompact head)
    (hhead : head ⊆ affineC1LivePhysicalCandidateUnion
      (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon) :
    ∃ finiteHead : Finset PairIndex,
      head ⊆ ⋃ i ∈ finiteHead,
        affineC1LiveCoreTubePairCandidate
          (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon i := by
  apply hcompact.elim_finite_subcover
  · intro i
    exact isOpen_affineC1LiveCoreTubeTripleCandidate
      (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon
      (decodeAffineC1LiveCoreTubePair i)
  · simpa only [affineC1LivePhysicalCandidateUnion] using hhead

/-- The finite-cover consequence upgrades to one positive ambient thickness
around the entire compact head. -/
theorem exists_compactHead_thickening_subset_candidateUnion
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    {head : Set Plane} (hcompact : IsCompact head)
    (hhead : head ⊆ affineC1LivePhysicalCandidateUnion
      (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon) :
    ∃ delta : ℝ, 0 < delta ∧
      thickening delta head ⊆ affineC1LivePhysicalCandidateUnion
        (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon :=
  hcompact.exists_thickening_subset_open
    (isOpen_affineC1LivePhysicalCandidateUnion prior hepsilon) hhead

/-- Equivalent ball-tube form: the union contains an ambient two-dimensional
ball of one common radius at every point of the compact head. -/
theorem exists_compactHead_uniform_ball_subset_candidateUnion
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    {head : Set Plane} (hcompact : IsCompact head)
    (hhead : head ⊆ affineC1LivePhysicalCandidateUnion
      (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ z ∈ head,
      ball z delta ⊆ affineC1LivePhysicalCandidateUnion
        (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon := by
  obtain ⟨delta, hdelta, htube⟩ :=
    exists_compactHead_thickening_subset_candidateUnion
      prior hepsilon hcompact hhead
  exact ⟨delta, hdelta, fun z hz => (ball_subset_thickening hz delta).trans htube⟩

/-- The standard bounded zero-fibre tangent head used by the specialization is
compact.  Its containment in the candidate union must be proved separately. -/
theorem isCompact_affineZeroFibreTangentHead (R : ℝ) :
    IsCompact (affineSheetHorizontalParam '' Set.Icc (-R) R) :=
  isCompact_Icc.image affineSheetHorizontalParam_isometry.continuous

end
end VPSP.N1AffineCandidateUnionCompactHeadThickness20260924

#print axioms VPSP.N1AffineCandidateUnionCompactHeadThickness20260924.exists_finite_refinedCandidate_subcover
#print axioms VPSP.N1AffineCandidateUnionCompactHeadThickness20260924.exists_compactHead_thickening_subset_candidateUnion
#print axioms VPSP.N1AffineCandidateUnionCompactHeadThickness20260924.exists_compactHead_uniform_ball_subset_candidateUnion
