import Research.NoiseSelectedRectification.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924
import Research.NoiseSelectedRectification.N1AffineCountablePiecewiseMapCOVAssembly20260924
import Research.NoiseSelectedRectification.G1_2AffineCrossIndexedOneTimeImageReassembly20260924

/-!
# Measure-aware a.e.-cover ownership assembly

The relative-interior cores of the affine canonical children need not cover
the zero fibre setwise.  Boundary nullity only gives the correct weaker
statement: they cover it almost everywhere for the source measure under
consideration.  This module records that statement before least-index
ownership and proves the exact measure identity needed by countable COV
assembly afterwards.

The key identity is literal:

`μ.restrict target = Measure.sum (fun p => μ.restrict (owned.cell p))`.

Thus no boundary component is inserted into a local chart and no setwise
cover is falsely asserted.  The existing countable piecewise-map and
normalization theorem can consume the restricted owned measures unchanged.
-/

namespace VPSP.N1AffineAEOwnedCoverAssembly20260924

open Filter Set Topology MeasureTheory
open scoped ENNReal
open VPSP.N1AffinePairIndexedC1CoverAwareRepartition20260924
open VPSP.N1AffinePairSpecificRelativeInteriorCentres20260924
open VPSP.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924
open VPSP.N1AffineCountablePiecewiseMapCOVAssembly20260924
open VPSP.G1_2AffineCrossIndexedOneTimeImageReassembly20260924
open VPSP.G1_2AffineJointCanonicalChildBridge20260924
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelFrozenGramInterface

noncomputable section

/-- A pair-indexed local-COV atlas which covers `target` almost everywhere
for the specified source measure.  Candidate containment is retained
pointwise, so the missing part can only be a null subset of `target`. -/
structure PairIndexedC1AECandidateCover
    (X : Type*) [MeasurableSpace X]
    (μ : Measure X) (target : Set X)
    (LocalCOV : (ℕ × ℕ) → Set X → Prop) where
  candidate : ℕ × ℕ → Set X
  candidate_measurable : ∀ p, MeasurableSet (candidate p)
  candidate_subset_target : ∀ p, candidate p ⊆ target
  ae_target_mem_candidate :
    ∀ᵐ x ∂μ, x ∈ target → x ∈ ⋃ p, candidate p
  candidate_localCOV : ∀ p, LocalCOV p (candidate p)
  localCOV_of_measurable_subset : ∀ p (S : Set X),
    MeasurableSet S → S ⊆ candidate p → LocalCOV p (candidate p) → LocalCOV p S

/-- Owned output of an a.e.-cover atlas.  Unlike the older exact-cover
certificate, this structure states the coverage at the measure level where
boundary nullity is actually available. -/
structure PairIndexedC1AEOwnedCover
    (X : Type*) [MeasurableSpace X]
    (μ : Measure X) (target : Set X)
    (LocalCOV : (ℕ × ℕ) → Set X → Prop) where
  candidate : ℕ × ℕ → Set X
  cell : ℕ × ℕ → Set X
  cell_measurable : ∀ p, MeasurableSet (cell p)
  cell_pairwise_disjoint : Pairwise (Function.onFun Disjoint cell)
  cell_subset_candidate : ∀ p, cell p ⊆ candidate p
  cell_subset_target : ∀ p, cell p ⊆ target
  ae_target_mem_cell : ∀ᵐ x ∂μ, x ∈ target → x ∈ ⋃ p, cell p
  termwise_localCOV : ∀ p, LocalCOV p (cell p)

/-- Least-index ownership preserves an a.e. candidate cover. -/
def PairIndexedC1AECandidateCover.toAEOwnedCover
    {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {target : Set X}
    {LocalCOV : (ℕ × ℕ) → Set X → Prop}
    (C : PairIndexedC1AECandidateCover X μ target LocalCOV) :
    PairIndexedC1AEOwnedCover X μ target LocalCOV where
  candidate := C.candidate
  cell := pairOwnedC1Cell C.candidate
  cell_measurable := measurableSet_pairOwnedC1Cell
    C.candidate C.candidate_measurable
  cell_pairwise_disjoint := pairwiseDisjoint_pairOwnedC1Cell C.candidate
  cell_subset_candidate := pairOwnedC1Cell_subset_candidate C.candidate
  cell_subset_target := fun p =>
    (pairOwnedC1Cell_subset_candidate C.candidate p).trans
      (C.candidate_subset_target p)
  ae_target_mem_cell := by
    filter_upwards [C.ae_target_mem_candidate] with x hx hxtarget
    rw [iUnion_pairOwnedC1Cell C.candidate]
    exact hx hxtarget
  termwise_localCOV := fun p =>
    C.localCOV_of_measurable_subset p (pairOwnedC1Cell C.candidate p)
      (measurableSet_pairOwnedC1Cell C.candidate C.candidate_measurable p)
      (pairOwnedC1Cell_subset_candidate C.candidate p)
      (C.candidate_localCOV p)

/-- The target and the owned-cell union are equal almost everywhere. -/
theorem PairIndexedC1AEOwnedCover.target_ae_eq_iUnion_cell
    {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {target : Set X}
    {LocalCOV : (ℕ × ℕ) → Set X → Prop}
    (C : PairIndexedC1AEOwnedCover X μ target LocalCOV) :
    target =ᵐ[μ] ⋃ p, C.cell p := by
  filter_upwards [C.ae_target_mem_cell] with x hx
  apply propext
  constructor
  · exact hx
  · intro hxcells
    rcases Set.mem_iUnion.mp hxcells with ⟨p, hp⟩
    exact C.cell_subset_target p hp

/-- Measure-level replacement for exact setwise coverage.  It is the exact
source-measure shape expected by countable COV assembly. -/
theorem PairIndexedC1AEOwnedCover.restrict_target_eq_sum_restrict_cell
    {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {target : Set X}
    {LocalCOV : (ℕ × ℕ) → Set X → Prop}
    (C : PairIndexedC1AEOwnedCover X μ target LocalCOV) :
    μ.restrict target = Measure.sum (fun p => μ.restrict (C.cell p)) := by
  calc
    μ.restrict target = μ.restrict (⋃ p, C.cell p) :=
      Measure.restrict_congr_set C.target_ae_eq_iUnion_cell
    _ = Measure.sum (fun p => μ.restrict (C.cell p)) :=
      Measure.restrict_iUnion C.cell_pairwise_disjoint C.cell_measurable

/-- A restricted owned component is supported on its literal owned cell. -/
theorem restrict_ownedCell_compl
    {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {target : Set X}
    {LocalCOV : (ℕ × ℕ) → Set X → Prop}
    (C : PairIndexedC1AEOwnedCover X μ target LocalCOV) (p : ℕ × ℕ) :
    μ.restrict (C.cell p) (C.cell p)ᶜ = 0 := by
  rw [Measure.restrict_apply (C.cell_measurable p).compl]
  simp

/-- Thin handoff to the registered piecewise-map normalized COV package.
The additional first conclusion identifies its summed source measure with
the original measure restricted to the intended target. -/
theorem PairIndexedC1AEOwnedCover.piecewise_normalized_probability_COV_package
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {target : Set X}
    {LocalCOV : (ℕ × ℕ) → Set X → Prop}
    (C : PairIndexedC1AEOwnedCover X μ target LocalCOV)
    (localMap : (ℕ × ℕ) → X → Y) (fallback : X → Y)
    (ν : (ℕ × ℕ) → Measure Y) (targetSupport : (ℕ × ℕ) → Set Y)
    (hlocal : ∀ p, Measurable (localMap p))
    (hfallback : Measurable fallback)
    (hCOV : ∀ p, Measure.map (localMap p) (μ.restrict (C.cell p)) = ν p)
    (htargetSupport : ∀ p, ν p (targetSupport p)ᶜ = 0)
    (htargetDisjoint : Pairwise (Function.onFun Disjoint targetSupport))
    (hpos : ∃ p, 0 < μ.restrict (C.cell p) Set.univ)
    (hfinite : (∑' p, μ.restrict (C.cell p) Set.univ) ≠ ∞) :
    μ.restrict target = Measure.sum (fun p => μ.restrict (C.cell p)) ∧
    (Pairwise fun i j => Measure.MutuallySingular
      (μ.restrict (C.cell i)) (μ.restrict (C.cell j))) ∧
    (Pairwise fun i j => Measure.MutuallySingular (ν i) (ν j)) ∧
    IsProbabilityMeasure
      (VPSP.N1AffineVariableCorrectionNormalizedTransport20260924.affineNormalizeMeasure
        (Measure.sum fun p => μ.restrict (C.cell p))) ∧
    IsProbabilityMeasure
      (VPSP.N1AffineVariableCorrectionNormalizedTransport20260924.affineNormalizeMeasure
        (Measure.sum ν)) ∧
    Measure.map (countablePiecewiseMap C.cell localMap fallback)
        (VPSP.N1AffineVariableCorrectionNormalizedTransport20260924.affineNormalizeMeasure
          (Measure.sum fun p => μ.restrict (C.cell p))) =
      VPSP.N1AffineVariableCorrectionNormalizedTransport20260924.affineNormalizeMeasure
        (Measure.sum ν) := by
  refine ⟨C.restrict_target_eq_sum_restrict_cell, ?_⟩
  exact countable_piecewise_normalized_probability_COV_package
    C.cell localMap fallback (fun p => μ.restrict (C.cell p)) ν targetSupport
    C.cell_measurable C.cell_pairwise_disjoint hlocal hfallback hCOV
    (restrict_ownedCell_compl C) htargetSupport htargetDisjoint hpos hfinite

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- Boundary-null canonical children give an a.e. pair-indexed cover by the
old-row/new-child relative-interior core cross-images.  The anchored row is
chosen from the already proved exact joint-image cover; the child core is
chosen from the boundary-null theorem. -/
theorem ae_mem_iUnion_affineAnchoredCanonicalCoreCrossImage_of_boundary_null
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (μ : Measure Plane)
    (hboundary : ∀ k,
      μ (affineCanonicalBoundaryRemainder hnonescape hne k) = 0) :
    ∀ᵐ x ∂μ, x ∈ affineSheetNSRSSkeleton.zeroFibre →
      x ∈ ⋃ p, affineAnchoredCanonicalCoreCrossImage A hnonescape hne p := by
  have hcore := ae_mem_iUnion_relativeInteriorCore_of_boundary_null
    hnonescape hne μ hboundary
  filter_upwards [hcore] with x hxcore hxzero
  rcases Set.mem_iUnion.mp (hxcore hxzero) with ⟨k, hxk⟩
  have hxjoint : x ∈ ⋃ p, affineJointImage A hnonescape hne p := by
    rw [iUnion_affineJointImage_eq_zeroFibre A hnonescape hne]
    exact hxzero
  rcases Set.mem_iUnion.mp hxjoint with ⟨p, hxp⟩
  have hxrow : x ∈ affineAnchoredSliceImage A p.1 := by
    rw [show affineJointImage A hnonescape hne p =
        affineAnchoredSliceImage A p.1 ∩
          affineCanonicalChild hnonescape hne p.2 by
      exact affineJointCell_image_eq_anchoredImage_inter_canonicalChild
        A hnonescape hne p.1 p.2] at hxp
    exact hxp.1
  exact Set.mem_iUnion.mpr ⟨(p.1, k), ⟨hxrow, hxk⟩⟩

/-- Concrete adapter from boundary-null relative-interior cores to the
measure-aware candidate-cover interface.  Measurability and local COV stay
as explicit geometric inputs, while coverage is discharged by the theorem
above. -/
def affineCoreCrossImageAECandidateCover
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (μ : Measure Plane)
    (LocalCOV : (ℕ × ℕ) → Set Plane → Prop)
    (hboundary : ∀ k,
      μ (affineCanonicalBoundaryRemainder hnonescape hne k) = 0)
    (hcandidate_measurable : ∀ p, MeasurableSet
      (affineAnchoredCanonicalCoreCrossImage A hnonescape hne p))
    (hcandidate_localCOV : ∀ p, LocalCOV p
      (affineAnchoredCanonicalCoreCrossImage A hnonescape hne p))
    (hlocalCOV_of_measurable_subset : ∀ p (S : Set Plane),
      MeasurableSet S →
      S ⊆ affineAnchoredCanonicalCoreCrossImage A hnonescape hne p →
      LocalCOV p (affineAnchoredCanonicalCoreCrossImage A hnonescape hne p) →
      LocalCOV p S) :
    PairIndexedC1AECandidateCover Plane μ
      affineSheetNSRSSkeleton.zeroFibre LocalCOV where
  candidate := affineAnchoredCanonicalCoreCrossImage A hnonescape hne
  candidate_measurable := hcandidate_measurable
  candidate_subset_target := fun _ _ hx => hx.2.2
  ae_target_mem_candidate :=
    ae_mem_iUnion_affineAnchoredCanonicalCoreCrossImage_of_boundary_null
      A hnonescape hne μ hboundary
  candidate_localCOV := hcandidate_localCOV
  localCOV_of_measurable_subset := hlocalCOV_of_measurable_subset

end
end VPSP.N1AffineAEOwnedCoverAssembly20260924

#print axioms VPSP.N1AffineAEOwnedCoverAssembly20260924.PairIndexedC1AECandidateCover.toAEOwnedCover
#print axioms VPSP.N1AffineAEOwnedCoverAssembly20260924.PairIndexedC1AEOwnedCover.restrict_target_eq_sum_restrict_cell
#print axioms VPSP.N1AffineAEOwnedCoverAssembly20260924.PairIndexedC1AEOwnedCover.piecewise_normalized_probability_COV_package
#print axioms VPSP.N1AffineAEOwnedCoverAssembly20260924.ae_mem_iUnion_affineAnchoredCanonicalCoreCrossImage_of_boundary_null
#print axioms VPSP.N1AffineAEOwnedCoverAssembly20260924.affineCoreCrossImageAECandidateCover
