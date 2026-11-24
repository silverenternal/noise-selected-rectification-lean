import Research.NoiseSelectedRectification.G1_2CanonicalAllocationOwnerIncidence20260918
import Research.NoiseSelectedRectification.P2NSRSAllocatedRectangleIntersection

/-!
# Owner refinement of a rectangle piece

The canonical allocation has a literal owner stratum at each allocation-cell
index.  Intersecting with an independent rectangle family preserves that
owner decomposition after restriction to the target fibre.  This is the
strongest bridge available without an allocated-to-chart image witness: it
refines one rectangle piece into countably many measurable owner strata, but
does not identify any of them with an actual slice image.
-/

namespace VPSP.G1_2RectangleOwnerIncidenceRefinement20260918

open Set
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.P2NSRSAllocatedRectangleIntersection
open VPSP.G1_2CanonicalAllocationOwnerIncidence20260918

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- The `k`-th owner stratum inside rectangle `i`, before taking the literal
target-fibre restriction. -/
def rectangleOwnerIncidenceCell
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (rectangle : ℕ → Set (NSRSAmbient d)) (i k : ℕ) : Set (NSRSAmbient d) :=
  nearLevelOwnerIncidenceCell data hclean howner hnonescape hne k ∩
    disjointifyCover rectangle i

theorem measurableSet_rectangleOwnerIncidenceCell
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (rectangle : ℕ → Set (NSRSAmbient d))
    (hrectangle : ∀ i, MeasurableSet (rectangle i)) (i k : ℕ) :
    MeasurableSet (rectangleOwnerIncidenceCell data hclean howner hnonescape hne
      rectangle i k) := by
  unfold rectangleOwnerIncidenceCell
  exact (measurableSet_nearLevelOwnerIncidenceCell data hclean howner
    hnonescape hne k).inter (measurableSet_disjointifyCover rectangle hrectangle i)

theorem rectangleOwnerIncidenceCell_subset_owner_stratum
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (rectangle : ℕ → Set (NSRSAmbient d)) (i k : ℕ) :
    rectangleOwnerIncidenceCell data hclean howner hnonescape hne rectangle i k ⊆
      data.stratum (nearLevelAllocationOwnerLabel data hclean howner hnonescape hne k) := by
  intro z hz
  exact hz.1.2

theorem pairwiseDisjoint_rectangleOwnerIncidenceCell_in_owner_index
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (rectangle : ℕ → Set (NSRSAmbient d)) (i : ℕ) :
    Pairwise (Function.onFun Disjoint
      (rectangleOwnerIncidenceCell data hclean howner hnonescape hne rectangle i)) := by
  intro k l hkl
  unfold rectangleOwnerIncidenceCell
  exact (pairwiseDisjoint_nearLevelOwnerIncidenceCell data hclean howner
    hnonescape hne hkl).mono inter_subset_left inter_subset_left

/-- Exact decomposition of a rectangle piece after target-fibre restriction
into the measurable owner incidences of the canonical allocation. -/
theorem allocatedRectanglePiece_inter_zeroFibre_eq_iUnion_rectangleOwnerIncidenceCell
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (rectangle : ℕ → Set (NSRSAmbient d)) (i : ℕ) :
    nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i ∩
        data.zeroFibre =
      ⋃ k, rectangleOwnerIncidenceCell data hclean howner hnonescape hne rectangle i k := by
  ext z
  constructor
  · rintro ⟨⟨hzregion, hzrect⟩, hzero⟩
    rcases Set.mem_iUnion.1 hzregion with ⟨k, halloc⟩
    refine Set.mem_iUnion.2 ⟨k, ?_⟩
    rw [rectangleOwnerIncidenceCell]
    rw [nearLevelOwnerIncidenceCell_eq_zeroFibre_restriction
      data hclean howner hnonescape hne k]
    exact ⟨⟨halloc, hzero⟩, hzrect⟩
  · intro hz
    rcases Set.mem_iUnion.1 hz with ⟨k, hk⟩
    rw [rectangleOwnerIncidenceCell] at hk
    rw [nearLevelOwnerIncidenceCell_eq_zeroFibre_restriction
      data hclean howner hnonescape hne k] at hk
    exact ⟨⟨Set.mem_iUnion.2 ⟨k, hk.1.1⟩, hk.2⟩, hk.1.2⟩

end
end VPSP.G1_2RectangleOwnerIncidenceRefinement20260918

#print axioms VPSP.G1_2RectangleOwnerIncidenceRefinement20260918.allocatedRectanglePiece_inter_zeroFibre_eq_iUnion_rectangleOwnerIncidenceCell
