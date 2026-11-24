import Research.NoiseSelectedRectification.P2NSRSPhysicalBaseIncidence
import Research.NoiseSelectedRectification.P2NSRSNearLevelPhysicalAllocation

/-!
# Allocated finite-rectangle intersections

Intersecting a finite Borel rectangle family with the one promoted allocation
does give an exact finite Borel partition of the part of that allocation
covered by the rectangles.  The result is deliberately relative to that
covered region: compact-core rectangles cover their compact cores, but the
current API does not show that they cover an ambient allocated source head.

For a footprint conclusion one further source-containment certificate is
needed per rectangle.  This is stated as an explicit hypothesis because the
Euclidean inverse rectangle and the owned canonical COV source currently
agree only as germs.
-/

namespace VPSP.P2NSRSAllocatedRectangleIntersection

open MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCountableOwnershipCover VPSP.P2NSRSCanonicalCellCover
open VPSP.P2NSRSCanonicalPhysicalRegion VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSPhysicalBaseIncidence

noncomputable section

def nearLevelAllocatedRectanglePiece
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (rectangle : ℕ → Set (NSRSAmbient d)) (n : ℕ) : Set (NSRSAmbient d) :=
  nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne ∩
    disjointifyCover rectangle n

theorem measurableSet_nearLevelAllocatedRectanglePiece
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (rectangle : ℕ → Set (NSRSAmbient d))
    (hrectangle : ∀ n, MeasurableSet (rectangle n)) (n : ℕ) :
    MeasurableSet
      (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n) := by
  exact (measurableSet_nearLevelCanonicalAllocatedRegion
    data hclean howner hnonescape hne).inter
      (measurableSet_disjointifyCover rectangle hrectangle n)

theorem pairwiseDisjoint_nearLevelAllocatedRectanglePiece
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (rectangle : ℕ → Set (NSRSAmbient d)) :
    Pairwise (Function.onFun Disjoint
      (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle)) := by
  intro i j hij
  refine Set.disjoint_left.2 ?_
  intro z hzi hzj
  exact (pairwiseDisjoint_disjointifyCover rectangle hij).le_bot ⟨hzi.2, hzj.2⟩

/-- Exact, rather than merely a.e., reassembly of the allocation restricted
to a finite rectangle family. -/
theorem finite_restricted_nearLevelAllocation_refines_to_rectangles
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (rectangle : ℕ → Set (NSRSAmbient d)) (N : ℕ)
    (hrectangle : ∀ n, MeasurableSet (rectangle n))
    (hfinite : ∀ n, N ≤ n → rectangle n = ∅) :
    (∀ n, MeasurableSet
      (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n)) ∧
    Pairwise (Function.onFun Disjoint
      (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle)) ∧
    (∀ n, nearLevelAllocatedRectanglePiece
      data hclean howner hnonescape hne rectangle n ⊆ rectangle n) ∧
    (∀ n, N ≤ n → nearLevelAllocatedRectanglePiece
      data hclean howner hnonescape hne rectangle n = ∅) ∧
    (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne ∩ ⋃ n, rectangle n) =
      ⋃ n ∈ (Finset.range N : Set ℕ),
        nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n := by
  refine ⟨fun n => measurableSet_nearLevelAllocatedRectanglePiece
    data hclean howner hnonescape hne rectangle hrectangle n,
    pairwiseDisjoint_nearLevelAllocatedRectanglePiece
      data hclean howner hnonescape hne rectangle,
    fun n z hz => hz.2.1, ?_, ?_⟩
  · intro n hn
    apply Set.eq_empty_iff_forall_notMem.2
    intro z hz
    have hrect : z ∈ rectangle n := hz.2.1
    rw [hfinite n hn] at hrect
    exact hrect
  · apply Set.Subset.antisymm
    · intro z hz
      have hzcover : z ∈ ⋃ n, disjointifyCover rectangle n := by
        rw [iUnion_disjointifyCover_eq]
        exact hz.2
      rcases Set.mem_iUnion.1 hzcover with ⟨n, hn⟩
      have hnlt : n < N := by
        by_contra hnot
        have hNn : N ≤ n := Nat.le_of_not_gt hnot
        have hrect : z ∈ rectangle n := hn.1
        rw [hfinite n hNn] at hrect
        exact hrect
      refine Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨Finset.mem_range.mpr hnlt, ?_⟩⟩
      exact ⟨hz.1, hn⟩
    · intro z hz
      rcases Set.mem_iUnion.1 hz with ⟨n, hn⟩
      rcases Set.mem_iUnion.1 hn with ⟨_, hn⟩
      exact ⟨hn.1, Set.mem_iUnion.2 ⟨n, hn.2.1⟩⟩

/-- The literal target-fibre bases inherit the same finite exact reassembly.
This is only a set identity; converting the individual bases to frozen-chart
footprints still requires a source-containment certificate for each piece. -/
theorem canonicalOwnedPhysicalBase_finite_restricted_nearLevelAllocation_eq_union
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (rectangle : ℕ → Set (NSRSAmbient d)) (N : ℕ)
    (hrectangle : ∀ n, MeasurableSet (rectangle n))
    (hfinite : ∀ n, N ≤ n → rectangle n = ∅) :
    canonicalOwnedPhysicalBase data
      (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne ∩ ⋃ n, rectangle n) =
      ⋃ n ∈ (Finset.range N : Set ℕ), canonicalOwnedPhysicalBase data
        (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n) := by
  have hpartition := (finite_restricted_nearLevelAllocation_refines_to_rectangles
    data hclean howner hnonescape hne rectangle N hrectangle hfinite).2.2.2.2
  ext z
  constructor
  · intro hz
    have hzpieces : z ∈ ⋃ n ∈ (Finset.range N : Set ℕ),
        nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n := by
      rw [← hpartition]
      exact hz.1
    rcases Set.mem_iUnion.1 hzpieces with ⟨n, hzpieces⟩
    rcases Set.mem_iUnion.1 hzpieces with ⟨hn, hzpiece⟩
    exact Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨hn, ⟨hzpiece, hz.2⟩⟩⟩
  · intro hz
    rcases Set.mem_iUnion.1 hz with ⟨n, hz⟩
    rcases Set.mem_iUnion.1 hz with ⟨hn, hz⟩
    refine ⟨?_, hz.2⟩
    rw [hpartition]
    exact Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨hn, hz.1⟩⟩

/-- The intersection piece has a Borel physical base.  If its rectangle is
contained in one named owned COV source, its frozen tangent footprint is also
Borel and has the exact physical-base witness supplied by the canonical COV
interface. -/
theorem measurableSet_base_and_footprint_nearLevelAllocatedRectanglePiece
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (rectangle : ℕ → Set (NSRSAmbient d))
    (hrectangle : ∀ n, MeasurableSet (rectangle n))
    (alpha : ι) (x : data.stratum alpha) (r c : ℝ)
    (hcertificate : IsCanonicalOwnedCOVCell data hclean alpha x r c)
    (n : ℕ) (hsource : rectangle n ⊆ localCOVCellSource (x : NSRSAmbient d) r) :
    MeasurableSet (canonicalOwnedPhysicalBase data
      (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n)) ∧
    MeasurableSet (canonicalOwnedBaseFootprint data hclean (x : NSRSAmbient d)
      (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n)) := by
  have hpiece := measurableSet_nearLevelAllocatedRectanglePiece
    data hclean howner hnonescape hne rectangle hrectangle n
  have hsub : nearLevelAllocatedRectanglePiece
      data hclean howner hnonescape hne rectangle n ⊆
      localCOVCellSource (x : NSRSAmbient d) r := by
    intro z hz
    exact hsource hz.2.1
  exact ⟨measurableSet_canonicalOwnedPhysicalBase data hclean hpiece,
    measurableSet_canonicalOwnedBaseFootprint data hclean howner alpha x r c
      hcertificate hpiece hsub⟩

end
end VPSP.P2NSRSAllocatedRectangleIntersection

#print axioms VPSP.P2NSRSAllocatedRectangleIntersection.finite_restricted_nearLevelAllocation_refines_to_rectangles
#print axioms VPSP.P2NSRSAllocatedRectangleIntersection.canonicalOwnedPhysicalBase_finite_restricted_nearLevelAllocation_eq_union
#print axioms VPSP.P2NSRSAllocatedRectangleIntersection.measurableSet_base_and_footprint_nearLevelAllocatedRectanglePiece
