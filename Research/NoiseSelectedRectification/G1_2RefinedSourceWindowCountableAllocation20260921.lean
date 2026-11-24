import Research.NoiseSelectedRectification.G1_2RefinedSourceWindowCover20260921

/-!
# Countable disjoint allocation of supplied refined source/window neighbourhoods

This is the global topological layer of the G1-2 refined-cover route.  It
starts only with an *explicitly supplied* open refined neighbourhood at each
literal zero-fibre point.  Lindelöf selects countably many centres and the
standard least-index construction disjointifies their ambient sets.

It does not derive the supplied neighbourhoods from NSR-S data, construct a
source/window theorem, assert a slice image, or attach a measure/area formula.
Each allocated cell is merely retained as a subset of its selected refined
neighbourhood, so a future local theorem may be restricted to it.
-/

namespace VPSP.G1_2RefinedSourceWindowCountableAllocation20260921

open Filter Metric Set Topology
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCountableOwnershipCover
open VPSP.G1_2RefinedSourceWindowCover20260921

noncomputable section

/-- Given an ambient open refined neighbourhood at every literal zero-fibre
point, there is one natural-number-indexed, Borel, pairwise-disjoint ambient
allocation covering the zero fibre.  The conclusion deliberately records the
containment in the selected parent neighbourhood instead of claiming any
local geometric property is inherited automatically. -/
theorem exists_enumerated_disjoint_refinedSourceWindow_cover_zeroFibre
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (commonWindow : data.zeroFibre → Set (NSRSAmbient d))
    (hopen : ∀ x, IsOpen (commonWindow x))
    (hmem : ∀ x, (x : NSRSAmbient d) ∈ commonWindow x)
    (hne : data.zeroFibre.Nonempty) :
    ∃ centers : ℕ → data.zeroFibre,
      let U : ℕ → Set (NSRSAmbient d) := fun n =>
        refinedSourceWindowNeighborhood data hclean howner commonWindow (centers n)
      (∀ n, IsOpen (U n)) ∧
      (∀ n, MeasurableSet (disjointifyCover U n)) ∧
      Pairwise (Function.onFun Disjoint (disjointifyCover U)) ∧
      data.zeroFibre ⊆ ⋃ n, disjointifyCover U n ∧
      (∀ n, disjointifyCover U n ⊆ U n) := by
  rcases exists_countable_refinedSourceWindow_cover_zeroFibre
    data hclean howner commonWindow hopen hmem with ⟨C, hC, hcover⟩
  have hCne : C.Nonempty := by
    rcases hne with ⟨z, hz⟩
    rcases Set.mem_iUnion.1 (hcover hz) with ⟨x, hx⟩
    rcases Set.mem_iUnion.1 hx with ⟨hxC, _⟩
    exact ⟨x, hxC⟩
  rcases hC.exists_surjective hCne with ⟨f, hsurj⟩
  let centers : ℕ → data.zeroFibre := fun n => (f n : data.zeroFibre)
  let U : ℕ → Set (NSRSAmbient d) := fun n =>
    refinedSourceWindowNeighborhood data hclean howner commonWindow (centers n)
  refine ⟨centers, ?_, ?_, pairwiseDisjoint_disjointifyCover U, ?_, ?_⟩
  · intro n
    exact (refinedSourceWindowNeighborhood_isOpen_mem data hclean howner
      commonWindow hopen hmem (centers n)).1
  · intro n
    apply measurableSet_disjointifyCover
    intro k
    exact (refinedSourceWindowNeighborhood_isOpen_mem data hclean howner
      commonWindow hopen hmem (centers k)).1.measurableSet
  · intro z hz
    rcases Set.mem_iUnion.1 (hcover hz) with ⟨x, hx⟩
    rcases Set.mem_iUnion.1 hx with ⟨hxC, hzx⟩
    obtain ⟨n, hn⟩ := hsurj ⟨x, hxC⟩
    have hcenter : centers n = x := by
      simpa only [centers] using congrArg Subtype.val hn
    have hU : z ∈ U n := by simpa [U, hcenter] using hzx
    rw [iUnion_disjointifyCover_eq]
    exact Set.mem_iUnion.2 ⟨n, hU⟩
  · intro n z hz
    exact hz.1

end
end VPSP.G1_2RefinedSourceWindowCountableAllocation20260921

#print axioms VPSP.G1_2RefinedSourceWindowCountableAllocation20260921.exists_enumerated_disjoint_refinedSourceWindow_cover_zeroFibre
