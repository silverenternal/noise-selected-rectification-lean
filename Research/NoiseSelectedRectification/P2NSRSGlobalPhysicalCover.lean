import Research.NoiseSelectedRectification.P2NSRSCanonicalPhysicalRegion
import Mathlib.Topology.Compactness.Lindelof

/-!
# One global countable canonical cover of the NSR-S zero fibre

N1 already obtains canonical owned COV sources and a countable cover *within*
each literal stratum.  For posterior reassembly, numerator and denominator
must instead start from one cover of the whole zero fibre.  This file derives
that cover directly from the same canonical sources: each fibre point chooses
one literal owner solely through the given disjoint decomposition, and
Lindelöf then extracts a countable subcover.

This is a cover, not yet a disjoint tube allocation and not a coarea formula.
In particular, no normal mass, posterior tail, or summable atlas is added as
a structure field or postulate.
-/

namespace VPSP.P2NSRSGlobalPhysicalCover

open Filter Set Topology
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalCellCover
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCountableOwnershipCover

noncomputable section

/-- Choose the existing literal stratum owner of a point of the exact zero
fibre.  The choice is made from the skeleton's fibre decomposition; no owner
map is carried by NSR-S data. -/
noncomputable def chosenStratumOfZeroFibre
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (x : data.zeroFibre) : ι :=
  Classical.choose (by
    have hforward : data.forward (x : NSRSAmbient d) = data.target :=
      sub_eq_zero.mp x.property
    have hx : (x : NSRSAmbient d) ∈ {z | data.forward z = data.target} := hforward
    rw [data.fibre_eq_iUnion] at hx
    exact Set.mem_iUnion.1 hx)

theorem mem_chosenStratumOfZeroFibre
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (x : data.zeroFibre) :
    (x : NSRSAmbient d) ∈ data.stratum (chosenStratumOfZeroFibre data x) :=
  Classical.choose_spec (by
    have hforward : data.forward (x : NSRSAmbient d) = data.target :=
      sub_eq_zero.mp x.property
    have hx : (x : NSRSAmbient d) ∈ {z | data.forward z = data.target} := hforward
    rw [data.fibre_eq_iUnion] at hx
    exact Set.mem_iUnion.1 hx)

/-- The canonical source attached to a zero-fibre point after choosing its
literal owner from the disjoint fibre decomposition. -/
noncomputable def zeroFibreCanonicalSource
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (x : data.zeroFibre) : Set (NSRSAmbient d) :=
  canonicalOwnedCellSource data hclean howner (chosenStratumOfZeroFibre data x)
    ⟨x, mem_chosenStratumOfZeroFibre data x⟩

theorem zeroFibreCanonicalSource_isOpen
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (x : data.zeroFibre) :
    IsOpen (zeroFibreCanonicalSource data hclean howner x) :=
  canonicalOwnedCellSource_isOpen data hclean howner
    (chosenStratumOfZeroFibre data x) ⟨x, mem_chosenStratumOfZeroFibre data x⟩

theorem mem_zeroFibreCanonicalSource
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (x : data.zeroFibre) :
    (x : NSRSAmbient d) ∈ zeroFibreCanonicalSource data hclean howner x :=
  mem_canonicalOwnedCellSource data hclean howner
    (chosenStratumOfZeroFibre data x) ⟨x, mem_chosenStratumOfZeroFibre data x⟩

theorem zeroFibreCanonicalSource_recognizes_chosen_stratum
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (x : data.zeroFibre) {z : NSRSAmbient d}
    (hz : z ∈ zeroFibreCanonicalSource data hclean howner x) :
    data.forward z = data.target ↔ z ∈ data.stratum (chosenStratumOfZeroFibre data x) :=
  canonicalOwnedCellSource_recognizes_stratum data hclean howner
    (chosenStratumOfZeroFibre data x) ⟨x, mem_chosenStratumOfZeroFibre data x⟩ hz

/-- Lindelöf derives one countable canonical source cover of the complete
zero fibre.  Both posterior evidence and bounded observables must later use
this same cover; a separate numerator cover would lose that common geometry.
-/
theorem exists_countable_global_canonical_physical_cover
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data) :
    ∃ C : Set data.zeroFibre, C.Countable ∧
      data.zeroFibre ⊆ ⋃ x ∈ C, zeroFibreCanonicalSource data hclean howner x := by
  apply (HereditarilyLindelofSpace.isLindelof data.zeroFibre).elim_countable_subcover
  · intro x
    exact zeroFibreCanonicalSource_isOpen data hclean howner x
  · intro z hz
    refine Set.mem_iUnion.2 ⟨⟨z, hz⟩, ?_⟩
    exact mem_zeroFibreCanonicalSource data hclean howner ⟨z, hz⟩

/-- Every selected global cover source is contained in the one derived N2
physical region. -/
theorem zeroFibreCanonicalSource_subset_canonicalPhysicalRegion
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (x : data.zeroFibre) :
    zeroFibreCanonicalSource data hclean howner x ⊆
      canonicalPhysicalRegion data hclean howner := by
  intro z hz
  refine Set.mem_iUnion.2 ⟨chosenStratumOfZeroFibre data x, ?_⟩
  refine Set.mem_iUnion.2
    ⟨⟨x, mem_chosenStratumOfZeroFibre data x⟩, ?_⟩
  exact hz

/-- If the literal zero fibre is nonempty, the one global canonical cover can
be enumerated and disjointified once.  This is the allocation that later
scalar evidence and bounded-Lipschitz numerators must share.  Each allocated
cell remains a subset of its selected canonical source; no mass or coarea
formula is attached here. -/
theorem exists_enumerated_disjoint_globalCanonicalAllocation
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hne : data.zeroFibre.Nonempty) :
    ∃ centers : ℕ → data.zeroFibre,
      let U : ℕ → Set (NSRSAmbient d) :=
        fun n => zeroFibreCanonicalSource data hclean howner (centers n)
      (∀ n, IsOpen (U n)) ∧
      (∀ n, MeasurableSet (disjointifyCover U n)) ∧
      Pairwise (Function.onFun Disjoint (disjointifyCover U)) ∧
      data.zeroFibre ⊆ ⋃ n, disjointifyCover U n ∧
      (∀ n {z}, z ∈ disjointifyCover U n →
        (data.forward z = data.target ↔
          z ∈ data.stratum (chosenStratumOfZeroFibre data (centers n)))) ∧
      (∀ n, disjointifyCover U n ⊆ canonicalPhysicalRegion data hclean howner) := by
  rcases exists_countable_global_canonical_physical_cover data hclean howner with
    ⟨C, hC, hcover⟩
  have hCne : C.Nonempty := by
    rcases hne with ⟨z, hz⟩
    rcases Set.mem_iUnion.1 (hcover hz) with ⟨x, hx⟩
    rcases Set.mem_iUnion.1 hx with ⟨hxC, _⟩
    exact ⟨x, hxC⟩
  rcases hC.exists_surjective hCne with ⟨f, hsurj⟩
  let centers : ℕ → data.zeroFibre := fun n => (f n : data.zeroFibre)
  let U : ℕ → Set (NSRSAmbient d) :=
    fun n => zeroFibreCanonicalSource data hclean howner (centers n)
  refine ⟨centers, ?_, ?_, pairwiseDisjoint_disjointifyCover U, ?_, ?_, ?_⟩
  · intro n
    exact zeroFibreCanonicalSource_isOpen data hclean howner (centers n)
  · intro n
    apply measurableSet_disjointifyCover
    intro k
    exact (zeroFibreCanonicalSource_isOpen data hclean howner (centers k)).measurableSet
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
    exact zeroFibreCanonicalSource_recognizes_chosen_stratum
      data hclean howner (centers n) hz.1
  · intro n z hz
    exact zeroFibreCanonicalSource_subset_canonicalPhysicalRegion
      data hclean howner (centers n) hz.1

end

end VPSP.P2NSRSGlobalPhysicalCover

#print axioms VPSP.P2NSRSGlobalPhysicalCover.exists_countable_global_canonical_physical_cover
#print axioms VPSP.P2NSRSGlobalPhysicalCover.zeroFibreCanonicalSource_recognizes_chosen_stratum
#print axioms VPSP.P2NSRSGlobalPhysicalCover.exists_enumerated_disjoint_globalCanonicalAllocation
