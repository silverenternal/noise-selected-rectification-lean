import Research.NoiseSelectedRectification.P2NSRSStratumOwnership
import Mathlib.Topology.Compactness.Lindelof

/-!
# Countable branch-owned neighbourhood covers for NSR-S

This N1 node turns literal local ownership into a countable cover without
adding an atlas to the NSR-S structure.  The cover is extracted from the
actual ownership neighbourhoods by second countability/Lindelöf, and every
selected open set remains contained in the original owner neighbourhood.

It is deliberately only a countable *topological* cover.  Selecting
quantitative normal radii and proving the Hausdorff `dH / J` formula are
separate obligations; no such conclusion is stated here.
-/

namespace VPSP.P2NSRSCountableOwnershipCover

open Filter Set Topology
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSStratumOwnership

noncomputable section

/-- One witness neighbourhood for a literal stratum point, selected from the
already-proved ownership proposition.  This is a choice from a theorem, not
a field of `NSRSFibreSkeleton`. -/
noncomputable def ownershipWitnessNeighborhood
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (x : data.stratum alpha) : Set (NSRSAmbient d) :=
  Classical.choose (howner alpha x x.property)

theorem ownershipWitnessNeighborhood_mem_nhds
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (x : data.stratum alpha) :
    ownershipWitnessNeighborhood data howner alpha x ∈ 𝓝 (x : NSRSAmbient d) :=
  (Classical.choose_spec (howner alpha x x.property)).1

theorem ownershipWitnessNeighborhood_recognizes_stratum
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (x : data.stratum alpha)
    {z : NSRSAmbient d} (hz : z ∈ ownershipWitnessNeighborhood data howner alpha x) :
    data.forward z = data.target ↔ z ∈ data.stratum alpha :=
  (Classical.choose_spec (howner alpha x x.property)).2 hz

/-- The open core of the selected literal ownership neighbourhood. -/
def ownershipOpenNeighborhood
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (x : data.stratum alpha) : Set (NSRSAmbient d) :=
  interior (ownershipWitnessNeighborhood data howner alpha x)

theorem ownershipOpenNeighborhood_isOpen
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (x : data.stratum alpha) :
    IsOpen (ownershipOpenNeighborhood data howner alpha x) :=
  isOpen_interior

theorem mem_ownershipOpenNeighborhood
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (x : data.stratum alpha) :
    (x : NSRSAmbient d) ∈ ownershipOpenNeighborhood data howner alpha x :=
  mem_interior_iff_mem_nhds.mpr (ownershipWitnessNeighborhood_mem_nhds data howner alpha x)

theorem ownershipOpenNeighborhood_recognizes_stratum
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (x : data.stratum alpha)
    {z : NSRSAmbient d} (hz : z ∈ ownershipOpenNeighborhood data howner alpha x) :
    data.forward z = data.target ↔ z ∈ data.stratum alpha :=
  ownershipWitnessNeighborhood_recognizes_stratum data howner alpha x (interior_subset hz)

/-- A literal stratum has a countable cover by open sets that each recognize
that same stratum as the complete target fibre.  This is the countable
topological precursor of the still-open measurable normal-cell construction. -/
theorem exists_countable_ownership_open_cover
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) :
    ∃ C : Set (data.stratum alpha), C.Countable ∧
      data.stratum alpha ⊆ ⋃ x ∈ C, ownershipOpenNeighborhood data howner alpha x := by
  apply (HereditarilyLindelofSpace.isLindelof (data.stratum alpha)).elim_countable_subcover
  · intro x
    exact ownershipOpenNeighborhood_isOpen data howner alpha x
  · intro z hz
    refine Set.mem_iUnion.2 ⟨⟨z, hz⟩, ?_⟩
    exact mem_ownershipOpenNeighborhood data howner alpha ⟨z, hz⟩

/-- The canonical measurable disjointification of a countable measurable
cover.  It is used only after the cover has been derived geometrically; it
does not choose new cells or alter the local ownership relation. -/
def disjointifyCover {X : Type*} (U : ℕ → Set X) (n : ℕ) : Set X :=
  U n \ ⋃ k ∈ (Finset.range n : Set ℕ), U k

theorem measurableSet_disjointifyCover {X : Type*} [MeasurableSpace X]
    (U : ℕ → Set X) (hU : ∀ n, MeasurableSet (U n)) (n : ℕ) :
    MeasurableSet (disjointifyCover U n) := by
  apply (hU n).diff
  exact MeasurableSet.biUnion (Finset.countable_toSet (Finset.range n))
    (fun k _ => hU k)

theorem pairwiseDisjoint_disjointifyCover {X : Type*} (U : ℕ → Set X) :
    Pairwise (Function.onFun Disjoint (disjointifyCover U)) := by
  intro n m hnm
  rcases lt_or_gt_of_ne hnm with hlt | hgt
  · refine Set.disjoint_left.2 ?_
    intro x hx_n hx_m
    exact hx_m.2 (Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2
      ⟨Finset.mem_range.mpr hlt, hx_n.1⟩⟩)
  · refine Set.disjoint_left.2 ?_
    intro x hx_n hx_m
    exact hx_n.2 (Set.mem_iUnion.2 ⟨m, Set.mem_iUnion.2
      ⟨Finset.mem_range.mpr hgt, hx_m.1⟩⟩)

theorem iUnion_disjointifyCover_eq {X : Type*} (U : ℕ → Set X) :
    ⋃ n, disjointifyCover U n = ⋃ n, U n := by
  ext x
  constructor
  · intro hx
    rcases Set.mem_iUnion.1 hx with ⟨n, hx⟩
    exact Set.mem_iUnion.2 ⟨n, hx.1⟩
  · intro hx
    rcases Set.mem_iUnion.1 hx with ⟨m, hxm⟩
    let p : ℕ → Prop := fun n => x ∈ U n
    have hp : ∃ n, p n := ⟨m, hxm⟩
    classical
    let n := Nat.find hp
    refine Set.mem_iUnion.2 ⟨n, Nat.find_spec hp, ?_⟩
    intro hx_prev
    rcases Set.mem_iUnion.1 hx_prev with ⟨k, hx_prev⟩
    rcases Set.mem_iUnion.1 hx_prev with ⟨hk, hxk⟩
    have hle : n ≤ k := Nat.find_min' hp hxk
    exact (not_lt_of_ge hle) (Finset.mem_range.mp hk)

/-- For every nonempty literal stratum, the geometrically derived ownership
cover can be enumerated and disjointified into Borel cells.  Each cell is
still contained in one original open ownership neighbourhood, so it cannot
silently switch branches.  This theorem stops before assigning normal radii
or asserting a Hausdorff Jacobian formula. -/
theorem exists_enumerated_disjoint_ownership_cells
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (hne : (data.stratum alpha).Nonempty) :
    ∃ U : ℕ → Set (NSRSAmbient d),
      (∀ n, IsOpen (U n)) ∧
      (∀ n, MeasurableSet (disjointifyCover U n)) ∧
      Pairwise (Function.onFun Disjoint (disjointifyCover U)) ∧
      data.stratum alpha ⊆ ⋃ n, disjointifyCover U n ∧
      (∀ n {z}, z ∈ disjointifyCover U n →
        (data.forward z = data.target ↔ z ∈ data.stratum alpha)) := by
  rcases exists_countable_ownership_open_cover data howner alpha with ⟨C, hC, hcover⟩
  have hCne : C.Nonempty := by
    rcases hne with ⟨z, hz⟩
    rcases Set.mem_iUnion.1 (hcover hz) with ⟨x, hx⟩
    rcases Set.mem_iUnion.1 hx with ⟨hxC, _⟩
    exact ⟨x, hxC⟩
  rcases hC.exists_surjective hCne with ⟨f, hsurj⟩
  let U : ℕ → Set (NSRSAmbient d) := fun n => ownershipOpenNeighborhood data howner alpha (f n)
  refine ⟨U, ?_, ?_, pairwiseDisjoint_disjointifyCover U, ?_, ?_⟩
  · intro n
    exact ownershipOpenNeighborhood_isOpen data howner alpha (f n)
  · intro n
    apply measurableSet_disjointifyCover
    intro k
    exact (ownershipOpenNeighborhood_isOpen data howner alpha (f k)).measurableSet
  · intro z hz
    rcases Set.mem_iUnion.1 (hcover hz) with ⟨x, hx⟩
    rcases Set.mem_iUnion.1 hx with ⟨hxC, hzx⟩
    obtain ⟨n, hn⟩ := hsurj ⟨x, hxC⟩
    have hU : z ∈ U n := by simpa [U, hn] using hzx
    rw [iUnion_disjointifyCover_eq]
    exact Set.mem_iUnion.2 ⟨n, hU⟩
  · intro n z hz
    exact ownershipOpenNeighborhood_recognizes_stratum data howner alpha (f n) hz.1

end

end VPSP.P2NSRSCountableOwnershipCover

#print axioms VPSP.P2NSRSCountableOwnershipCover.exists_countable_ownership_open_cover
#print axioms VPSP.P2NSRSCountableOwnershipCover.iUnion_disjointifyCover_eq
#print axioms VPSP.P2NSRSCountableOwnershipCover.exists_enumerated_disjoint_ownership_cells
