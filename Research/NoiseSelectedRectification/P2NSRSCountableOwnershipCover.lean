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

end

end VPSP.P2NSRSCountableOwnershipCover

#print axioms VPSP.P2NSRSCountableOwnershipCover.exists_countable_ownership_open_cover
