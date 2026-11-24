import Research.NoiseSelectedRectification.P2NSRSNearLevelPhysicalAllocation
import Research.NoiseSelectedRectification.P2NSRSCanonicalGridCOV

/-!
# Canonical owner/incidence for the near-level allocation

The promoted near-level allocation is obtained by disjointifying sources whose
centres are points of the residual near-level set.  This file exposes the
literal stratum label of each such source and proves the strongest owner fact
available from the existing definitions: every allocated cell, after
restriction to the zero fibre, is contained in the stratum carried by its
source.  Thus the physical-base incidence is measurable and has multiplicity
at most one at the cell level.  No chart/image realization or Hausdorff-area
formula is asserted.
-/

namespace VPSP.G1_2CanonicalAllocationOwnerIncidence20260918

open Set
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCountableOwnershipCover

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- The complete canonical source index selected for allocation cell `n`. -/
noncomputable def nearLevelAllocationOwnerIndex
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) : CanonicalSourceIndex data :=
  chosenCanonicalSourceIndex data hclean howner
    (nearLevelCanonicalAllocationCenters data hclean howner hnonescape hne n)
    ((Classical.choose_spec hnonescape).2 _
      (nearLevelCanonicalAllocationCenters data hclean howner hnonescape hne n).property)

/-- The literal stratum label selected by the existing source centre at index
`n`.  This is a derived owner map, not a new allocation datum. -/
noncomputable def nearLevelAllocationOwnerLabel
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) : ι :=
  (nearLevelAllocationOwnerIndex data hclean howner hnonescape hne n).1

/-- The actual stratum point carried by the selected canonical source. -/
noncomputable def nearLevelAllocationOwnerBase
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    data.stratum (nearLevelAllocationOwnerLabel data hclean howner hnonescape hne n) :=
  by simpa [nearLevelAllocationOwnerLabel] using
    (nearLevelAllocationOwnerIndex data hclean howner hnonescape hne n).2

/-- The corresponding selected centre is literally a point of the owner
stratum. -/
theorem nearLevelAllocationOwnerCenter_mem_stratum
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    (nearLevelAllocationOwnerBase data hclean howner hnonescape hne n : NSRSAmbient d) ∈
      data.stratum (nearLevelAllocationOwnerLabel data hclean howner hnonescape hne n) := by
  exact (nearLevelAllocationOwnerBase data hclean howner hnonescape hne n).property

/-- Every allocated cell is contained in the canonical source carrying its
derived owner label. -/
theorem nearLevelCanonicalAllocatedCell_subset_owner_source
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ⊆
      reciprocalGridCanonicalOwnedCOVCellSource data hclean howner
        (nearLevelAllocationOwnerLabel data hclean howner hnonescape hne n)
        (nearLevelAllocationOwnerBase data hclean howner hnonescape hne n) := by
  intro z hz
  change z ∈ disjointifyCover
    (nearLevelCanonicalAllocationSource data hclean howner hnonescape hne) n at hz
  have hsource : z ∈ nearLevelCanonicalAllocationSource data hclean howner hnonescape hne n := hz.1
  change z ∈ nearLevelCanonicalSource data hclean howner hnonescape
    (nearLevelCanonicalAllocationCenters data hclean howner hnonescape hne n) at hsource
  change z ∈ canonicalSourceOfIndex data hclean howner
    (nearLevelAllocationOwnerIndex data hclean howner hnonescape hne n) at hsource
  simpa [canonicalSourceOfIndex, nearLevelAllocationOwnerLabel,
    nearLevelAllocationOwnerBase] using hsource

/-- Zero-fibre restriction of an allocated cell is contained in its literal
owner stratum. -/
theorem nearLevelCanonicalAllocatedCell_inter_zeroFibre_subset_owner_stratum
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ∩
        data.zeroFibre ⊆
      data.stratum (nearLevelAllocationOwnerLabel data hclean howner hnonescape hne n) := by
  intro z hz
  have hsource := nearLevelCanonicalAllocatedCell_subset_owner_source
    data hclean howner hnonescape hne n hz.1
  have hrecognize := reciprocalGridCanonicalOwnedCOVCellSource_recognizes_stratum
    data hclean howner
    (nearLevelAllocationOwnerLabel data hclean howner hnonescape hne n)
    (nearLevelAllocationOwnerBase data hclean howner hnonescape hne n) hsource
  apply hrecognize.mp
  have hzero : data.residual z = 0 := hz.2
  change data.forward z - data.target = 0 at hzero
  exact sub_eq_zero.mp hzero

/-- The owner-incidence cell is measurable and agrees with the literal
zero-fibre restriction.  This is the measurable physical-base incidence
available without any chart/image or area theorem. -/
def nearLevelOwnerIncidenceCell
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) : Set (NSRSAmbient d) :=
  nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ∩
    data.stratum (nearLevelAllocationOwnerLabel data hclean howner hnonescape hne n)

theorem measurableSet_nearLevelOwnerIncidenceCell
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    MeasurableSet (nearLevelOwnerIncidenceCell data hclean howner hnonescape hne n) := by
  unfold nearLevelOwnerIncidenceCell
  exact (measurableSet_nearLevelCanonicalAllocatedCell data hclean howner
    hnonescape hne n).inter (data.stratum_measurable _)

theorem nearLevelOwnerIncidenceCell_eq_zeroFibre_restriction
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    nearLevelOwnerIncidenceCell data hclean howner hnonescape hne n =
      nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ∩
        data.zeroFibre := by
  ext z
  constructor
  · intro hz
    change z ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ∩
      data.stratum (nearLevelAllocationOwnerLabel data hclean howner hnonescape hne n) at hz
    refine ⟨hz.1, ?_⟩
    change data.residual z = 0
    have hsource := nearLevelCanonicalAllocatedCell_subset_owner_source
      data hclean howner hnonescape hne n hz.1
    have hrecognize := reciprocalGridCanonicalOwnedCOVCellSource_recognizes_stratum
      data hclean howner
      (nearLevelAllocationOwnerLabel data hclean howner hnonescape hne n)
      (nearLevelAllocationOwnerBase data hclean howner hnonescape hne n) hsource
    have htarget : data.forward z = data.target := hrecognize.mpr hz.2
    exact sub_eq_zero.mpr htarget
  · intro hz
    change z ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ∩
      data.stratum (nearLevelAllocationOwnerLabel data hclean howner hnonescape hne n)
    refine ⟨hz.1, ?_⟩
    exact nearLevelCanonicalAllocatedCell_inter_zeroFibre_subset_owner_stratum
      data hclean howner hnonescape hne n hz

/-- Distinct owner-incidence cells are disjoint because they refine the
already disjoint promoted allocation.  Thus the cell-level overlap
multiplicity is bounded by one. -/
theorem pairwiseDisjoint_nearLevelOwnerIncidenceCell
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) :
    Pairwise (Function.onFun Disjoint
      (nearLevelOwnerIncidenceCell data hclean howner hnonescape hne)) := by
  intro i j hij
  change Disjoint
    (nearLevelOwnerIncidenceCell data hclean howner hnonescape hne i)
    (nearLevelOwnerIncidenceCell data hclean howner hnonescape hne j)
  rw [nearLevelOwnerIncidenceCell_eq_zeroFibre_restriction,
    nearLevelOwnerIncidenceCell_eq_zeroFibre_restriction]
  exact (pairwiseDisjoint_nearLevelCanonicalAllocatedCell data hclean howner
    hnonescape hne hij).mono inter_subset_left inter_subset_left

/-- The measurable owner-incidence cells reassemble the whole literal zero
fibre.  This is a countable physical-base incidence partition, indexed by the
already existing allocation indices. -/
theorem zeroFibre_eq_iUnion_nearLevelOwnerIncidenceCell
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) :
    data.zeroFibre = ⋃ n,
      nearLevelOwnerIncidenceCell data hclean howner hnonescape hne n := by
  ext z
  constructor
  · intro hz
    have hzreg := zeroFibre_subset_nearLevelCanonicalAllocatedRegion
      data hclean howner hnonescape hne hz
    change z ∈ ⋃ n, nearLevelCanonicalAllocatedCell data hclean howner
      hnonescape hne n at hzreg
    rcases Set.mem_iUnion.1 hzreg with ⟨n, hzn⟩
    refine Set.mem_iUnion.2 ⟨n, ?_⟩
    rw [nearLevelOwnerIncidenceCell_eq_zeroFibre_restriction
      data hclean howner hnonescape hne n]
    exact ⟨hzn, hz⟩
  · intro hz
    rcases Set.mem_iUnion.1 hz with ⟨n, hzn⟩
    rw [nearLevelOwnerIncidenceCell_eq_zeroFibre_restriction
      data hclean howner hnonescape hne n] at hzn
    exact hzn.2

end
end VPSP.G1_2CanonicalAllocationOwnerIncidence20260918

#print axioms VPSP.G1_2CanonicalAllocationOwnerIncidence20260918.nearLevelCanonicalAllocatedCell_subset_owner_source
#print axioms VPSP.G1_2CanonicalAllocationOwnerIncidence20260918.nearLevelCanonicalAllocatedCell_inter_zeroFibre_subset_owner_stratum
#print axioms VPSP.G1_2CanonicalAllocationOwnerIncidence20260918.measurableSet_nearLevelOwnerIncidenceCell
#print axioms VPSP.G1_2CanonicalAllocationOwnerIncidence20260918.nearLevelOwnerIncidenceCell_eq_zeroFibre_restriction
#print axioms VPSP.G1_2CanonicalAllocationOwnerIncidence20260918.pairwiseDisjoint_nearLevelOwnerIncidenceCell
#print axioms VPSP.G1_2CanonicalAllocationOwnerIncidence20260918.zeroFibre_eq_iUnion_nearLevelOwnerIncidenceCell
