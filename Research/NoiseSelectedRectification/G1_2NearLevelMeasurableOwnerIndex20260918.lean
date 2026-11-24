import Research.NoiseSelectedRectification.G1_2MeasurableAllocationOwnerIndex20260918
import Research.NoiseSelectedRectification.P2NSRSNearLevelPhysicalAllocation

/-!
# Measurable index owner for the canonical NSR-S near-level allocation

The canonical allocation already has Borel disjoint cells.  Restricting to
its allocated union gives a measurable first-hit index map.  This records an
ambient incidence map into allocation indices, while deliberately making no
claim that the arbitrary stratum-label type `ι` is measurable.
-/
namespace VPSP.G1_2NearLevelMeasurableOwnerIndex20260918

open MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.G1_2MeasurableAllocationOwnerIndex20260918

noncomputable section
open Classical

variable {d m : ℕ} {ι : Type*} [Countable ι]

abbrev nearLevelAllocatedUnion
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) : Set (NSRSAmbient d) :=
  allocationUnion (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne)

noncomputable def nearLevelMeasurableOwnerIndex
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (z : nearLevelAllocatedUnion data hclean howner hnonescape hne) : ℕ :=
  allocationOwnerIndex
    (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne) z

theorem measurable_nearLevelMeasurableOwnerIndex
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) :
    Measurable (nearLevelMeasurableOwnerIndex data hclean howner hnonescape hne) := by
  unfold nearLevelMeasurableOwnerIndex
  apply measurable_allocationOwnerIndex
  intro n
  exact measurableSet_nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n

theorem nearLevelMeasurableOwnerIndex_eq_iff_mem
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (z : nearLevelAllocatedUnion data hclean howner hnonescape hne) (n : ℕ) :
    nearLevelMeasurableOwnerIndex data hclean howner hnonescape hne z = n ↔
      (z : NSRSAmbient d) ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n := by
  exact allocationOwnerIndex_eq_iff_mem
    (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne)
    (pairwiseDisjoint_nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne)
    z n

end
end VPSP.G1_2NearLevelMeasurableOwnerIndex20260918

#print axioms VPSP.G1_2NearLevelMeasurableOwnerIndex20260918.measurable_nearLevelMeasurableOwnerIndex
#print axioms VPSP.G1_2NearLevelMeasurableOwnerIndex20260918.nearLevelMeasurableOwnerIndex_eq_iff_mem
