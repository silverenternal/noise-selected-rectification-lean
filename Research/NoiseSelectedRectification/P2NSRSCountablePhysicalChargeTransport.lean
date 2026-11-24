import Research.NoiseSelectedRectification.P2NSRSCountablePhysicalBaseAreaAggregation

/-!
# Countable physical-charge transport

A countable canonical physical-base decomposition transports any collection of
local nonnegative charge upper bounds to a global bound.  This is the useful
inequality form of the exact `tsum` reassembly: it separates the geometric
image-identification problem from the final summable charge accounting.
-/

namespace VPSP.P2NSRSCountablePhysicalChargeTransport

open MeasureTheory Set
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSPhysicalBaseIncidence
open VPSP.P2NSRSCountablePhysicalBaseAreaAggregation
open VPSP.P2NSRSAllocatedRectangleIntersection
open VPSP.P2NSRSFinitePhysicalBaseOneTimeCharge

noncomputable section

/-- Local physical-base charge bounds transport to the whole restricted
allocation.  The rectangle pieces are canonically disjoint, so no overlap
factor appears in the global `ENNReal` charge bound. -/
theorem measure_canonicalOwnedPhysicalBase_restrictedAllocation_le_tsum_of_local_charge_bounds
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (rectangle : ℕ → Set (NSRSAmbient d))
    (hrectangle : ∀ n, MeasurableSet (rectangle n))
    (physicalBaseMeasure : Measure (NSRSAmbient d))
    (localCharge : ℕ → ℝ≥0∞)
    (hlocal_charge : ∀ n, physicalBaseMeasure (canonicalOwnedPhysicalBase data
      (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n))
        ≤ localCharge n) :
    physicalBaseMeasure (canonicalOwnedPhysicalBase data
      (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne ∩
        ⋃ n, rectangle n)) ≤ ∑' n, localCharge n := by
  rw [measure_canonicalOwnedPhysicalBase_restrictedAllocation_eq_tsum_rectanglePieces
    data hclean howner hnonescape hne rectangle hrectangle physicalBaseMeasure]
  exact ENNReal.tsum_le_tsum hlocal_charge

/-- Finite-head version of the charge transport bound.  When the rectangle
family is eventually empty, the exact finite one-time decomposition combines
with local charge inequalities to give a finite sum bound.  This is useful
for splitting a physical head from a countable tail before applying a
separate tail estimate. -/
theorem measure_canonicalOwnedPhysicalBase_restrictedAllocation_le_sum_of_local_charge_bounds_of_eventually_empty
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (rectangle : ℕ → Set (NSRSAmbient d))
    (N : ℕ)
    (hrectangle : ∀ n, MeasurableSet (rectangle n))
    (hfinite : ∀ n, N ≤ n → rectangle n = ∅)
    (physicalBaseMeasure : Measure (NSRSAmbient d))
    (localCharge : ℕ → ℝ≥0∞)
    (hlocal_charge : ∀ n, physicalBaseMeasure (canonicalOwnedPhysicalBase data
      (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n))
        ≤ localCharge n) :
    physicalBaseMeasure (canonicalOwnedPhysicalBase data
      (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne ∩
        ⋃ n, rectangle n)) ≤ ∑ n ∈ Finset.range N, localCharge n := by
  rw [measure_canonicalOwnedPhysicalBase_restrictedAllocation_eq_sum_rectanglePieces
    data hclean howner hnonescape hne rectangle N hrectangle hfinite physicalBaseMeasure]
  exact Finset.sum_le_sum fun n hn => hlocal_charge n

end

end VPSP.P2NSRSCountablePhysicalChargeTransport

#print axioms VPSP.P2NSRSCountablePhysicalChargeTransport.measure_canonicalOwnedPhysicalBase_restrictedAllocation_le_tsum_of_local_charge_bounds
#print axioms VPSP.P2NSRSCountablePhysicalChargeTransport.measure_canonicalOwnedPhysicalBase_restrictedAllocation_le_sum_of_local_charge_bounds_of_eventually_empty
