import Research.NoiseSelectedRectification.P2NSRSCanonicalSliceCharge

/-!
# Exact assembly of the allocated physical zero slice

The canonical near-level allocation already partitions the literal zero fibre
into Borel labelled slices.  This module records the resulting exact measure
identity for every ambient measure, and specializes it to the one intrinsic
`G_q` measure.  It is an accounting result on the physical zero fibre; it
neither supplies a normal-tube estimate nor converts an ambient positive-noise
mass into a slice charge.
-/

namespace VPSP.P2NSRSCanonicalSliceExactAssembly

open MeasureTheory Set
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelFrozenGramInterface VPSP.P2NSRSCanonicalSliceCharge

noncomputable section

/-- The disjoint labelled slices of the existing physical allocation assemble
exactly to the literal zero fibre for any fixed measure.  This is stronger
than the ambient-universe upper bound used for budget summability, while
remaining purely a zero-fibre statement. -/
theorem measure_zeroFibre_eq_tsum_nearLevelCanonicalAllocatedStratumSlice
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (mu : Measure (NSRSAmbient d)) :
    mu data.zeroFibre = ∑' n,
      mu (nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne n) := by
  rw [zeroFibre_eq_iUnion_nearLevelCanonicalAllocatedStratumSlice
    data hclean howner hnonescape hne]
  exact measure_iUnion
    (pairwiseDisjoint_nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne)
    (measurableSet_nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne)

/-- Applied to the intrinsic `G_q` measure, the canonical child charges are
an exact countable decomposition of the intrinsic mass carried by the true
zero fibre.  The identity does not say that this mass equals the full
intrinsic budget: its relation to the full global budget is deliberately kept separate. -/
theorem tsum_sliceCharge_eq_intrinsicMeasure_zeroFibre
    {d m : ℕ} {ι : Type*} [Countable ι]
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (stratumDim : ι → ℕ) :
    ∑' n, sliceCharge q data hclean howner hnonescape hne stratumDim n =
      intrinsicMeasure q data hclean stratumDim data.zeroFibre := by
  symm
  exact measure_zeroFibre_eq_tsum_nearLevelCanonicalAllocatedStratumSlice
    data hclean howner hnonescape hne
    (intrinsicMeasure q data hclean stratumDim)

end

end VPSP.P2NSRSCanonicalSliceExactAssembly

#print axioms
  VPSP.P2NSRSCanonicalSliceExactAssembly.measure_zeroFibre_eq_tsum_nearLevelCanonicalAllocatedStratumSlice
#print axioms
  VPSP.P2NSRSCanonicalSliceExactAssembly.tsum_sliceCharge_eq_intrinsicMeasure_zeroFibre
