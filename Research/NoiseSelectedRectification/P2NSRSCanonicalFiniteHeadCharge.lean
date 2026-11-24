import Research.NoiseSelectedRectification.P2NSRSCanonicalSliceCharge

/-!
# Finite-head identity for literal canonical slice charge

The countable canonical allocation already supplies disjoint measurable zero
slices.  This file records their exact finite-head mass identity.  It is a
bookkeeping bridge for a future same-cell coarea estimate: that estimate can
charge a finite family of physical cells to the single measure on the union of
their *own* allocated zero slices.  No ambient tube-to-slice comparison is
asserted here.
-/

namespace VPSP.P2NSRSCanonicalFiniteHeadCharge

open MeasureTheory Set
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCanonicalSliceCharge

noncomputable section

/-- The intrinsic charge of a finite union of literal allocated zero slices is
exactly the finite sum of the corresponding same-cell charges.  The union is
the existing `nearLevelCanonicalAllocatedStratumHead`; no chart cover or new
ownership relation is selected. -/
theorem intrinsicMeasure_allocatedStratumHead_eq_sum_sliceCharge
    {d m : ℕ} {ι : Type*} [Countable ι]
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (stratumDim : ι → ℕ) (head : Finset ℕ) :
    intrinsicMeasure q data hclean stratumDim
      (nearLevelCanonicalAllocatedStratumHead data hclean howner hnonescape hne head) =
      ∑ n ∈ head, sliceCharge q data hclean howner hnonescape hne stratumDim n := by
  apply measure_biUnion_finset
  · intro i hi j hj hij
    exact pairwiseDisjoint_nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne hij
  · intro n hn
    exact measurableSet_nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne n

/-- A finite same-cell estimate can be summed without any multiplicity loss
when its right side is the literal allocated zero-slice charge.  This is the
finite counterpart of the countable-tail transfer and keeps the necessary
coarea estimate local to each physical cell. -/
theorem sum_contribution_le_constant_mul_intrinsicMeasure_allocatedStratumHead
    {d m : ℕ} {ι : Type*} [Countable ι]
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (stratumDim : ι → ℕ) (head : Finset ℕ)
    (contribution : ℕ → ℝ≥0∞) (constant : ℝ≥0∞)
    (hcell : ∀ n ∈ head, contribution n ≤ constant *
      sliceCharge q data hclean howner hnonescape hne stratumDim n) :
    (∑ n ∈ head, contribution n) ≤ constant *
      intrinsicMeasure q data hclean stratumDim
        (nearLevelCanonicalAllocatedStratumHead data hclean howner hnonescape hne head) := by
  calc
    (∑ n ∈ head, contribution n) ≤
        ∑ n ∈ head, constant * sliceCharge q data hclean howner hnonescape hne stratumDim n := by
      exact Finset.sum_le_sum fun n hn => hcell n hn
    _ = constant * ∑ n ∈ head,
        sliceCharge q data hclean howner hnonescape hne stratumDim n := by
      rw [Finset.mul_sum]
    _ = _ := by
      rw [← intrinsicMeasure_allocatedStratumHead_eq_sum_sliceCharge
        q data hclean howner hnonescape hne stratumDim head]

end
end VPSP.P2NSRSCanonicalFiniteHeadCharge

#print axioms VPSP.P2NSRSCanonicalFiniteHeadCharge.intrinsicMeasure_allocatedStratumHead_eq_sum_sliceCharge
#print axioms VPSP.P2NSRSCanonicalFiniteHeadCharge.sum_contribution_le_constant_mul_intrinsicMeasure_allocatedStratumHead
