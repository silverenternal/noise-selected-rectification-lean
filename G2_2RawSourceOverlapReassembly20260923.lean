import Research.NoiseSelectedRectification.P2NSRSCanonicalSliceCharge

/-!
# Raw-source overlap accounting

An overlapping raw source cover can charge a set only through the *sum* of
its restricted intrinsic masses.  This is a valid finite/countable cover
inequality, but its direction is crucial: it says the sum of raw charges is
at least the charge of the covered set.  It provides no summable replacement
for the disjoint canonical slice charges without a separate multiplicity or
partition-of-unity estimate.
-/

namespace VPSP.G2_2RawSourceOverlapReassembly20260923

open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section

/-- A countable raw-source cover reassembles the intrinsic mass of the covered
set with overlap counted on the right.  No measurability of the raw sources is
needed for this outer-measure inequality. -/
theorem measure_le_tsum_measure_inter_rawSource
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (B : Set X) (U : ℕ → Set X)
    (hcover : B ⊆ ⋃ n, U n) :
    μ B ≤ ∑' n, μ (B ∩ U n) := by
  calc
    μ B ≤ μ (B ∩ ⋃ n, U n) := by
      apply measure_mono
      intro x hx
      exact ⟨hx, hcover hx⟩
    _ = μ (⋃ n, B ∩ U n) := by rw [inter_iUnion]
    _ ≤ ∑' n, μ (B ∩ U n) := measure_iUnion_le _

/-- If every raw source in a finite head is given a local upper bound, their
reassembled overlap charge has the corresponding finite bound.  The result
still controls the **overlap-counted** quantity, so it cannot be substituted
for the canonical disjoint budget without an additional overlap bound. -/
theorem measure_le_sum_measure_inter_rawSourceHead
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (B : Set X) (head : Finset ℕ) (U : ℕ → Set X)
    (hcover : B ⊆ ⋃ n ∈ (head : Set ℕ), U n) :
    μ B ≤ ∑ n ∈ head, μ (B ∩ U n) := by
  calc
    μ B ≤ μ (B ∩ ⋃ n ∈ (head : Set ℕ), U n) := by
      apply measure_mono
      intro x hx
      exact ⟨hx, hcover hx⟩
    _ = μ (⋃ n ∈ (head : Set ℕ), B ∩ U n) := by
      congr with x
      simp only [mem_inter_iff, mem_iUnion]
      constructor
      · rintro ⟨hxB, n, hn, hxU⟩
        exact ⟨n, hn, hxB, hxU⟩
      · rintro ⟨n, hn, hxB, hxU⟩
        exact ⟨hxB, n, hn, hxU⟩
    _ ≤ ∑ n ∈ head, μ (B ∩ U n) := measure_biUnion_finset_le _ _

end
end VPSP.G2_2RawSourceOverlapReassembly20260923

#print axioms VPSP.G2_2RawSourceOverlapReassembly20260923.measure_le_tsum_measure_inter_rawSource
#print axioms VPSP.G2_2RawSourceOverlapReassembly20260923.measure_le_sum_measure_inter_rawSourceHead
