import Research.NoiseSelectedRectification.G1_2CountableDirectionalAreaAssembly20260919

/-!
# Finite directional area bounds from countable assembly

This file extracts the finite truncation consequence of the countable
Hausdorff-area assembly.  It is deliberately stated at the measure-value
level: no additional ownership or image hypotheses are hidden here.
-/

namespace VPSP.G1_2FiniteDirectionalAreaBound20260919

open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section

/-- Every finite subfamily of a countable directional area assembly is bounded
by the assembled physical-base area.  The only input is the exact `tsum`
identity supplied by the geometric assembly theorem. -/
theorem finite_subfamily_le_assembled_area
    {ι : Type*} [Countable ι]
    (assembledArea : ℝ≥0∞) (contribution : ι → ℝ≥0∞)
    (hassembly : assembledArea = ∑' i, contribution i)
    (s : Finset ι) :
    ∑ i ∈ s, contribution i ≤ assembledArea := by
  rw [hassembly]
  exact ENNReal.sum_le_tsum s

/-- In particular, every initial natural-number truncation is bounded by the
same assembled area. -/
theorem range_subfamily_le_assembled_area
    (assembledArea : ℝ≥0∞) (contribution : ℕ → ℝ≥0∞)
    (hassembly : assembledArea = ∑' i, contribution i)
    (N : ℕ) :
    ∑ i ∈ Finset.range N, contribution i ≤ assembledArea := by
  exact finite_subfamily_le_assembled_area assembledArea contribution hassembly
    (Finset.range N)


/-- The natural-number truncations are monotone with the truncation index. -/
theorem range_subfamily_mono
    (contribution : ℕ → ℝ≥0∞) {N M : ℕ} (hNM : N ≤ M) :
    (∑ i ∈ Finset.range N, contribution i) ≤
      ∑ i ∈ Finset.range M, contribution i := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.mpr hNM)
  intro i hi hnot
  exact bot_le


/-- If the assembled area is finite, then each finite directional truncation
is finite as well. -/
theorem range_subfamily_ne_top_of_assembledArea_ne_top
    (assembledArea : ℝ≥0∞) (contribution : ℕ → ℝ≥0∞)
    (hassembly : assembledArea = ∑' i, contribution i)
    (hfinite : assembledArea ≠ ∞) (N : ℕ) :
    (∑ i ∈ Finset.range N, contribution i) ≠ ∞ := by
  apply ne_top_of_le_ne_top hfinite
  exact range_subfamily_le_assembled_area assembledArea contribution hassembly N

end
end VPSP.G1_2FiniteDirectionalAreaBound20260919

#print axioms VPSP.G1_2FiniteDirectionalAreaBound20260919.finite_subfamily_le_assembled_area
#print axioms VPSP.G1_2FiniteDirectionalAreaBound20260919.range_subfamily_le_assembled_area
#print axioms VPSP.G1_2FiniteDirectionalAreaBound20260919.range_subfamily_mono
#print axioms VPSP.G1_2FiniteDirectionalAreaBound20260919.range_subfamily_ne_top_of_assembledArea_ne_top
