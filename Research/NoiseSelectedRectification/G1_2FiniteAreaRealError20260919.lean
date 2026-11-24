import Research.NoiseSelectedRectification.G1_2FiniteAreaRealMonotone20260919

/-!
# Quantitative finite-truncation error interface

For a finite assembled `ENNReal` area, the real-valued finite range sums have a
one-sided error bound: every positive tolerance eventually dominates the gap to
the assembled area.  The result is measure-level and keeps the upstream
countable `tsum` assembly explicit.
-/

namespace VPSP.G1_2FiniteAreaRealError20260919

open MeasureTheory Set
open Filter Topology
open scoped ENNReal BigOperators

noncomputable section

/-- Every positive tolerance eventually bounds the real finite-range error. -/
theorem range_subfamily_toReal_eventually_error_lt
    (assembledArea : ℝ≥0∞) (contribution : ℕ → ℝ≥0∞)
    (hassembly : assembledArea = ∑' i, contribution i)
    (hfinite : assembledArea ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      assembledArea.toReal - (∑ i ∈ Finset.range N, contribution i).toReal < ε := by
  have hlim :=
    VPSP.G1_2FiniteAreaRealMonotone20260919.range_subfamily_toReal_monotone_limit
      assembledArea contribution hassembly hfinite |>.2
  have hlower : ∀ᶠ N : ℕ in atTop,
      assembledArea.toReal - ε < (∑ i ∈ Finset.range N, contribution i).toReal := by
    apply (tendsto_order.1 hlim).1
    linarith
  filter_upwards [hlower] with N hN
  have hupper :
      (∑ i ∈ Finset.range N, contribution i).toReal ≤ assembledArea.toReal := by
    apply ENNReal.toReal_mono hfinite
    rw [hassembly]
    exact ENNReal.sum_le_tsum (Finset.range N)
  linarith

/-- The finite-range real error is always nonnegative under finite assembly. -/
theorem range_subfamily_toReal_error_nonneg
    (assembledArea : ℝ≥0∞) (contribution : ℕ → ℝ≥0∞)
    (hassembly : assembledArea = ∑' i, contribution i)
    (hfinite : assembledArea ≠ ∞) (N : ℕ) :
    0 ≤ assembledArea.toReal - (∑ i ∈ Finset.range N, contribution i).toReal := by
  have hupper :
      (∑ i ∈ Finset.range N, contribution i).toReal ≤ assembledArea.toReal := by
    apply ENNReal.toReal_mono hfinite
    rw [hassembly]
    exact ENNReal.sum_le_tsum (Finset.range N)
  linarith

end
end VPSP.G1_2FiniteAreaRealError20260919

#print axioms VPSP.G1_2FiniteAreaRealError20260919.range_subfamily_toReal_eventually_error_lt
#print axioms VPSP.G1_2FiniteAreaRealError20260919.range_subfamily_toReal_error_nonneg
