import Research.NoiseSelectedRectification.N3CellwiseFiniteHeadRatio20260926

/-!
# N3 finite-head ratio upper bound

This is a scalar reassembly adapter.  If every finite-head cell numerator is
bounded by the same multiple of its denominator, and the cemetery numerator
obeys the corresponding bound, then the assembled ratio obeys that bound as
soon as the assembled denominator is positive.  All identities and bounds are
caller hypotheses; no physical image or transport statement is inferred.
-/
namespace VPSP.N3FiniteHeadRatioUpperBound20260926

open Filter Topology

theorem ratio_le_of_finite_head_termwise_bound
    {α : Type*} {l : Filter α}
    (fullNum fullDen cemeteryNum cemeteryDen : α → ℝ)
    (cellNum cellDen : ℕ → α → ℝ) (s : Finset ℕ)
    (C : ℝ)
    (hnum_id : ∀ᶠ x in l,
      fullNum x = (∑ i ∈ s, cellNum i x) + cemeteryNum x)
    (hden_id : ∀ᶠ x in l,
      fullDen x = (∑ i ∈ s, cellDen i x) + cemeteryDen x)
    (hcell : ∀ i, i ∈ s → ∀ x,
      cellNum i x ≤ C * cellDen i x)
    (hcem : ∀ᶠ x in l, cemeteryNum x ≤ C * cemeteryDen x)
    (hden_pos : ∀ᶠ x in l, 0 < fullDen x) :
    ∀ᶠ x in l, fullNum x / fullDen x ≤ C := by
  filter_upwards [hnum_id, hden_id, hcem, hden_pos] with x hnum hden hcemx hpos
  have hcell_sum : (∑ i ∈ s, cellNum i x) ≤
      ∑ i ∈ s, C * cellDen i x := by
    exact Finset.sum_le_sum (fun i hi => hcell i hi x)
  have hscaled_sum : (∑ i ∈ s, C * cellDen i x) =
      C * (∑ i ∈ s, cellDen i x) := by
    simp [Finset.mul_sum]
  have hnum_bound : fullNum x ≤ C * fullDen x := by
    rw [hnum, hden]
    rw [hscaled_sum] at hcell_sum
    nlinarith
  exact (div_le_iff₀ hpos).2 (by simpa [mul_comm] using hnum_bound)

end VPSP.N3FiniteHeadRatioUpperBound20260926

#print axioms VPSP.N3FiniteHeadRatioUpperBound20260926.ratio_le_of_finite_head_termwise_bound
