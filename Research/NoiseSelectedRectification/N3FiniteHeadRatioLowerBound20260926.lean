import Research.NoiseSelectedRectification.N3CellwiseFiniteHeadRatio20260926

/-!
# N3 finite-head ratio lower bound

Pure finite-head analytic middleware: if each retained-cell and cemetery
numerator dominates the corresponding denominator by a common scalar `c`, then
an eventually positive assembled denominator forces the assembled ratio to be
at least `c`.  All decomposition, support, and physical transport hypotheses
remain caller obligations.
-/
namespace VPSP.N3FiniteHeadRatioLowerBound20260926

open Filter Topology

theorem ratio_ge_of_finite_head_termwise_lower_bound
    {α : Type*} {l : Filter α}
    (fullNum fullDen cemeteryNum cemeteryDen : α → ℝ)
    (cellNum cellDen : ℕ → α → ℝ) (s : Finset ℕ)
    (c : ℝ)
    (hnum_id : ∀ᶠ x in l,
      fullNum x = (∑ i ∈ s, cellNum i x) + cemeteryNum x)
    (hden_id : ∀ᶠ x in l,
      fullDen x = (∑ i ∈ s, cellDen i x) + cemeteryDen x)
    (hcell : ∀ i, i ∈ s → ∀ x,
      c * cellDen i x ≤ cellNum i x)
    (hcem : ∀ᶠ x in l, c * cemeteryDen x ≤ cemeteryNum x)
    (hden_pos : ∀ᶠ x in l, 0 < fullDen x) :
    ∀ᶠ x in l, c ≤ fullNum x / fullDen x := by
  filter_upwards [hnum_id, hden_id, hcem, hden_pos] with x hnum hden hcemx hpos
  have hcell_sum : (∑ i ∈ s, c * cellDen i x) ≤
      ∑ i ∈ s, cellNum i x := by
    exact Finset.sum_le_sum (fun i hi => hcell i hi x)
  have hscaled_sum : (∑ i ∈ s, c * cellDen i x) =
      c * (∑ i ∈ s, cellDen i x) := by
    simp [Finset.mul_sum]
  have hnum_bound : c * fullDen x ≤ fullNum x := by
    rw [hnum, hden]
    rw [hscaled_sum] at hcell_sum
    nlinarith
  exact (le_div_iff₀ hpos).2 (by simpa [mul_comm] using hnum_bound)

end VPSP.N3FiniteHeadRatioLowerBound20260926

#print axioms VPSP.N3FiniteHeadRatioLowerBound20260926.ratio_ge_of_finite_head_termwise_lower_bound
