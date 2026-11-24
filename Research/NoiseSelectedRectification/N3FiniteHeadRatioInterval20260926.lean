import Research.NoiseSelectedRectification.N3FiniteHeadRatioLowerBound20260926
import Research.NoiseSelectedRectification.N3FiniteHeadRatioUpperBound20260926

/-!
# N3 finite-head ratio interval adapter

Combines the termwise lower and upper finite-head estimates into one eventual
closed interval bound for the assembled ratio.  This is deliberately an
analytic middleware theorem: all finite-head reassembly identities, positivity,
support, and physical allocation/image hypotheses remain caller premises.
-/
namespace VPSP.N3FiniteHeadRatioInterval20260926

open Filter Topology

theorem ratio_mem_Icc_of_finite_head_termwise_bounds
    {α : Type*} {l : Filter α}
    (fullNum fullDen cemeteryNum cemeteryDen : α → ℝ)
    (cellNum cellDen : ℕ → α → ℝ) (s : Finset ℕ)
    (c C : ℝ)
    (hnum_id : ∀ᶠ x in l,
      fullNum x = (∑ i ∈ s, cellNum i x) + cemeteryNum x)
    (hden_id : ∀ᶠ x in l,
      fullDen x = (∑ i ∈ s, cellDen i x) + cemeteryDen x)
    (hlower_cell : ∀ i, i ∈ s → ∀ x,
      c * cellDen i x ≤ cellNum i x)
    (hlower_cem : ∀ᶠ x in l, c * cemeteryDen x ≤ cemeteryNum x)
    (hupper_cell : ∀ i, i ∈ s → ∀ x,
      cellNum i x ≤ C * cellDen i x)
    (hupper_cem : ∀ᶠ x in l, cemeteryNum x ≤ C * cemeteryDen x)
    (hden_pos : ∀ᶠ x in l, 0 < fullDen x) :
    ∀ᶠ x in l, fullNum x / fullDen x ∈ Set.Icc c C := by
  have hlow :=
    VPSP.N3FiniteHeadRatioLowerBound20260926.ratio_ge_of_finite_head_termwise_lower_bound
      fullNum fullDen cemeteryNum cemeteryDen cellNum cellDen s c
      hnum_id hden_id hlower_cell hlower_cem hden_pos
  have hupp :=
    VPSP.N3FiniteHeadRatioUpperBound20260926.ratio_le_of_finite_head_termwise_bound
      fullNum fullDen cemeteryNum cemeteryDen cellNum cellDen s C
      hnum_id hden_id hupper_cell hupper_cem hden_pos
  filter_upwards [hlow, hupp] with x hlowx huppx
  exact ⟨hlowx, huppx⟩

end VPSP.N3FiniteHeadRatioInterval20260926

#print axioms VPSP.N3FiniteHeadRatioInterval20260926.ratio_mem_Icc_of_finite_head_termwise_bounds
