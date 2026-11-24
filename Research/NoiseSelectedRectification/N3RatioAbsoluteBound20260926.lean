import Research.NoiseSelectedRectification.N3RatioDenominatorPositiveGate20260926

/-!
# N3 eventual absolute ratio bound

Once a finite-head denominator has a strictly positive limit, the ratio
middleware also supplies a uniform eventual absolute bound whenever the
numerator has a finite limit.  This is a small analytic adapter useful for
bounded-observable domination.  It contains no allocation/image or physical
transport assertion.
-/
namespace VPSP.N3RatioAbsoluteBound20260926

open Filter Topology

/-- A convergent numerator and a denominator converging to a positive value
give an eventual absolute bound for their quotient. -/
theorem eventually_abs_div_le_of_tendsto_pos
    {α : Type*} {l : Filter α}
    (num den : α → ℝ) (N D : ℝ)
    (hnum : Tendsto num l (𝓝 N))
    (hden : Tendsto den l (𝓝 D)) (hD : 0 < D) :
    ∀ᶠ x in l, |num x / den x| ≤ (|N| + 1) / (D / 2) := by
  have hnumabs : Tendsto (fun x => |num x|) l (𝓝 |N|) := hnum.abs
  have hnum_bound : ∀ᶠ x in l, |num x| < |N| + 1 := by
    have hgap : |N| < |N| + 1 := by linarith
    exact (tendsto_order.mp hnumabs).2 _ hgap
  have hden_floor : ∀ᶠ x in l, D / 2 < den x :=
    VPSP.N3RatioDenominatorPositiveGate20260926.eventually_denominator_ge_half_of_tendsto_pos
      den D hden hD
  filter_upwards [hnum_bound, hden_floor] with x hnumx hdenx
  have hden_pos : 0 < den x := lt_trans (by positivity) hdenx
  have hquot_nonneg : 0 ≤ |num x| / den x := div_nonneg (abs_nonneg _) hden_pos.le
  have hden_half_pos : 0 < D / 2 := by linarith
  have hdiv : |num x| / den x ≤ (|N| + 1) / (D / 2) := by
    exact div_le_div₀ (by positivity) hnumx.le hden_half_pos hdenx.le
  simpa [abs_div, abs_of_pos hden_pos] using hdiv

end VPSP.N3RatioAbsoluteBound20260926

#print axioms VPSP.N3RatioAbsoluteBound20260926.eventually_abs_div_le_of_tendsto_pos
