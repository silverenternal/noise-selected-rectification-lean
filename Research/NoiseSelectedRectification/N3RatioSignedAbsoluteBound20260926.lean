import Research.NoiseSelectedRectification.N3RatioAbsoluteBound20260926

/-!
# N3 sign-agnostic eventual ratio bound

The posterior denominator is normally nonnegative, but a few algebraic caller
interfaces expose a signed denominator before the final positivity proof.  This
module records the exact analytic adapter: a nonzero signed limit still gives a
uniform eventual bound for the absolute quotient.  It is independent of any
allocation, image, or physical transport claim.
-/
namespace VPSP.N3RatioSignedAbsoluteBound20260926

open Filter Topology

/-- A quotient with a denominator converging to a nonzero (possibly signed)
limit has an eventual absolute bound. -/
theorem eventually_abs_div_le_of_tendsto_ne_zero
    {α : Type*} {l : Filter α}
    (num den : α → ℝ) (N D : ℝ)
    (hnum : Tendsto num l (𝓝 N))
    (hden : Tendsto den l (𝓝 D)) (hD : D ≠ 0) :
    ∀ᶠ x in l, |num x / den x| ≤ (|N| + 1) / (|D| / 2) := by
  have hnumabs : Tendsto (fun x => |num x|) l (𝓝 |N|) := hnum.abs
  have hnum_bound : ∀ᶠ x in l, |num x| < |N| + 1 := by
    have hgap : |N| < |N| + 1 := by linarith
    exact (tendsto_order.mp hnumabs).2 _ hgap
  have hdenabs : Tendsto (fun x => |den x|) l (𝓝 |D|) := hden.abs
  have hDabs : 0 < |D| := abs_pos.mpr hD
  have hden_floor : ∀ᶠ x in l, |D| / 2 < |den x| := by
    have hhalf : |D| / 2 < |D| := by linarith
    exact (tendsto_order.mp hdenabs).1 _ hhalf
  filter_upwards [hnum_bound, hden_floor] with x hnumx hdenx
  have hden_pos : 0 < |den x| := lt_trans (by positivity) hdenx
  have hquot_nonneg : 0 ≤ |num x| / |den x| := div_nonneg (abs_nonneg _) hden_pos.le
  have hden_half_pos : 0 < |D| / 2 := by linarith
  have hdiv : |num x| / |den x| ≤ (|N| + 1) / (|D| / 2) := by
    exact div_le_div₀ (by positivity) hnumx.le hden_half_pos hdenx.le
  simpa [abs_div] using hdiv

end VPSP.N3RatioSignedAbsoluteBound20260926

#print axioms VPSP.N3RatioSignedAbsoluteBound20260926.eventually_abs_div_le_of_tendsto_ne_zero
