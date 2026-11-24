import Research.NoiseSelectedRectification.N3RatioAbsoluteBound20260926

/-!
# N3 vanishing numerator ratio adapter

A cemetery or omitted observable often has a numerator which vanishes after
rescaling, while the assembled evidence denominator has a positive limit.  This
file records the exact analytic implication that the normalized observable
ratio then vanishes.  It is independent of allocation/image transport and
keeps the positive-denominator hypothesis explicit.
-/
namespace VPSP.N3RatioVanishingNumerator20260926

open Filter Topology

/-- A vanishing numerator divided by a denominator converging to a positive
    limit converges to zero. -/
theorem tendsto_div_zero_of_tendsto_zero_of_tendsto_pos
    {α : Type*} {l : Filter α}
    (num den : α → ℝ) (D : ℝ)
    (hnum : Tendsto num l (𝓝 0))
    (hden : Tendsto den l (𝓝 D)) (hD : 0 < D) :
    Tendsto (fun x => num x / den x) l (𝓝 0) := by
  have hzero : D ≠ (0 : ℝ) := ne_of_gt hD
  change Tendsto (num / den) l (𝓝 0)
  simpa [zero_div] using hnum.div hden hzero

/-- The same conclusion after a bounded scalar multiplier on the numerator. -/
theorem tendsto_const_mul_div_zero_of_tendsto_zero_of_tendsto_pos
    {α : Type*} {l : Filter α}
    (c : ℝ) (num den : α → ℝ) (D : ℝ)
    (hnum : Tendsto num l (𝓝 0))
    (hden : Tendsto den l (𝓝 D)) (hD : 0 < D) :
    Tendsto (fun x => c * num x / den x) l (𝓝 0) := by
  have hmul : Tendsto (fun x => c * num x) l (𝓝 (c * 0)) :=
    tendsto_const_nhds.mul hnum
  have hratio := tendsto_div_zero_of_tendsto_zero_of_tendsto_pos
    (fun x => c * num x) den D (by simpa using hmul) hden hD
  simpa using hratio

end VPSP.N3RatioVanishingNumerator20260926

#print axioms VPSP.N3RatioVanishingNumerator20260926.tendsto_div_zero_of_tendsto_zero_of_tendsto_pos
#print axioms VPSP.N3RatioVanishingNumerator20260926.tendsto_const_mul_div_zero_of_tendsto_zero_of_tendsto_pos
