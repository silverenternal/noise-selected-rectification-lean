import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Noise-uniform weak source limit under explicit domination

This is an abstract bridge for G3-2.  It isolates exactly the hypotheses
needed to pass a weak (integrated) source through a noise sequence: eventual
strong measurability, one integrable noise-independent majorant, pointwise-a.e.
convergence, and convergence of the evidence denominator to a nonzero limit.
No NSR-S allocation, PDE identity, or small-noise estimate is inferred.
-/

namespace VPSP.P3NoiseUniformWeakSourceLimit

open Filter Topology MeasureTheory

noncomputable section

/-- Dominated convergence for normalized weak source integrals.  The source
integrand may already include the centered observable and the temporal
likelihood derivative; all noise dependence is explicit in `F` and `Z`.
The theorem is deliberately conditional so that the missing NSR-S domination
and source-identification estimates remain visible at the G3-2 gate. -/
theorem tendsto_normalized_weak_source
    {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι}
    [l.IsCountablyGenerated] {F : ι → α → ℝ} {f : α → ℝ}
    {Z : ι → ℝ} {z : ℝ} (bound : α → ℝ)
    (hFmeas : ∀ᶠ n in l, AEStronglyMeasurable (F n) μ)
    (hbound : ∀ᶠ n in l, ∀ᵐ x ∂μ, ‖F n x‖ ≤ bound x)
    (hbound_int : Integrable bound μ)
    (hF_lim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) l (𝓝 (f x)))
    (hZ_lim : Tendsto Z l (𝓝 z)) (hz : z ≠ 0) :
    Tendsto (fun n => (∫ x, F n x ∂μ) / Z n) l
      (𝓝 ((∫ x, f x ∂μ) / z)) := by
  have hI : Tendsto (fun n => ∫ x, F n x ∂μ) l (𝓝 (∫ x, f x ∂μ)) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
      hFmeas hbound hbound_int hF_lim
  exact hI.div hZ_lim hz

end

end VPSP.P3NoiseUniformWeakSourceLimit

#print axioms VPSP.P3NoiseUniformWeakSourceLimit.tendsto_normalized_weak_source
