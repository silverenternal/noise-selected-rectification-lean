import Research.NoiseSelectedRectification.N3PureDimensionalFiniteHeadBridge20260926

/-!
# N3 cemetery observable squeeze

A finite-head assembly needs a cemetery observable estimate in addition to a
scalar mass tail.  This file supplies the exact order-theoretic adapter: an
eventual nonnegative cemetery term dominated by an omitted observable, whose
limit is zero, itself tends to zero.  The domination and omitted limit remain
caller hypotheses; no physical transport is inferred.
-/
namespace VPSP.N3CemeteryObservableSqueeze20260926

open Filter Topology

/-- Eventual nonnegative domination by a vanishing omitted observable forces
    the cemetery observable to vanish. -/
theorem tendsto_cemetery_zero_of_eventual_observable_domination
    (cemetery omitted : ℝ → ℝ)
    (hdom : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ cemetery e ∧ cemetery e ≤ omitted e)
    (homitted : Tendsto omitted (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))) :
    Tendsto cemetery (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  exact squeeze_zero' (hdom.mono (fun e h => h.1))
    (hdom.mono (fun e h => h.2)) homitted

end VPSP.N3CemeteryObservableSqueeze20260926

#print axioms VPSP.N3CemeteryObservableSqueeze20260926.tendsto_cemetery_zero_of_eventual_observable_domination
