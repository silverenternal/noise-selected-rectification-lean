import Research.NoiseSelectedRectification.RadialTwistPosteriorFixedRefreshDerivativeTail

/-!
# Local integrability of the fixed-refresh Gaussian divergence

This file records the direct `L¹` consequence of the already certified compact
ball `L²` divergence bound.  It is a bookkeeping atom for later weak-source
arguments; it makes no global or zero-refresh claim.
-/

namespace VPSP.RadialTwistPosteriorFixedRefreshDivergenceLocalIntegrable

open Set Metric MeasureTheory
open scoped NNReal ENNReal
open VPSP.RadialTwistPosteriorFixedRefreshDerivativeTail
open VPSP.GaussianRadialTwistDifferential

noncomputable section

theorem posteriorVelocityCoordinateDivergence_integrable_closedBall
    {κ c t R : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (z : ℝ × ℝ) :
    Integrable (posteriorVelocityCoordinateDivergence κ c t)
      (standardGaussianMeasure.restrict (closedBall z R)) := by
  obtain ⟨K, hbound, htwo⟩ :=
    exists_posteriorVelocityCoordinateDivergence_memLp_two_closedBall
      (κ := κ) hc hc1 ht0 ht1 z
  exact memLp_one_iff_integrable.mp
    (htwo.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))

end
end VPSP.RadialTwistPosteriorFixedRefreshDivergenceLocalIntegrable

#print axioms
  VPSP.RadialTwistPosteriorFixedRefreshDivergenceLocalIntegrable.posteriorVelocityCoordinateDivergence_integrable_closedBall
