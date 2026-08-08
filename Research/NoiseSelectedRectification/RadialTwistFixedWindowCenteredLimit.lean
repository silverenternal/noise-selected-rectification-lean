import Research.NoiseSelectedRectification.RadialTwistFixedWindowPosteriorLimit
import Research.NoiseSelectedRectification.RadialTwistLinearizedOddCancellation

/-!
# Fixed-window centred posterior cancellation

Dominated convergence identifies the fixed-window local centred numerator
with its linearized integral.  Central symmetry makes that integral vanish
exactly.  This file composes the two facts without claiming that a fixed
window already captures the complete core denominator.
-/

namespace VPSP.RadialTwistFixedWindowCenteredLimit

open Set MeasureTheory Filter Topology
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistLocalPosteriorRescaling
open VPSP.RadialTwistFixedWindowPosteriorLimit
open VPSP.RadialTwistLinearizedOddCancellation
open VPSP.TranslatedDilatedGaussianMass

noncomputable section

/-- On every fixed symmetric chart with a certified derivative bound, the
rescaled local numerator centred by the base drift tends to zero. -/
theorem centeredRescaledLocalCorePosteriorNumerator_tendsto_zero
    {c R M : ℝ} (hc : 0 < c) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (κ : ℝ) (x0 : ℝ × ℝ)
    (hderiv : ∀ z ∈ Metric.closedBall x0 R,
      ‖affineRadialTwistDerivative κ z‖ ≤ M) :
    Tendsto
      (fun ε : ℝ =>
        rescaledLocalCorePosteriorNumerator κ c ε x0 R -
          rescaledLocalCorePosteriorDenominator κ c ε x0 R •
            terminalBaseDrift κ c x0)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 0) := by
  have hlimit := centeredRescaledLocalCorePosteriorNumerator_tendsto
    hc hR hM κ x0 hderiv
  have hzero :
      (∫ ξ in xiBox R,
        terminalLocalBoundaryLayerWeight κ c x0 ξ •
          affineRadialTwistDerivative κ x0 ξ ∂volume) = 0 := by
    simpa [terminalLocalBoundaryLayerWeight] using
      integral_affineRadialTwistDerivative_profile_eq_zero κ c R x0
  simpa [hzero] using hlimit

end

end VPSP.RadialTwistFixedWindowCenteredLimit

#print axioms VPSP.RadialTwistFixedWindowCenteredLimit.centeredRescaledLocalCorePosteriorNumerator_tendsto_zero
