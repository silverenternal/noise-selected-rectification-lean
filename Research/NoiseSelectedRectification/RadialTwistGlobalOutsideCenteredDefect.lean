import Research.NoiseSelectedRectification.RadialTwistGlobalOutsideNumerator
import Research.NoiseSelectedRectification.RadialTwistGlobalOutsideDenominator
import Research.NoiseSelectedRectification.RadialTwistLocalPosteriorRescaling

/-!
# Vanishing complete outside centred defect

The outside numerator and denominator both vanish at the contracted centre of
a strict-core interior point.  Combining them before division proves that the
outside contribution to the centred full posterior quotient vanishes.  This
is the stable form needed when the outside branch quotient itself is badly
conditioned or undefined in the limit.
-/

namespace VPSP.RadialTwistGlobalOutsideCenteredDefect

open Filter Topology Set
open VPSP.GaussianRadialTwist
open VPSP.RadialTwistCoreInjectivity
open VPSP.RadialTwistCoreInteriorMargin
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoiseNumerator
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistGlobalOutsideNumerator
open VPSP.RadialTwistGlobalOutsideDenominator
open VPSP.RadialTwistLocalPosteriorRescaling

noncomputable section

/-- The complete outside centred numerator tends to zero without ever forming
the outside posterior velocity. -/
theorem outsideCenteredDefect_tendsto_zero_at_contractedCentre
    {κ α c Q δ : ℝ} {x0 : ℝ × ℝ}
    (hQdef : Q = coreThreshold κ α)
    (hQδ : 0 ≤ Q - δ) (hδ : 0 < δ)
    (hc : 0 < c) (hc1 : c ≤ 1)
    (hmargin : radiusSquared x0 ≤ Q - δ) :
    Tendsto
      (fun ε : ℝ =>
        outsidePosteriorNumerator κ α c (1 - ε)
            (ouContractedInterpolation κ c (1 - ε) x0) -
          outsidePosteriorDenominatorReal κ α c (1 - ε)
              (ouContractedInterpolation κ c (1 - ε) x0) •
            terminalBaseDrift κ c x0)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 0) := by
  have hnum := outsidePosteriorNumerator_tendsto_zero_at_contractedCentre
    hQdef hQδ hδ hc hc1 hmargin
  have hden :=
    outsidePosteriorDenominatorReal_tendsto_zero_at_contractedCentre
      hQdef hQδ hδ hc hc1 hmargin
  have hscaled : Tendsto
      (fun ε : ℝ =>
        outsidePosteriorDenominatorReal κ α c (1 - ε)
            (ouContractedInterpolation κ c (1 - ε) x0) •
          terminalBaseDrift κ c x0)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 0) := by
    simpa using hden.smul_const (terminalBaseDrift κ c x0)
  simpa using hnum.sub hscaled

end


end VPSP.RadialTwistGlobalOutsideCenteredDefect

#print axioms VPSP.RadialTwistGlobalOutsideCenteredDefect.outsideCenteredDefect_tendsto_zero_at_contractedCentre
