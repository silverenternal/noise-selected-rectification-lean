import Research.NoiseSelectedRectification.ConditionalVelocityContinuityEquation

/-!
# G3-1 conditional-velocity replacement bridge

The preceding `boundedC1_raw_displacement_identity_swapped` is a genuine weak
transport identity on the Gaussian coupling, but its right hand side uses the
raw displacement.  This file isolates the exact remaining replacement needed
for a posterior PDE: an interval-a.e. equality between the conditional
velocity pairing and the raw pairing, together with interval integrability of
the former.  The theorem below performs only that replacement.  It does not
claim that the equality follows from fixed-time calibration, nor does it take
a small-noise limit.
-/

namespace VPSP.G3_1ConditionalVelocityWeakBridge

open MeasureTheory Set
open VPSP.ConditionalVelocityContinuityEquation
open VPSP.LawBasedOUEnergy

noncomputable section

open BoundedC1Test

def conditionalPairing (φ : BoundedC1Test) (κ c r : ℝ) : ℝ :=
  ∫ ω, φ.derivative (observation κ c r ω) (conditionalVelocity κ c r ω)
    ∂sampleMeasure

/-- If the conditional-velocity pairing agrees with the raw displacement
pairing for almost every time in the interval, then the nonlinear weak
continuity identity transfers from the coupling to the conditional velocity.
The `hcond_int` hypothesis records the finiteness obligation needed for an
actual weak PDE; it is deliberately not hidden in the replacement step. -/
theorem boundedC1_conditional_velocity_identity
    (φ : BoundedC1Test) (κ c s t : ℝ)
    (hcond_int : IntervalIntegrable (conditionalPairing φ κ c) volume s t)
    (hreplace : ∀ᵐ r ∂volume, r ∈ uIoc s t →
      conditionalPairing φ κ c r =
        ∫ ω, φ.rawPairing κ c r ω ∂sampleMeasure) :
    (∫ ω, φ.toFun (observation κ c t ω) ∂sampleMeasure) -
      ∫ ω, φ.toFun (observation κ c s ω) ∂sampleMeasure =
      ∫ r in s..t, conditionalPairing φ κ c r := by
  have hswap := φ.boundedC1_raw_displacement_identity_swapped κ c s t
  rw [hswap]
  symm
  exact intervalIntegral.integral_congr_ae hreplace

end

end VPSP.G3_1ConditionalVelocityWeakBridge

#print axioms
  VPSP.G3_1ConditionalVelocityWeakBridge.boundedC1_conditional_velocity_identity
