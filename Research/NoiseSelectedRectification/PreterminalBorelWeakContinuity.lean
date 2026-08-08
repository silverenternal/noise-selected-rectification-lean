import Research.NoiseSelectedRectification.NonlinearConditionalVelocityPairing
import Research.NoiseSelectedRectification.CalibratedPosteriorAction

/-!
# Preterminal Borel weak continuity equation

The fixed-time conditional-expectation identity can be expressed using the
explicit full-branch posterior quotient on every compact strip `0 ≤ t ≤ T < 1`.
Unlike a family of selected conditional expectations, this quotient is jointly
continuous in `(t,z)` and its pullback has already been given a finite
spacetime action in `CalibratedPosteriorAction`.

The result here is deliberately preterminal and law-level. It supplies the
concrete Borel velocity needed by a later superposition-principle invocation;
it does not assert a deterministic regular Lagrangian flow or a terminal trace.
-/

namespace VPSP.PreterminalBorelWeakContinuity

open MeasureTheory Set
open VPSP.LawBasedOUEnergy
open VPSP.ConditionalVelocityContinuityEquation
open VPSP.JointConditionalVelocityRepresentative
open VPSP.NonlinearConditionalVelocityPairing

noncomputable section

namespace BoundedC1Test

/-- The nonlinear weak pairing against the explicit clipped, jointly Borel
posterior field. -/
def preterminalPairing (φ : VPSP.ConditionalVelocityContinuityEquation.BoundedC1Test)
    (κ c T t : ℝ) (ω : Sample) : ℝ :=
  φ.derivative (observation κ c t ω)
    (preterminalRepresentative κ c T (t, observation κ c t ω))

/-- On one physical time slice the explicit Borel field gives the same weak
pairing as the raw displacement. The proof composes the conditional pull-out
with M1 calibration; it does not choose a new conditional version. -/
theorem integral_rawPairing_eq_preterminalPairing
    (φ : VPSP.ConditionalVelocityContinuityEquation.BoundedC1Test)
    {κ c T t : ℝ} (hc : 0 < c) (hT : T < 1) (ht : t ∈ Icc 0 T) :
    (∫ ω : Sample,
      φ.rawPairing κ c t ω ∂sampleMeasure) =
      ∫ ω : Sample, preterminalPairing φ κ c T t ω ∂sampleMeasure := by
  rw [VPSP.NonlinearConditionalVelocityPairing.BoundedC1Test.integral_rawPairing_eq_conditionalVelocityPairing
    φ κ c t]
  apply integral_congr_ae
  have hcal := preterminalRepresentative_comp_observation_ae_eq_conditionalVelocity
    (κ := κ) hc hT ht
  filter_upwards [hcal] with ω hω
  simp only [preterminalPairing]
  rw [hω]

/-- Time-first nonlinear weak continuity equation driven by the explicit
jointly Borel preterminal field. The endpoint times are restricted to the
same compact strip so clipping is never used to alter the physical velocity. -/
theorem boundedC1_weak_continuity_equation_preterminal
    (φ : VPSP.ConditionalVelocityContinuityEquation.BoundedC1Test)
    {κ c T s t : ℝ} (hc : 0 < c) (hT : T < 1)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    (∫ ω : Sample, φ.toFun (observation κ c t ω) ∂sampleMeasure) -
      ∫ ω : Sample, φ.toFun (observation κ c s ω) ∂sampleMeasure =
      ∫ r in s..t, ∫ ω : Sample, preterminalPairing φ κ c T r ω ∂sampleMeasure := by
  rw [φ.boundedC1_raw_displacement_identity_swapped κ c s t]
  apply intervalIntegral.integral_congr
  intro r hr
  have hr_strip : r ∈ Icc 0 T := by
    rcases le_total s t with hst | hts
    · rw [uIcc_of_le hst] at hr
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2, hr.1, hr.2]
    · rw [uIcc_of_ge hts] at hr
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2, hr.1, hr.2]
  exact integral_rawPairing_eq_preterminalPairing φ hc hT hr_strip

/-- The observation-space velocity used above is jointly continuous on the
whole clipped extension; on the physical compact strip it is exactly the
calibrated full-branch posterior quotient. -/
theorem continuous_preterminal_velocity
    {κ c T : ℝ} (hc : 0 < c) (hT0 : 0 ≤ T) (hT : T < 1) :
    Continuous (preterminalRepresentative κ c T) :=
  continuous_preterminalRepresentative hc hT0 hT

end BoundedC1Test

end

end VPSP.PreterminalBorelWeakContinuity

#print axioms
  VPSP.PreterminalBorelWeakContinuity.BoundedC1Test.integral_rawPairing_eq_preterminalPairing
#print axioms
  VPSP.PreterminalBorelWeakContinuity.BoundedC1Test.boundedC1_weak_continuity_equation_preterminal
