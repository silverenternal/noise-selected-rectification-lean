import Research.NoiseSelectedRectification.PreterminalWeakTimeIntegrability
import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
# Compactly-supported spatial test bridge

The M3 weak equation was first stated for an explicit bounded `C¹` structure.
This file proves that every genuinely compactly-supported `C¹` scalar test on
the Euclidean observation space canonically belongs to that structure.  The
value and derivative bounds are derived from compact support, rather than
inserted as additional assumptions.

This is the spatial part of the bridge to the time-dependent compact-test
formulation of the external superposition theorem.  The temporal product-rule
bridge remains a separate, stated M3 boundary.
-/

namespace VPSP.CompactlySupportedC1Bridge

open MeasureTheory Set
open VPSP.LawBasedOUEnergy
open VPSP.ConditionalVelocityContinuityEquation
open VPSP.PreterminalWeakTimeIntegrability
open VPSP.PreterminalWeakTimeIntegrability.BoundedC1Test
open VPSP.PreterminalBorelWeakContinuity.BoundedC1Test
open VPSP.JointConditionalVelocityRepresentative

noncomputable section

/-- A compactly-supported Euclidean `C¹` scalar test has exactly the bounded
value and bounded continuous derivative required by the internal M3 class. -/
def boundedC1TestOfCompactSupport (f : Point → ℝ)
    (hf : ContDiff ℝ 1 f) (hcompact : HasCompactSupport f) :
    VPSP.ConditionalVelocityContinuityEquation.BoundedC1Test where
  toFun := f
  derivative := fderiv ℝ f
  continuous_derivative := hf.continuous_fderiv one_ne_zero
  hasFDerivAt_toFun := fun _ => hf.differentiable_one.differentiableAt.hasFDerivAt
  bounded_toFun := hf.continuous.bounded_above_of_compact_support hcompact
  bounded_derivative :=
    (hf.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
      (hcompact.fderiv ℝ)

/-- The complete M3 law identity applies to every spatial compactly-supported
`C¹` test, with no boundedness hypotheses left to the caller. -/
theorem absolutelyContinuousOnInterval_compactlySupportedC1_lawTest
    (f : Point → ℝ) (hf : ContDiff ℝ 1 f) (hcompact : HasCompactSupport f)
    {κ c T : ℝ} (hc : 0 < c) (hT0 : 0 ≤ T) (hT : T < 1) :
    AbsolutelyContinuousOnInterval
      (fun r : ℝ => ∫ ω : Sample, f (observation κ c r ω) ∂sampleMeasure) 0 T := by
  change AbsolutelyContinuousOnInterval
    (lawTestIntegral
      (boundedC1TestOfCompactSupport f hf hcompact) κ c) 0 T
  exact absolutelyContinuousOnInterval_lawTestIntegral
    (boundedC1TestOfCompactSupport f hf hcompact) hc hT0 hT

/-- The nonlinear integrated continuity identity also specializes directly to
every compactly-supported spatial `C¹` test. -/
theorem compactlySupportedC1_weak_continuity_equation
    (f : Point → ℝ) (hf : ContDiff ℝ 1 f) (hcompact : HasCompactSupport f)
    {κ c T s t : ℝ} (hc : 0 < c) (hT : T < 1)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    (∫ ω : Sample, f (observation κ c t ω) ∂sampleMeasure) -
      ∫ ω : Sample, f (observation κ c s ω) ∂sampleMeasure =
      ∫ r in s..t, ∫ ω : Sample,
        fderiv ℝ f (observation κ c r ω)
          (preterminalRepresentative κ c T (r, observation κ c r ω)) ∂sampleMeasure := by
  exact boundedC1_weak_continuity_equation_preterminal
    (boundedC1TestOfCompactSupport f hf hcompact) hc hT hs ht

end

end VPSP.CompactlySupportedC1Bridge

#print axioms VPSP.CompactlySupportedC1Bridge.boundedC1TestOfCompactSupport
#print axioms VPSP.CompactlySupportedC1Bridge.absolutelyContinuousOnInterval_compactlySupportedC1_lawTest
#print axioms VPSP.CompactlySupportedC1Bridge.compactlySupportedC1_weak_continuity_equation
