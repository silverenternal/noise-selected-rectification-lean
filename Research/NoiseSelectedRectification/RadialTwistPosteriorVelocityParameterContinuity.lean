import Research.NoiseSelectedRectification.RadialTwistPosteriorDenominatorParameterContinuity
import Research.NoiseSelectedRectification.RadialTwistPosteriorNumeratorParameterContinuity

/-!
# Joint parameter continuity of the actual posterior velocity

The full numerator and real denominator are already proved jointly continuous
by source-level dominated convergence.  Here they are assembled through the
actual `posteriorVelocity` definition.  Strict positivity of the genuine
denominator supplies the nonvanishing condition for reciprocal continuity;
no quotient-regularity assumption is introduced.
-/

namespace VPSP.RadialTwistPosteriorVelocityParameterContinuity

open Set Topology
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.PosteriorMultibranchQuotient
open VPSP.RadialTwistPosteriorDenominatorParameterContinuity
open VPSP.RadialTwistPosteriorNumeratorParameterContinuity

noncomputable section

/-- Parameter order is `noise × (time × observation)`. -/
abbrev PosteriorParameter := ℝ × (ℝ × (ℝ × ℝ))

def parameterizedPosteriorVelocity (κ : ℝ)
    (p : PosteriorParameter) : ℝ × ℝ :=
  posteriorVelocity κ p.1 p.2.1 p.2.2

/-- The reciprocal of the actual full denominator is jointly continuous at
every physical preterminal parameter point. -/
theorem continuousAt_inverse_parameterizedPosteriorDenominator
    {κ : ℝ} {p : PosteriorParameter}
    (hc : 0 < p.1) (ht : p.2.1 < 1) :
    ContinuousAt (fun q : PosteriorParameter =>
      (posteriorDenominatorReal κ q.1 q.2.1 q.2.2)⁻¹) p := by
  have hden := parameterizedPosteriorDenominator_continuousAt
    (κ := κ) hc ht
  have hden_ne : posteriorDenominatorReal κ p.1 p.2.1 p.2.2 ≠ 0 :=
    ne_of_gt (posteriorDenominatorReal_pos hc ht p.2.2)
  exact hden.inv₀ hden_ne

/-- Joint continuity of the actual full posterior quotient.  Numerator and
denominator continuity come from their source integrals, while denominator
strict positivity is discharged pointwise from the positive Gaussian
likelihood. -/
theorem parameterizedPosteriorVelocity_continuousAt
    {κ : ℝ} {p : PosteriorParameter}
    (hc : 0 < p.1) (ht : p.2.1 < 1) :
    ContinuousAt (parameterizedPosteriorVelocity κ) p := by
  have hnumerator := continuousAt_posteriorNumerator_parameter
    κ hc ht
  have hinverse := continuousAt_inverse_parameterizedPosteriorDenominator
    (κ := κ) hc ht
  unfold parameterizedPosteriorVelocity posteriorVelocity branchVelocity
  exact hinverse.smul hnumerator

/-- Joint continuity throughout the complete physical positive-noise,
preterminal parameter region. -/
theorem parameterizedPosteriorVelocity_continuousOn_physical
    (κ : ℝ) :
    ContinuousOn (parameterizedPosteriorVelocity κ)
      {p : PosteriorParameter | 0 < p.1 ∧ p.2.1 < 1} := by
  intro p hp
  exact (parameterizedPosteriorVelocity_continuousAt
    (κ := κ) hp.1 hp.2).continuousWithinAt

/-- Compact cylinders are immediate restrictions of the physical-region
continuity theorem. -/
theorem parameterizedPosteriorVelocity_continuousOn_cylinder
    {κ c0 c1 T R : ℝ} (hc0 : 0 < c0) (hT : T < 1) :
    ContinuousOn (parameterizedPosteriorVelocity κ)
      (denominatorParameterCylinder c0 c1 T R) := by
  intro p hp
  exact (parameterizedPosteriorVelocity_continuousAt
    (κ := κ) (hc0.trans_le hp.1.1) (hp.2.1.2.trans_lt hT)).continuousWithinAt

end

end VPSP.RadialTwistPosteriorVelocityParameterContinuity

#print axioms VPSP.RadialTwistPosteriorVelocityParameterContinuity.continuousAt_inverse_parameterizedPosteriorDenominator
#print axioms VPSP.RadialTwistPosteriorVelocityParameterContinuity.parameterizedPosteriorVelocity_continuousAt
#print axioms VPSP.RadialTwistPosteriorVelocityParameterContinuity.parameterizedPosteriorVelocity_continuousOn_physical
#print axioms VPSP.RadialTwistPosteriorVelocityParameterContinuity.parameterizedPosteriorVelocity_continuousOn_cylinder
