import Research.NoiseSelectedRectification.RadialTwistBalancedPhaseGeometry
import Research.NoiseSelectedRectification.RadialTwistPosteriorVelocityGrowth
import Research.NoiseSelectedRectification.PosteriorWeightedSeparationGate

/-!
# Genuine good-phase posterior numerator tail

The good half-angle phase recovers coercivity even on the balance surface.
This file converts that geometric fact into a fixed-cutoff separation and an
actual likelihood-weighted source-first-moment integral bound.  The remaining
covering lemma must show that the complement of the chosen caustic tubes lies
in this good-phase set.
-/

namespace VPSP.RadialTwistBalancedGoodPhaseNumerator

open Set MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedCoercivity
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPosteriorVelocityGrowth
open VPSP.PosteriorSeparationGate
open VPSP.OUPosteriorBoundaryLayer
open VPSP.PosteriorWeightedSeparationGate
open VPSP.RadialTwistBalancedPhaseGeometry

noncomputable section

def goodPhaseSourceSet (kappa sigma : ℝ) : Set (ℝ × ℝ) :=
  {x | goodHalfAnglePhase kappa sigma x}

def goodPhaseOuterSourceSet (kappa sigma R : ℝ) : Set (ℝ × ℝ) :=
  goodPhaseSourceSet kappa sigma ∩ {x | R < ‖x‖}

theorem measurableSet_goodPhaseSourceSet (kappa sigma : ℝ) :
    MeasurableSet (goodPhaseSourceSet kappa sigma) := by
  unfold goodPhaseSourceSet goodHalfAnglePhase
  exact (isClosed_le continuous_const (by
    unfold affineProfile radiusSquared
    fun_prop)).measurableSet

theorem measurableSet_goodPhaseOuterSourceSet (kappa sigma R : ℝ) :
    MeasurableSet (goodPhaseOuterSourceSet kappa sigma R) := by
  unfold goodPhaseOuterSourceSet
  exact (measurableSet_goodPhaseSourceSet kappa sigma).inter
    (isOpen_lt continuous_const continuous_norm).measurableSet

/-- A fixed source cutoff turns the good-phase coercivity into one fixed
likelihood separation, suitable for integration. -/
theorem goodPhase_fixedCutoff_separation
    {kappa c t sigma R : ℝ}
    (hc1 : c ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hsigma : 0 ≤ sigma) (hR : 0 ≤ R) {x z : ℝ × ℝ}
    (hgood : x ∈ goodPhaseSourceSet kappa sigma)
    (houter : R ≤ ‖x‖)
    (htarget : 2 * ‖z‖ ≤
      Real.sqrt (2 * contractedIdentityCoefficient c t * t) * sigma * R) :
    (Real.sqrt (2 * contractedIdentityCoefficient c t * t) * sigma * R / 2) ^ 2 ≤
      radiusSquared (z - ouContractedInterpolation kappa c t x) := by
  have hlambda : 0 ≤
      Real.sqrt (2 * contractedIdentityCoefficient c t * t) * sigma := by
    have ha := contractedIdentityCoefficient_nonneg hc1 ht0 ht1
    positivity
  have htarget' : 2 * ‖z‖ ≤
      Real.sqrt (2 * contractedIdentityCoefficient c t * t) * sigma * ‖x‖ := by
    exact htarget.trans (mul_le_mul_of_nonneg_left houter hlambda)
  have hsep := goodHalfAnglePhase_tail_separation
    hc1 ht0 ht1 hsigma hgood htarget'
  have hscale :
      Real.sqrt (2 * contractedIdentityCoefficient c t * t) * sigma * R / 2 ≤
        Real.sqrt (2 * contractedIdentityCoefficient c t * t) * sigma * ‖x‖ / 2 := by
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left houter hlambda) (by norm_num)
  have hleft0 : 0 ≤
      Real.sqrt (2 * contractedIdentityCoefficient c t * t) * sigma * R / 2 := by
    positivity
  have hright0 : 0 ≤
      Real.sqrt (2 * contractedIdentityCoefficient c t * t) * sigma * ‖x‖ / 2 := by
    positivity
  exact ((sq_le_sq₀ hleft0 hright0).2 hscale).trans hsep

/-- Actual unnormalized posterior source first moment on the good-phase outer
set.  No denominator or inverse map enters this estimate. -/
theorem setIntegral_goodPhaseOuter_weighted_norm_le
    {kappa c t sigma R : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hsigma : 0 ≤ sigma) (hR : 0 ≤ R) (z : ℝ × ℝ)
    (htarget : 2 * ‖z‖ ≤
      Real.sqrt (2 * contractedIdentityCoefficient c t * t) * sigma * R) :
    (∫ x in goodPhaseOuterSourceSet kappa sigma R,
        ‖x‖ * additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation kappa c t x) z
          ∂standardGaussianMeasure) ≤
      posteriorKernelReal c t
          ((Real.sqrt (2 * contractedIdentityCoefficient c t * t) * sigma * R / 2) ^ 2) *
        standardGaussianProductNormFirstMoment := by
  let delta :=
    (Real.sqrt (2 * contractedIdentityCoefficient c t * t) * sigma * R / 2) ^ 2
  let Q := posteriorKernelReal c t delta
  let s := goodPhaseOuterSourceSet kappa sigma R
  have hleft : IntegrableOn (fun x : ℝ × ℝ =>
      ‖x‖ * additiveGaussianKernelReal (ouPosteriorVariance c t)
        (ouContractedInterpolation kappa c t x) z) s standardGaussianMeasure :=
    (posteriorSourceFirstMoment_integrable (κ := kappa) hc ht1 z).integrableOn
  have hright : IntegrableOn (fun x : ℝ × ℝ => Q * ‖x‖)
      s standardGaussianMeasure :=
    (standardGaussianProductNormFirstMoment_integrable.const_mul Q).integrableOn
  have hpoint : ∀ x ∈ s,
      ‖x‖ * additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation kappa c t x) z ≤ Q * ‖x‖ := by
    intro x hx
    have hsep := goodPhase_fixedCutoff_separation
      hc1 ht0 ht1.le hsigma hR hx.1 hx.2.le htarget
    have hkernel := additiveGaussianKernelReal_le_of_separation
      hc ht1 hsep
    simpa [Q, delta, mul_comm] using
      (mul_le_mul_of_nonneg_left hkernel (norm_nonneg x))
  have hset :
      (∫ x in s,
          ‖x‖ * additiveGaussianKernelReal (ouPosteriorVariance c t)
            (ouContractedInterpolation kappa c t x) z
            ∂standardGaussianMeasure) ≤
        ∫ x in s, Q * ‖x‖ ∂standardGaussianMeasure :=
    setIntegral_mono_on hleft hright
      (measurableSet_goodPhaseOuterSourceSet kappa sigma R) hpoint
  have hfull :
      (∫ x in s, ‖x‖ ∂standardGaussianMeasure) ≤
        standardGaussianProductNormFirstMoment :=
    setIntegral_le_integral standardGaussianProductNormFirstMoment_integrable
      (Filter.Eventually.of_forall fun x => norm_nonneg x)
  calc
    (∫ x in goodPhaseOuterSourceSet kappa sigma R,
        ‖x‖ * additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation kappa c t x) z
          ∂standardGaussianMeasure) ≤
        ∫ x in s, Q * ‖x‖ ∂standardGaussianMeasure := by
      simpa [s] using hset
    _ = Q * (∫ x in s, ‖x‖ ∂standardGaussianMeasure) := by
      rw [integral_const_mul]
    _ ≤ Q * standardGaussianProductNormFirstMoment := by
      exact mul_le_mul_of_nonneg_left hfull
        (posteriorKernelReal_pos hc ht1).le
    _ = _ := by rfl

end

end VPSP.RadialTwistBalancedGoodPhaseNumerator

#print axioms VPSP.RadialTwistBalancedGoodPhaseNumerator.goodPhase_fixedCutoff_separation
#print axioms VPSP.RadialTwistBalancedGoodPhaseNumerator.setIntegral_goodPhaseOuter_weighted_norm_le
