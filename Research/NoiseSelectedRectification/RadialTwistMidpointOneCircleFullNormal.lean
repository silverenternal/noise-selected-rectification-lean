import Research.NoiseSelectedRectification.RadialTwistMidpointOneCircleGaussianScaling
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Full normal integral of one midpoint caustic circle

This file removes the fixed rescaled-normal cutoff from the *limiting* profile
of one positive-radius caustic circle.  It evaluates the resulting Gaussian
integral independently, so the proposed circle coefficient is checked before
any sum over caustic radii.

It does not yet prove a uniform tail estimate for the prelimit likelihood,
control the complement of a physical tube, or interchange the refresh limit
with the caustic-circle series.
-/

namespace VPSP.RadialTwistMidpointOneCircleFullNormal

open Filter Topology Set MeasureTheory
open VPSP.RadialTwistMidpointPosteriorVelocity
open VPSP.RadialTwistMidpointOneCircleGaussianScaling

noncomputable section

/-- The limiting normal profile on one circle; the angular variable has
already disappeared by rotation symmetry. -/
def oneCircleNormalLimitProfile (κ r u : ℝ) : ℝ :=
  oneCircleLimitIntegrand κ r (0, u)

/-- Exact full-normal coefficient before multiplying by the angular length
`2π`. -/
def oneCircleFullNormalCoefficient (κ r : ℝ) : ℝ :=
  (2 / Real.pi) * ((2 * Real.pi)⁻¹ * Real.exp (-(r ^ 2) / 2) * r) *
    Real.sqrt (Real.pi / (2 * κ ^ 2 * r ^ 4))

/-- The candidate contribution of one complete angular period after the
normal cutoff has been removed. -/
def oneCircleFullTubeCoefficient (κ r : ℝ) : ℝ :=
  (2 * Real.pi) * oneCircleFullNormalCoefficient κ r

/-- The Morse--Bott/Laplace coefficient proposed in the handwritten
blueprint, expressed using the source radial density. -/
def candidateOneCircleCoefficient (κ r : ℝ) : ℝ :=
  2 * Real.sqrt (2 * Real.pi) *
    ((2 * Real.pi)⁻¹ * Real.exp (-(r ^ 2) / 2)) / (κ * r)

theorem oneCircleNormalLimitProfile_eq_gaussian (κ r u : ℝ) :
    oneCircleNormalLimitProfile κ r u =
      ((2 / Real.pi) *
        ((2 * Real.pi)⁻¹ * Real.exp (-(r ^ 2) / 2) * r)) *
        Real.exp (-(2 * κ ^ 2 * r ^ 4) * u ^ 2) := by
  unfold oneCircleNormalLimitProfile oneCircleLimitIntegrand
  ring_nf

theorem integrable_oneCircleNormalLimitProfile
    {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    Integrable (oneCircleNormalLimitProfile κ r) volume := by
  rw [show oneCircleNormalLimitProfile κ r = fun u : ℝ =>
      ((2 / Real.pi) *
        ((2 * Real.pi)⁻¹ * Real.exp (-(r ^ 2) / 2) * r)) *
        Real.exp (-(2 * κ ^ 2 * r ^ 4) * u ^ 2) by
    funext u
    exact oneCircleNormalLimitProfile_eq_gaussian κ r u]
  exact (integrable_exp_neg_mul_sq (by positivity :
    0 < 2 * κ ^ 2 * r ^ 4)).const_mul _

/-- Independent exact evaluation of the full normal Gaussian integral. -/
theorem integral_oneCircleNormalLimitProfile
    (κ r : ℝ) :
    (∫ u : ℝ, oneCircleNormalLimitProfile κ r u ∂volume) =
      oneCircleFullNormalCoefficient κ r := by
  rw [show oneCircleNormalLimitProfile κ r = fun u : ℝ =>
      ((2 / Real.pi) *
        ((2 * Real.pi)⁻¹ * Real.exp (-(r ^ 2) / 2) * r)) *
        Real.exp (-(2 * κ ^ 2 * r ^ 4) * u ^ 2) by
    funext u
    exact oneCircleNormalLimitProfile_eq_gaussian κ r u]
  rw [integral_const_mul, integral_gaussian]
  rfl

theorem sqrt_normal_variance_identity
    {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    Real.sqrt (Real.pi / (2 * κ ^ 2 * r ^ 4)) =
      Real.sqrt (2 * Real.pi) / (2 * κ * r ^ 2) := by
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (div_nonneg Real.pi_pos.le (by positivity))]
  rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)]
  field_simp [ne_of_gt hκ, ne_of_gt hr, Real.pi_ne_zero]

/-- The independently integrated full-normal/full-angle coefficient agrees
exactly with the candidate normalization from the blueprint. -/
theorem oneCircleFullTubeCoefficient_eq_candidate
    {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    oneCircleFullTubeCoefficient κ r =
      candidateOneCircleCoefficient κ r := by
  unfold oneCircleFullTubeCoefficient oneCircleFullNormalCoefficient
    candidateOneCircleCoefficient
  rw [sqrt_normal_variance_identity hκ hr]
  field_simp [ne_of_gt hκ, ne_of_gt hr, Real.pi_ne_zero]

/-- The symmetric normal windows exhaust the exact full-normal coefficient.
This is a limiting-profile tail theorem, not yet a prelimit uniform-tail
estimate. -/
theorem tendsto_integral_oneCircleNormalLimitProfile_Icc
    {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    Tendsto
      (fun U : ℝ => ∫ u in Icc (-U) U,
        oneCircleNormalLimitProfile κ r u ∂volume)
      atTop (𝓝 (oneCircleFullNormalCoefficient κ r)) := by
  let f : ℝ → ℝ := oneCircleNormalLimitProfile κ r
  have hf : Integrable f volume :=
    integrable_oneCircleNormalLimitProfile hκ hr
  have hmeas : ∀ᶠ U : ℝ in atTop,
      AEStronglyMeasurable ((Icc (-U) U).indicator f) volume := by
    filter_upwards with U
    exact hf.aestronglyMeasurable.indicator measurableSet_Icc
  have hbound : ∀ᶠ U : ℝ in atTop,
      ∀ᵐ u ∂volume, ‖(Icc (-U) U).indicator f u‖ ≤ ‖f u‖ := by
    filter_upwards with U
    exact Filter.Eventually.of_forall fun u => norm_indicator_le_norm_self f u
  have hpointwise : ∀ᵐ u ∂volume,
      Tendsto (fun U : ℝ => (Icc (-U) U).indicator f u)
        atTop (𝓝 (f u)) := by
    exact Filter.Eventually.of_forall fun u => by
      apply tendsto_atTop_of_eventually_const (i₀ := |u|)
      intro U hU
      rw [Set.indicator_of_mem]
      exact abs_le.mp hU
  have hdom := tendsto_integral_filter_of_dominated_convergence
    (fun u : ℝ => ‖f u‖) hmeas hbound hf.norm hpointwise
  have hfull : (∫ u : ℝ, f u ∂volume) =
      oneCircleFullNormalCoefficient κ r := by
    simpa [f] using integral_oneCircleNormalLimitProfile κ r
  rw [hfull] at hdom
  simpa [f, integral_indicator measurableSet_Icc] using hdom

end

end VPSP.RadialTwistMidpointOneCircleFullNormal

#print axioms VPSP.RadialTwistMidpointOneCircleFullNormal.integrable_oneCircleNormalLimitProfile
#print axioms VPSP.RadialTwistMidpointOneCircleFullNormal.integral_oneCircleNormalLimitProfile
#print axioms VPSP.RadialTwistMidpointOneCircleFullNormal.oneCircleFullTubeCoefficient_eq_candidate
#print axioms VPSP.RadialTwistMidpointOneCircleFullNormal.tendsto_integral_oneCircleNormalLimitProfile_Icc
