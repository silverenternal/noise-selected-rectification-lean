import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Research.NoiseSelectedRectification.P1IntrinsicTubeBudget

/-!
# Normalized one-dimensional Gaussian profiles for tube charts

This module supplies the analytic normal-coordinate object used by the P1
tube budget.  It is intentionally separate from a chart construction: a
chart must still prove its own measurability, Jacobian estimate, and change
of variables.  Once those facts yield a pointwise bound by a normalized
Gaussian profile, the existing intrinsic tube certificate can consume it
without inserting another chart-indexed majorant.
-/

namespace VPSP.P1GaussianNormalProfile

open MeasureTheory
open VPSP.P1IntrinsicTubeBudget

noncomputable section

/-- The normalized real Gaussian profile with quadratic coefficient `b`.
For `b > 0` its Lebesgue integral is exactly one. -/
def normalizedGaussianProfile (b u : ℝ) : ℝ :=
  Real.sqrt (b / Real.pi) * Real.exp (-b * u ^ 2)

theorem normalizedGaussianProfile_nonneg (b u : ℝ) :
    0 ≤ normalizedGaussianProfile b u := by
  unfold normalizedGaussianProfile
  exact mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)

theorem integrable_normalizedGaussianProfile {b : ℝ} (hb : 0 < b) :
    Integrable (normalizedGaussianProfile b) volume := by
  unfold normalizedGaussianProfile
  exact (integrable_exp_neg_mul_sq hb).const_mul _

/-- Exact normalization of the profile.  This is the normal integral that a
measurable tube chart must expose after its Jacobian has been bounded. -/
theorem integral_normalizedGaussianProfile {b : ℝ} (hb : 0 < b) :
    ∫ u : ℝ, normalizedGaussianProfile b u ∂volume = 1 := by
  unfold normalizedGaussianProfile
  rw [integral_const_mul, integral_gaussian]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hleft : 0 ≤ b / Real.pi := (div_pos hb hpi).le
  rw [← Real.sqrt_mul hleft]
  have hprod : (b / Real.pi) * (Real.pi / b) = 1 := by
    field_simp [ne_of_gt hb, Real.pi_ne_zero]
  rw [hprod, Real.sqrt_one]

/-- A verified pointwise Gaussian likelihood estimate controls the integral
on any measurable normal window by the *exact full Gaussian mass*.  The
integrability of `g` is an explicit chart-side obligation: this theorem does
not infer measurability of a nonlinear chart from its formal expression. -/
theorem setIntegral_le_gaussianMass
    {b : ℝ} (hb : 0 < b) (s : Set ℝ) (hs : MeasurableSet s) (g : ℝ → ℝ)
    (hg : IntegrableOn g s volume)
    (hpointwise : ∀ u ∈ s, g u ≤ Real.exp (-b * u ^ 2)) :
    ∫ u in s, g u ∂volume ≤ Real.sqrt (Real.pi / b) := by
  have hgaussian : Integrable (fun u : ℝ => Real.exp (-b * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq hb
  calc
    ∫ u in s, g u ∂volume ≤ ∫ u in s, Real.exp (-b * u ^ 2) ∂volume :=
      setIntegral_mono_on hg hgaussian.integrableOn hs hpointwise
    _ ≤ ∫ u : ℝ, Real.exp (-b * u ^ 2) ∂volume :=
      setIntegral_le_integral hgaussian (ae_of_all _ fun u => Real.exp_nonneg _)
    _ = Real.sqrt (Real.pi / b) := integral_gaussian b

/-- The exact normal Gaussian mass at noise scale `epsilon`, expressed using
the half-linear residual scale `a`.  This is the explicit `O(epsilon / a)`
factor required before tangential/Jacobian geometry is accounted for. -/
theorem gaussianMass_halfLinearScale
    {a epsilon : ℝ} (ha : 0 < a) (hepsilon : 0 < epsilon) :
    Real.sqrt (Real.pi / ((a / 2) ^ 2 / (2 * epsilon ^ 2))) =
      (2 * Real.sqrt (2 * Real.pi) * epsilon) / a := by
  have hcoefficient : 0 < (a / 2) ^ 2 / (2 * epsilon ^ 2) := by positivity
  have hleft : 0 ≤ Real.sqrt (Real.pi / ((a / 2) ^ 2 / (2 * epsilon ^ 2))) :=
    Real.sqrt_nonneg _
  have hright : 0 ≤ (2 * Real.sqrt (2 * Real.pi) * epsilon) / a := by positivity
  apply (sq_eq_sq₀ hleft hright).mp
  rw [Real.sq_sqrt (div_nonneg Real.pi_pos.le hcoefficient.le)]
  have hsqrt : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := by
    rw [Real.sq_sqrt]
    positivity
  conv_rhs =>
    rw [div_pow, mul_pow, mul_pow, hsqrt]
  field_simp [ne_of_gt ha, ne_of_gt hepsilon, Real.pi_ne_zero]

/-- A local pointwise normal-coordinate estimate against the normalized
profile is enough to construct the formal bridge to a chart-mass bound.  The
only remaining premise is the genuine chart estimate; this definition does
not manufacture a Jacobian or a change-of-variables formula. -/
def pointwiseEnvelopeOfNormalizedGaussian
    (family : IntrinsicCleanChartFamily volume) (geometry : GaussianTubeGeometry)
    {b : ℝ} (hb : 0 < b)
    (hpointwise : ∀ (i : ℕ) (u : ℝ),
      family.envelope i u ≤ gaussianTubeBudget geometry i * normalizedGaussianProfile b u) :
    PointwiseGaussianEnvelope family geometry where
  referenceDensity := normalizedGaussianProfile b
  reference_nonneg := normalizedGaussianProfile_nonneg b
  reference_integrable := integrable_normalizedGaussianProfile hb
  reference_mass_le_one := (integral_normalizedGaussianProfile hb).le
  envelope_le_budget_density := hpointwise

/-- The normalized profile plus factorwise geometry produces the integrated
chart bound required by the P1 countable selector. -/
theorem chartEnvelopeMass_le_budget_of_normalizedGaussian
    (family : IntrinsicCleanChartFamily volume) (geometry : GaussianTubeGeometry)
    {b : ℝ} (hb : 0 < b)
    (hpointwise : ∀ (i : ℕ) (u : ℝ),
      family.envelope i u ≤ gaussianTubeBudget geometry i * normalizedGaussianProfile b u)
    (i : ℕ) :
    chartEnvelopeMass family i ≤ gaussianTubeBudget geometry i :=
  (pointwiseEnvelopeOfNormalizedGaussian family geometry hb hpointwise).chartEnvelopeMass_le_budget
    family geometry i

end

end VPSP.P1GaussianNormalProfile

#print axioms VPSP.P1GaussianNormalProfile.integral_normalizedGaussianProfile
#print axioms VPSP.P1GaussianNormalProfile.setIntegral_le_gaussianMass
#print axioms VPSP.P1GaussianNormalProfile.gaussianMass_halfLinearScale
#print axioms VPSP.P1GaussianNormalProfile.chartEnvelopeMass_le_budget_of_normalizedGaussian
