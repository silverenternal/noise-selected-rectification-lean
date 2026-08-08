import Research.NoiseSelectedRectification.RadialTwistMidpointOneCirclePrelimitTail

/-!
# Radial-observable law on one physical caustic tube

The scalar tube calculation is not yet a law theorem: a posterior law has to
control test functions.  This module supplies the first nontrivial numerator
extension without changing the object being integrated.  For every bounded
continuous *radial* observable, the exact positive-noise normal-coordinate
integral on one genuine source tube converges to the observable evaluated on
the limiting caustic circle times the Morse--Bott coefficient.

The restriction to radial observables is deliberate.  It identifies the radial
pushforward on one tube, but is not a substitute for the pending full-planar
bounded-Lipschitz theorem: no angular averaging or countable-series exchange
is hidden here.
-/

namespace VPSP.P1RadialObservableTubeLaw

open Filter Topology Set MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.RadialTwistCausticLaw
open VPSP.RadialTwistMidpointPosteriorVelocity
open VPSP.RadialTwistMidpointOneCircleGaussianScaling
open VPSP.RadialTwistMidpointOneCircleFullNormal
open VPSP.RadialTwistMidpointOneCirclePrelimitTail

noncomputable section

/-- Exact physical-tube normal integrand weighted by a radial source
observable.  In normal coordinates the finite-noise source radius is exactly
`r + εu`, so this remains an actual finite-noise numerator. -/
def radialObservableTubeNormalIntegrand
    (observable : ℝ → ℝ) (κ r δ ε u : ℝ) : ℝ :=
  (physicalRescaledNormalSet δ ε).indicator
    (fun v => observable (r + ε * v) *
      rescaledOneCircleLikelihoodIntegrand κ r ε (0, v)) u

/-- Exact finite-noise radial-observable contribution on one fixed tube and
one angular ray. -/
def radialObservableTubeNormalContribution
    (observable : ℝ → ℝ) (κ r δ ε : ℝ) : ℝ :=
  ∫ u : ℝ, radialObservableTubeNormalIntegrand observable κ r δ ε u ∂volume

theorem radialObservableTubeNormalIntegrand_eq
    (observable : ℝ → ℝ) (κ r δ ε u : ℝ) :
    radialObservableTubeNormalIntegrand observable κ r δ ε u =
      observable (r + ε * u) *
        physicalTubeNormalIntegrand κ r δ 0 ε u := by
  unfold radialObservableTubeNormalIntegrand physicalTubeNormalIntegrand
  by_cases hu : u ∈ physicalRescaledNormalSet δ ε <;> simp [hu]

theorem radialObservableTubeNormalIntegrand_tendsto
    {κ r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hradius : r ^ 2 ∈ midpointCausticRadiusSqSet κ)
    (observable : ℝ → ℝ) (hcontinuous : Continuous observable)
    (u : ℝ) :
    Tendsto (fun ε : ℝ =>
      radialObservableTubeNormalIntegrand observable κ r δ ε u)
      (𝓝[>] (0 : ℝ))
      (𝓝 (observable r * oneCircleNormalLimitProfile κ r u)) := by
  have harg : Tendsto (fun ε : ℝ => r + ε * u)
      (𝓝[>] (0 : ℝ)) (𝓝 r) := by
    have hcont : ContinuousAt (fun ε : ℝ => r + ε * u) 0 := by fun_prop
    simpa using hcont.tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)
  have hobservable : Tendsto (fun ε : ℝ => observable (r + ε * u))
      (𝓝[>] (0 : ℝ)) (𝓝 (observable r)) := by
    simpa [Function.comp_def] using
      hcontinuous.continuousAt.tendsto.comp harg
  have hkernel := physicalTubeNormalIntegrand_tendsto hr hδ hradius 0 u
  have hproduct := hobservable.mul hkernel
  apply hproduct.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [radialObservableTubeNormalIntegrand_eq]

theorem aestronglyMeasurable_radialObservableTubeNormalIntegrand_of_ne
    {ε : ℝ} (hε : ε ≠ 0) (observable : ℝ → ℝ)
    (hcontinuous : Continuous observable) (κ r δ : ℝ) :
    AEStronglyMeasurable
      (radialObservableTubeNormalIntegrand observable κ r δ ε) volume := by
  have hobservable : Continuous (fun u : ℝ => observable (r + ε * u)) :=
    hcontinuous.comp (by fun_prop)
  have hkernel : Continuous (fun u : ℝ =>
      rescaledOneCircleLikelihoodIntegrand κ r ε (0, u)) :=
    (continuous_rescaledOneCircleLikelihoodIntegrand_of_ne hε κ r).comp
      (continuous_const.prodMk continuous_id)
  unfold radialObservableTubeNormalIntegrand
  exact (hobservable.mul hkernel).aestronglyMeasurable.indicator
    (measurableSet_physicalRescaledNormalSet δ ε)

/-- **One-circle radial-observable limit.**  The majorant is derived from the
actual contracted centre, and the proof retains the moving physical cutoff.
-/
theorem radialObservableTubeNormalContribution_tendsto
    {κ r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hradius : r ^ 2 ∈ midpointCausticRadiusSqSet κ)
    (observable : ℝ → ℝ) (hcontinuous : Continuous observable)
    (bound : ℝ) (hbound : ∀ q : ℝ, ‖observable q‖ ≤ bound)
    (hmajorantIntegrable :
      Integrable (oneCirclePrelimitMajorant κ r δ) volume)
    (hmajorant : ∀ {ε : ℝ}, ε ∈ Ioc (0 : ℝ) 1 →
      ∀ φ u : ℝ, |ε * u| ≤ δ →
        ‖rescaledOneCircleLikelihoodIntegrand κ r ε (φ, u)‖ ≤
          oneCirclePrelimitMajorant κ r δ u) :
    Tendsto (fun ε : ℝ =>
      radialObservableTubeNormalContribution observable κ r δ ε)
      (𝓝[>] (0 : ℝ))
      (𝓝 (observable r * oneCircleFullNormalCoefficient κ r)) := by
  have hbound_nonneg : 0 ≤ bound := by
    exact le_trans (norm_nonneg _) (hbound r)
  have hmeas : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable
        (radialObservableTubeNormalIntegrand observable κ r δ ε) volume := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact aestronglyMeasurable_radialObservableTubeNormalIntegrand_of_ne
      (ne_of_gt hε) observable hcontinuous κ r δ
  have hbound_eventual : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᵐ u ∂volume,
        ‖radialObservableTubeNormalIntegrand observable κ r δ ε u‖ ≤
          bound * oneCirclePrelimitMajorant κ r δ u := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    exact Filter.Eventually.of_forall fun u => by
      by_cases hu : u ∈ physicalRescaledNormalSet δ ε
      · rw [radialObservableTubeNormalIntegrand, Set.indicator_of_mem hu]
        rw [norm_mul]
        have hraw := hmajorant hε 0 u hu
        exact mul_le_mul (hbound (r + ε * u)) hraw (norm_nonneg _)
          hbound_nonneg
      · rw [radialObservableTubeNormalIntegrand, Set.indicator_of_notMem hu,
        norm_zero]
        exact mul_nonneg hbound_nonneg
          (by
            unfold oneCirclePrelimitMajorant
            exact mul_nonneg (by positivity)
              (oneCirclePrelimitNormalEnvelope_nonneg κ r δ u))
  have hintegrable : Integrable (fun u : ℝ =>
      bound * oneCirclePrelimitMajorant κ r δ u) volume :=
    hmajorantIntegrable.const_mul bound
  have hpointwise : ∀ᵐ u ∂volume,
      Tendsto (fun ε : ℝ =>
        radialObservableTubeNormalIntegrand observable κ r δ ε u)
        (𝓝[>] (0 : ℝ))
        (𝓝 (observable r * oneCircleNormalLimitProfile κ r u)) :=
    Filter.Eventually.of_forall
      (radialObservableTubeNormalIntegrand_tendsto hr hδ hradius observable
        hcontinuous)
  have hdom := tendsto_integral_filter_of_dominated_convergence
    (fun u : ℝ => bound * oneCirclePrelimitMajorant κ r δ u)
    hmeas hbound_eventual hintegrable hpointwise
  have hlimit_integral :
      (∫ u : ℝ, observable r * oneCircleNormalLimitProfile κ r u ∂volume) =
        observable r * oneCircleFullNormalCoefficient κ r := by
    rw [MeasureTheory.integral_const_mul,
      integral_oneCircleNormalLimitProfile]
  rw [hlimit_integral] at hdom
  simpa [radialObservableTubeNormalContribution] using hdom

end

end VPSP.P1RadialObservableTubeLaw

#print axioms VPSP.P1RadialObservableTubeLaw.radialObservableTubeNormalIntegrand_tendsto
#print axioms VPSP.P1RadialObservableTubeLaw.radialObservableTubeNormalContribution_tendsto
