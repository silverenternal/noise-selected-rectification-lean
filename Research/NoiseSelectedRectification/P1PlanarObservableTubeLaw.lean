import Research.NoiseSelectedRectification.RadialTwistMidpointOneCirclePrelimitTail

/-!
# Planar-observable replacement on one caustic-tube ray

This is the genuine local bounded-Lipschitz numerator atom missing from a
scalar tube calculation.  At one fixed angular coordinate of one physical
caustic circle, an arbitrary bounded continuous planar test is evaluated at
the finite-noise source point and converges under the actual moving-cutoff
tube integral to its value on the limiting circle.

It is intentionally a *raywise* result.  The remaining P1 step is to integrate
these rays over the angular variable and to derive a summable simultaneous
error over the countable physical-circle family.  Those operations are not
assumed here.
-/

namespace VPSP.P1PlanarObservableTubeLaw

open Filter Topology Set MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.RadialTwistCausticLaw
open VPSP.RadialTwistMidpointPosteriorVelocity
open VPSP.RadialTwistMidpointCausticTubeCoordinates
open VPSP.RadialTwistMidpointOneCircleGaussianScaling
open VPSP.RadialTwistMidpointOneCircleFullNormal
open VPSP.RadialTwistMidpointOneCirclePrelimitTail

noncomputable section

/-- Exact finite-noise numerator integrand for a planar test on one source
tube ray.  The test sees the actual source coordinate, not the limiting
circle point. -/
def planarObservableTubeNormalIntegrand
    (test : (ℝ × ℝ) → ℝ) (κ r δ φ ε u : ℝ) : ℝ :=
  (physicalRescaledNormalSet δ ε).indicator
    (fun v => test (causticTubeCoordinate r (φ, ε * v)) *
      rescaledOneCircleLikelihoodIntegrand κ r ε (φ, v)) u

/-- Exact finite-noise normal-coordinate numerator on one source tube ray. -/
def planarObservableTubeNormalContribution
    (test : (ℝ × ℝ) → ℝ) (κ r δ φ ε : ℝ) : ℝ :=
  ∫ u : ℝ, planarObservableTubeNormalIntegrand test κ r δ φ ε u ∂volume

theorem planarObservableTubeNormalIntegrand_eq
    (test : (ℝ × ℝ) → ℝ) (κ r δ φ ε u : ℝ) :
    planarObservableTubeNormalIntegrand test κ r δ φ ε u =
      test (causticTubeCoordinate r (φ, ε * u)) *
        physicalTubeNormalIntegrand κ r δ φ ε u := by
  unfold planarObservableTubeNormalIntegrand physicalTubeNormalIntegrand
  by_cases hu : u ∈ physicalRescaledNormalSet δ ε <;> simp [hu]

theorem planarObservableTubeNormalIntegrand_tendsto
    {κ r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hradius : r ^ 2 ∈ midpointCausticRadiusSqSet κ)
    (test : (ℝ × ℝ) → ℝ) (hcontinuous : Continuous test)
    (φ u : ℝ) :
    Tendsto (fun ε : ℝ =>
      planarObservableTubeNormalIntegrand test κ r δ φ ε u)
      (𝓝[>] (0 : ℝ))
      (𝓝 (test (causticTubeCoordinate r (φ, 0)) *
        oneCircleNormalLimitProfile κ r u)) := by
  have hcoord : Tendsto (fun ε : ℝ => causticTubeCoordinate r (φ, ε * u))
      (𝓝[>] (0 : ℝ)) (𝓝 (causticTubeCoordinate r (φ, 0))) := by
    have hcont : ContinuousAt (fun ε : ℝ =>
        causticTubeCoordinate r (φ, ε * u)) 0 := by
      unfold causticTubeCoordinate
      fun_prop
    simpa using hcont.tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)
  have htest : Tendsto (fun ε : ℝ =>
      test (causticTubeCoordinate r (φ, ε * u)))
      (𝓝[>] (0 : ℝ)) (𝓝 (test (causticTubeCoordinate r (φ, 0)))) := by
    simpa [Function.comp_def] using hcontinuous.continuousAt.tendsto.comp hcoord
  have hkernel := physicalTubeNormalIntegrand_tendsto hr hδ hradius φ u
  have hproduct := htest.mul hkernel
  apply hproduct.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [planarObservableTubeNormalIntegrand_eq]

theorem aestronglyMeasurable_planarObservableTubeNormalIntegrand_of_ne
    {ε : ℝ} (hε : ε ≠ 0) (test : (ℝ × ℝ) → ℝ)
    (hcontinuous : Continuous test) (κ r δ φ : ℝ) :
    AEStronglyMeasurable
      (planarObservableTubeNormalIntegrand test κ r δ φ ε) volume := by
  have htest : Continuous (fun u : ℝ =>
      test (causticTubeCoordinate r (φ, ε * u))) := by
    apply hcontinuous.comp
    unfold causticTubeCoordinate
    fun_prop
  have hkernel : Continuous (fun u : ℝ =>
      rescaledOneCircleLikelihoodIntegrand κ r ε (φ, u)) :=
    (continuous_rescaledOneCircleLikelihoodIntegrand_of_ne hε κ r).comp
      (continuous_const.prodMk continuous_id)
  unfold planarObservableTubeNormalIntegrand
  exact (htest.mul hkernel).aestronglyMeasurable.indicator
    (measurableSet_physicalRescaledNormalSet δ ε)

/-- **Raywise planar numerator theorem.**  This proves the local
within-tube test replacement against the actual positive-noise integrand.
The same integrable majorant controls each bounded test, so no zero-noise
likelihood or fixed cutoff is substituted into the proof. -/
theorem planarObservableTubeNormalContribution_tendsto
    {κ r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hradius : r ^ 2 ∈ midpointCausticRadiusSqSet κ)
    (test : (ℝ × ℝ) → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ x : ℝ × ℝ, ‖test x‖ ≤ bound)
    (hmajorantIntegrable :
      Integrable (oneCirclePrelimitMajorant κ r δ) volume)
    (hmajorant : ∀ {ε : ℝ}, ε ∈ Ioc (0 : ℝ) 1 →
      ∀ φ u : ℝ, |ε * u| ≤ δ →
        ‖rescaledOneCircleLikelihoodIntegrand κ r ε (φ, u)‖ ≤
          oneCirclePrelimitMajorant κ r δ u)
    (φ : ℝ) :
    Tendsto (fun ε : ℝ =>
      planarObservableTubeNormalContribution test κ r δ φ ε)
      (𝓝[>] (0 : ℝ))
      (𝓝 (test (causticTubeCoordinate r (φ, 0)) *
        oneCircleFullNormalCoefficient κ r)) := by
  have hbound_nonneg : 0 ≤ bound := by
    exact le_trans (norm_nonneg _) (hbound (causticTubeCoordinate r (φ, 0)))
  have hmeas : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable
        (planarObservableTubeNormalIntegrand test κ r δ φ ε) volume := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact aestronglyMeasurable_planarObservableTubeNormalIntegrand_of_ne
      (ne_of_gt hε) test hcontinuous κ r δ φ
  have hbound_eventual : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᵐ u ∂volume,
        ‖planarObservableTubeNormalIntegrand test κ r δ φ ε u‖ ≤
          bound * oneCirclePrelimitMajorant κ r δ u := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    exact Filter.Eventually.of_forall fun u => by
      by_cases hu : u ∈ physicalRescaledNormalSet δ ε
      · rw [planarObservableTubeNormalIntegrand, Set.indicator_of_mem hu]
        rw [norm_mul]
        have hraw := hmajorant hε φ u hu
        exact mul_le_mul (hbound (causticTubeCoordinate r (φ, ε * u))) hraw
          (norm_nonneg _) hbound_nonneg
      · rw [planarObservableTubeNormalIntegrand, Set.indicator_of_notMem hu,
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
        planarObservableTubeNormalIntegrand test κ r δ φ ε u)
        (𝓝[>] (0 : ℝ))
        (𝓝 (test (causticTubeCoordinate r (φ, 0)) *
          oneCircleNormalLimitProfile κ r u)) :=
    Filter.Eventually.of_forall
      (planarObservableTubeNormalIntegrand_tendsto hr hδ hradius test
        hcontinuous φ)
  have hdom := tendsto_integral_filter_of_dominated_convergence
    (fun u : ℝ => bound * oneCirclePrelimitMajorant κ r δ u)
    hmeas hbound_eventual hintegrable hpointwise
  have hlimit_integral :
      (∫ u : ℝ,
        test (causticTubeCoordinate r (φ, 0)) *
          oneCircleNormalLimitProfile κ r u ∂volume) =
        test (causticTubeCoordinate r (φ, 0)) *
          oneCircleFullNormalCoefficient κ r := by
    rw [MeasureTheory.integral_const_mul,
      integral_oneCircleNormalLimitProfile]
  rw [hlimit_integral] at hdom
  simpa [planarObservableTubeNormalContribution] using hdom

/-- The complete angular period, represented as an integrable indicator so
that a two-variable dominated-convergence theorem can retain an arbitrary
planar test. -/
def circleAngleIndicator (φ : ℝ) : ℝ :=
  (Ioc (0 : ℝ) (2 * Real.pi)).indicator (fun _ : ℝ => 1) φ

theorem integrable_circleAngleIndicator :
    Integrable circleAngleIndicator volume := by
  unfold circleAngleIndicator
  exact (integrableOn_const (s := Ioc (0 : ℝ) (2 * Real.pi))
    measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc

/-- Joint angular/normal finite-noise numerator on one physical caustic
circle.  It is written as a genuine planar product integral rather than an
informal exchange of the angular and normal limits. -/
def planarObservableFullCircleTubeContribution
    (test : (ℝ × ℝ) → ℝ) (κ r δ ε : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ,
    circleAngleIndicator p.1 *
      planarObservableTubeNormalIntegrand test κ r δ p.1 ε p.2 ∂volume

/-- Circle-average numerator of the limiting source-circle measure. -/
def planarObservableCircleIntegral
    (test : (ℝ × ℝ) → ℝ) (r : ℝ) : ℝ :=
  ∫ φ in Ioc (0 : ℝ) (2 * Real.pi),
    test (causticTubeCoordinate r (φ, 0)) ∂volume

theorem planarObservableFullCircleTubeContribution_tendsto
    {κ r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hradius : r ^ 2 ∈ midpointCausticRadiusSqSet κ)
    (test : (ℝ × ℝ) → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ x : ℝ × ℝ, ‖test x‖ ≤ bound)
    (hmajorantIntegrable :
      Integrable (oneCirclePrelimitMajorant κ r δ) volume)
    (hmajorant : ∀ {ε : ℝ}, ε ∈ Ioc (0 : ℝ) 1 →
      ∀ φ u : ℝ, |ε * u| ≤ δ →
        ‖rescaledOneCircleLikelihoodIntegrand κ r ε (φ, u)‖ ≤
          oneCirclePrelimitMajorant κ r δ u) :
    Tendsto (fun ε : ℝ =>
      planarObservableFullCircleTubeContribution test κ r δ ε)
      (𝓝[>] (0 : ℝ))
      (𝓝 (planarObservableCircleIntegral test r *
        oneCircleFullNormalCoefficient κ r)) := by
  have hbound_nonneg : 0 ≤ bound := by
    exact le_trans (norm_nonneg _) (hbound (causticTubeCoordinate r (0, 0)))
  have hnormal : Integrable (fun u : ℝ =>
      bound * oneCirclePrelimitMajorant κ r δ u) volume :=
    hmajorantIntegrable.const_mul bound
  have hproduct : Integrable (fun p : ℝ × ℝ =>
      circleAngleIndicator p.1 *
        (bound * oneCirclePrelimitMajorant κ r δ p.2))
      (volume.prod volume) := by
    exact integrable_circleAngleIndicator.mul_prod hnormal
  have hproduct_volume : Integrable (fun p : ℝ × ℝ =>
      circleAngleIndicator p.1 *
        (bound * oneCirclePrelimitMajorant κ r δ p.2)) volume := by
    simpa only [Measure.volume_eq_prod] using hproduct
  have hmeas : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun p : ℝ × ℝ =>
        circleAngleIndicator p.1 *
          planarObservableTubeNormalIntegrand test κ r δ p.1 ε p.2) volume := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hangle : AEStronglyMeasurable (fun p : ℝ × ℝ =>
        circleAngleIndicator p.1) volume :=
      (by
        unfold circleAngleIndicator
        exact ((measurable_const.indicator measurableSet_Ioc).comp
          measurable_fst).aestronglyMeasurable)
    have hnormal_meas : AEStronglyMeasurable (fun p : ℝ × ℝ =>
        planarObservableTubeNormalIntegrand test κ r δ p.1 ε p.2) volume := by
      have hcontinuous_pair : Continuous (fun p : ℝ × ℝ =>
          test (causticTubeCoordinate r (p.1, ε * p.2)) *
            rescaledOneCircleLikelihoodIntegrand κ r ε (p.1, p.2)) := by
        have htest : Continuous (fun p : ℝ × ℝ =>
            test (causticTubeCoordinate r (p.1, ε * p.2))) := by
          apply hcontinuous.comp
          unfold causticTubeCoordinate
          fun_prop
        have hkernel := continuous_rescaledOneCircleLikelihoodIntegrand_of_ne
          (ne_of_gt hε) κ r
        exact htest.mul hkernel
      have hset : MeasurableSet {p : ℝ × ℝ |
          p.2 ∈ physicalRescaledNormalSet δ ε} := by
        change MeasurableSet {p : ℝ × ℝ | |ε * p.2| ≤ δ}
        exact measurableSet_le (by fun_prop) measurable_const
      change AEStronglyMeasurable
        (({p : ℝ × ℝ | p.2 ∈ physicalRescaledNormalSet δ ε}).indicator
          (fun p => test (causticTubeCoordinate r (p.1, ε * p.2)) *
            rescaledOneCircleLikelihoodIntegrand κ r ε (p.1, p.2))) volume
      exact hcontinuous_pair.aestronglyMeasurable.indicator hset
    exact hangle.mul hnormal_meas
  have hbound_eventual : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᵐ p : ℝ × ℝ ∂volume,
        ‖circleAngleIndicator p.1 *
          planarObservableTubeNormalIntegrand test κ r δ p.1 ε p.2‖ ≤
          circleAngleIndicator p.1 *
            (bound * oneCirclePrelimitMajorant κ r δ p.2) := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    exact Filter.Eventually.of_forall fun p => by
      unfold circleAngleIndicator
      by_cases hφ : p.1 ∈ Ioc (0 : ℝ) (2 * Real.pi)
      · rw [Set.indicator_of_mem hφ]
        by_cases hu : p.2 ∈ physicalRescaledNormalSet δ ε
        · rw [planarObservableTubeNormalIntegrand, Set.indicator_of_mem hu]
          simp only [norm_mul, one_mul]
          have hraw := hmajorant hε p.1 p.2 hu
          exact mul_le_mul (hbound (causticTubeCoordinate r (p.1, ε * p.2))) hraw
            (norm_nonneg _) hbound_nonneg
        · have hnonneg : 0 ≤ bound * oneCirclePrelimitMajorant κ r δ p.2 :=
            mul_nonneg hbound_nonneg
            (by
              unfold oneCirclePrelimitMajorant
              exact mul_nonneg (by positivity)
                (oneCirclePrelimitNormalEnvelope_nonneg κ r δ p.2))
          simpa [planarObservableTubeNormalIntegrand, hu] using hnonneg
      · rw [Set.indicator_of_notMem hφ]
        norm_num
  have hpointwise : ∀ᵐ p : ℝ × ℝ ∂volume,
      Tendsto (fun ε : ℝ =>
        circleAngleIndicator p.1 *
          planarObservableTubeNormalIntegrand test κ r δ p.1 ε p.2)
        (𝓝[>] (0 : ℝ))
        (𝓝 (circleAngleIndicator p.1 *
          (test (causticTubeCoordinate r (p.1, 0)) *
            oneCircleNormalLimitProfile κ r p.2))) :=
    Filter.Eventually.of_forall fun p =>
      tendsto_const_nhds.mul
        (planarObservableTubeNormalIntegrand_tendsto hr hδ hradius test
          hcontinuous p.1 p.2)
  have hdom := tendsto_integral_filter_of_dominated_convergence
    (fun p : ℝ × ℝ => circleAngleIndicator p.1 *
      (bound * oneCirclePrelimitMajorant κ r δ p.2))
    hmeas hbound_eventual hproduct_volume hpointwise
  have hlimit_shape : (fun p : ℝ × ℝ =>
      circleAngleIndicator p.1 *
        (test (causticTubeCoordinate r (p.1, 0)) *
          oneCircleNormalLimitProfile κ r p.2)) =
        fun p : ℝ × ℝ =>
          (circleAngleIndicator p.1 *
            test (causticTubeCoordinate r (p.1, 0))) *
          oneCircleNormalLimitProfile κ r p.2 := by
    funext p
    ring
  have hlimit_integral :
      (∫ p : ℝ × ℝ,
        circleAngleIndicator p.1 *
          (test (causticTubeCoordinate r (p.1, 0)) *
            oneCircleNormalLimitProfile κ r p.2) ∂volume) =
        planarObservableCircleIntegral test r *
          oneCircleFullNormalCoefficient κ r := by
    rw [hlimit_shape, Measure.volume_eq_prod]
    let f : ℝ → ℝ := fun φ =>
      circleAngleIndicator φ * test (causticTubeCoordinate r (φ, 0))
    let g : ℝ → ℝ := oneCircleNormalLimitProfile κ r
    change (∫ p : ℝ × ℝ, f p.1 * g p.2 ∂(volume.prod volume)) = _
    rw [integral_prod_mul f g]
    rw [show (∫ φ : ℝ, circleAngleIndicator φ *
        test (causticTubeCoordinate r (φ, 0)) ∂volume) =
        planarObservableCircleIntegral test r by
      unfold circleAngleIndicator planarObservableCircleIntegral
      rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      filter_upwards with φ
      by_cases hφ : φ ∈ Ioc (0 : ℝ) (2 * Real.pi) <;> simp [hφ],
      integral_oneCircleNormalLimitProfile]
  rw [hlimit_integral] at hdom
  simpa [planarObservableFullCircleTubeContribution] using hdom

end

end VPSP.P1PlanarObservableTubeLaw

#print axioms VPSP.P1PlanarObservableTubeLaw.planarObservableTubeNormalIntegrand_tendsto
#print axioms VPSP.P1PlanarObservableTubeLaw.planarObservableTubeNormalContribution_tendsto
#print axioms VPSP.P1PlanarObservableTubeLaw.planarObservableFullCircleTubeContribution_tendsto
