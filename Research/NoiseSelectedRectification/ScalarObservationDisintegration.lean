import Research.NoiseSelectedRectification.PlanarGaussianAffineKernelDisintegration
import Research.NoiseSelectedRectification.LawBasedOUEnergy
import Mathlib.Probability.Kernel.CompProdEqIff

/-!
# Scalar observation disintegration at positive OU noise

This file isolates the first non-circular Bayes atom.  It identifies the law
of one fixed-time observation with the Lebesgue density obtained by integrating
the exact conditional planar Gaussian likelihood against the contracted source
law.  It deliberately does not claim the marked/vector Fubini identity or a
posterior-velocity calibration; those need additional integrability work.
-/

namespace VPSP.ScalarObservationDisintegration

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistProbability
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPositiveNoiseNumerator
open VPSP.LawBasedOUEnergy
open VPSP.PlanarGaussianAffineKernelDisintegration

noncomputable section

abbrev Point : Type := ℝ × ℝ

/-- The fixed-source positive-noise observation kernel. -/
def ouObservationKernel (κ c t : ℝ) : Kernel Point Point :=
  Kernel.withDensity (Kernel.const Point volume)
    (fun x z => posteriorAdditiveKernel c t (ouContractedInterpolation κ c t x) z)

/-- Keep the latent source coordinate alongside its noisy observation.  This
is the joint law needed for the marked (vector) Bayes identity. -/
def sourceObservation (κ c t : ℝ) : Sample → Point × Point :=
  fun ω => (ω.1, observation κ c t ω)

/-- The deterministic response after fixing a source point and observation.
On `sourceObservation` it is the literal OU displacement. -/
def posteriorResponse (κ _c t : ℝ) (p : Point × Point) : Point :=
  (1 - t)⁻¹ • (affineRadialTwist κ p.1 - p.2)

theorem continuous_posteriorResponse (κ c t : ℝ) :
    Continuous (posteriorResponse κ c t) := by
  unfold posteriorResponse
  have htwist : Continuous (fun p : Point × Point => affineRadialTwist κ p.1) :=
    (RadialTwistPositiveNoiseNumerator.continuous_affineRadialTwist κ).comp continuous_fst
  exact (htwist.sub continuous_snd).const_smul ((1 - t)⁻¹ : ℝ)

theorem measurable_sourceObservation (κ c t : ℝ) :
    Measurable (sourceObservation κ c t) := by
  change Measurable (fun ω : Sample => (ω.1, observation κ c t ω))
  exact (measurable_fst : Measurable (fun ω : Sample => ω.1)).prodMk
    (continuous_observation κ c t).measurable

theorem measurable_ouObservationLikelihood (κ c t : ℝ) :
    Measurable (fun p : Point × Point =>
      posteriorAdditiveKernel c t (ouContractedInterpolation κ c t p.1) p.2) := by
  have hcenter : Measurable (fun p : Point × Point =>
      ouContractedInterpolation κ c t p.1) :=
    (measurable_ouContractedInterpolation κ c t).comp measurable_fst
  have hdifference : Measurable (fun p : Point × Point =>
      p.2 - ouContractedInterpolation κ c t p.1) :=
    measurable_snd.sub hcenter
  have hradius : Measurable (fun p : Point × Point =>
      radiusSquared (p.2 - ouContractedInterpolation κ c t p.1)) := by
    unfold radiusSquared
    exact (hdifference.fst.pow_const 2).add (hdifference.snd.pow_const 2)
  unfold posteriorAdditiveKernel additiveGaussianKernel additiveGaussianKernelReal
    ouPosteriorVariance
  exact (measurable_const.mul (hradius.neg.div measurable_const).exp).ennreal_ofReal

theorem measurable_posteriorAdditiveKernel_right (c t : ℝ) (z : Point) :
    Measurable (fun m : Point => posteriorAdditiveKernel c t m z) := by
  have hdifference : Measurable (fun m : Point => z - m) :=
    measurable_const.sub measurable_id
  have hradius : Measurable (fun m : Point => radiusSquared (z - m)) := by
    unfold radiusSquared
    exact (hdifference.fst.pow_const 2).add (hdifference.snd.pow_const 2)
  unfold posteriorAdditiveKernel additiveGaussianKernel additiveGaussianKernelReal
    ouPosteriorVariance
  exact (measurable_const.mul (hradius.neg.div measurable_const).exp).ennreal_ofReal

/-- Joint measurability of the fixed-variance planar likelihood, with the
first coordinate interpreted as its centre and the second as its observation. -/
theorem measurable_posteriorAdditiveKernel_pair (c t : ℝ) :
    Measurable (fun p : Point × Point => posteriorAdditiveKernel c t p.1 p.2) := by
  have hdifference : Measurable (fun p : Point × Point => p.2 - p.1) :=
    measurable_snd.sub measurable_fst
  have hradius : Measurable (fun p : Point × Point => radiusSquared (p.2 - p.1)) := by
    unfold radiusSquared
    exact (hdifference.fst.pow_const 2).add (hdifference.snd.pow_const 2)
  unfold posteriorAdditiveKernel additiveGaussianKernel additiveGaussianKernelReal
    ouPosteriorVariance
  exact (measurable_const.mul (hradius.neg.div measurable_const).exp).ennreal_ofReal

/-- The full scalar posterior denominator is measurable in the observation.
This is proved directly from its source integral, rather than inferred from a
candidate velocity quotient. -/
theorem measurable_posteriorDenominator (κ c t : ℝ) :
    Measurable (posteriorDenominator κ c t) := by
  unfold posteriorDenominator
  exact (measurable_posteriorAdditiveKernel_pair c t).lintegral_prod_left

theorem ouObservationKernel_apply (κ c t : ℝ) (x : Point) :
    ouObservationKernel κ c t x =
      volume.withDensity (fun z =>
        posteriorAdditiveKernel c t (ouContractedInterpolation κ c t x) z) := by
  unfold ouObservationKernel
  rw [Kernel.withDensity_apply]
  · rfl
  · exact measurable_ouObservationLikelihood κ c t

theorem ouObservationKernel_eq_noise_map
    (κ : ℝ) {c t : ℝ} (hc : 0 < c) (ht : t < 1) (x : Point) :
    ouObservationKernel κ c t x =
      Measure.map (fun w : Point => ouInterpolationObservation κ c t x w)
        VPSP.GaussianRadialTwistDifferential.standardGaussianMeasure := by
  rw [ouObservationKernel_apply]
  calc
    volume.withDensity (fun z =>
      posteriorAdditiveKernel c t (ouContractedInterpolation κ c t x) z) =
        Measure.map (fun w : Point =>
          ouContractedInterpolation κ c t x + ouPosteriorNoiseScale c t • w)
          VPSP.GaussianRadialTwistDifferential.standardGaussianMeasure :=
      by
        simpa only using
          (VPSP.PlanarGaussianAffineKernelDisintegration.map_ou_noise_standardGaussianMeasure hc ht
            (ouContractedInterpolation κ c t x)).symm
    _ = Measure.map (fun w : Point => ouInterpolationObservation κ c t x w)
          VPSP.GaussianRadialTwistDifferential.standardGaussianMeasure := by
      congr 1
      funext w
      exact (ouInterpolationObservation_eq_center_add_noise κ c t x w).symm

/-- The product-space observation law is the mixture of the exact
fixed-source Gaussian observation kernel over the contracted source law.
This is a measure identity, not merely a pointwise normalization identity. -/
theorem map_observation_eq_ouObservationKernel_comp
    (κ : ℝ) {c t : ℝ} (hc : 0 < c) (ht : t < 1) :
    Measure.map (observation κ c t) sampleMeasure =
      ouObservationKernel κ c t ∘ₘ
        VPSP.GaussianRadialTwistDifferential.standardGaussianMeasure := by
  have hobs : Measurable (observation κ c t) :=
    (continuous_observation κ c t).measurable
  have hobs_slice (x : Point) :
      Measurable (fun w : Point => ouInterpolationObservation κ c t x w) := by
    change Measurable (fun w : Point => observation κ c t (x, w))
    exact hobs.comp ((measurable_const : Measurable (fun _ : Point => x)).prod measurable_id)
  ext s hs
  rw [Measure.map_apply hobs hs]
  change (VPSP.GaussianRadialTwistDifferential.standardGaussianMeasure.prod
    VPSP.GaussianRadialTwistDifferential.standardGaussianMeasure)
      ((observation κ c t) ⁻¹' s) = _
  rw [Measure.prod_apply (hobs hs), Measure.bind_apply hs
    (ouObservationKernel κ c t).aemeasurable]
  congr with x
  rw [ouObservationKernel_eq_noise_map κ hc ht x,
    Measure.map_apply (hobs_slice x) hs]
  rfl

/-- The joint source-observation law is exactly the source measure composed
with the fixed-source Gaussian observation kernel. -/
theorem map_sourceObservation_eq_compProd
    (κ : ℝ) {c t : ℝ} (hc : 0 < c) (ht : t < 1) :
    Measure.map (sourceObservation κ c t) sampleMeasure =
      VPSP.GaussianRadialTwistDifferential.standardGaussianMeasure ⊗ₘ
        ouObservationKernel κ c t := by
  letI : IsSFiniteKernel
      ((Kernel.const Point volume).withDensity
        (fun x z => posteriorAdditiveKernel c t (ouContractedInterpolation κ c t x) z)) :=
    Kernel.IsSFiniteKernel.withDensity (Kernel.const Point volume)
      (fun x z => posteriorAdditiveKernel_ne_top c t _ _)
  change Measure.map (sourceObservation κ c t) sampleMeasure =
    VPSP.GaussianRadialTwistDifferential.standardGaussianMeasure ⊗ₘ
      ((Kernel.const Point volume).withDensity
        (fun x z => posteriorAdditiveKernel c t (ouContractedInterpolation κ c t x) z))
  have hsource_obs : Measurable (sourceObservation κ c t) :=
    measurable_sourceObservation κ c t
  have hobs_slice (x : Point) :
      Measurable (fun w : Point => ouInterpolationObservation κ c t x w) := by
    change Measurable (fun w : Point => observation κ c t (x, w))
    exact (continuous_observation κ c t).measurable.comp
      ((measurable_const : Measurable (fun _ : Point => x)).prod measurable_id)
  ext s hs
  rw [Measure.map_apply hsource_obs hs]
  change (VPSP.GaussianRadialTwistDifferential.standardGaussianMeasure.prod
    VPSP.GaussianRadialTwistDifferential.standardGaussianMeasure)
      ((sourceObservation κ c t) ⁻¹' s) = _
  rw [Measure.prod_apply (hsource_obs hs), Measure.compProd_apply hs]
  congr with x
  change VPSP.GaussianRadialTwistDifferential.standardGaussianMeasure
    (Prod.mk x ⁻¹' ((sourceObservation κ c t) ⁻¹' s)) =
      ouObservationKernel κ c t x (Prod.mk x ⁻¹' s)
  rw [ouObservationKernel_eq_noise_map κ hc ht x,
    Measure.map_apply (hobs_slice x) (measurable_prodMk_left hs)]
  rfl

/-- On the actual source-observation random pair, the posterior response is
the literal target-minus-refresh displacement. -/
theorem posteriorResponse_comp_sourceObservation_eq_displacement
    (κ c t : ℝ) (ht : t < 1) :
    posteriorResponse κ c t ∘ sourceObservation κ c t = displacement κ c := by
  funext ω
  unfold Function.comp posteriorResponse sourceObservation displacement targetY refreshedSource
    sourceX sourceW observation
  symm
  apply conditional_displacement_eq_inv_smul (ne_of_lt ht)
  rfl

/-- The response is integrable under the exact joint source-observation law.
This transfers the literal product-space displacement bound before any
Bochner Fubini exchange; it does not use conditional velocity estimates. -/
theorem posteriorResponse_integrable_compProd
    (κ : ℝ) {c t : ℝ} (hc : 0 < c) (ht : t < 1) :
    Integrable (posteriorResponse κ c t)
      (VPSP.GaussianRadialTwistDifferential.standardGaussianMeasure ⊗ₘ
        ouObservationKernel κ c t) := by
  rw [← map_sourceObservation_eq_compProd κ hc ht]
  have hdisplacement : Integrable (displacement κ c) sampleMeasure :=
    (displacement_memLp_two κ c).integrable (by norm_num)
  have hresponse : Integrable
      (fun ω => posteriorResponse κ c t (sourceObservation κ c t ω)) sampleMeasure := by
    change Integrable (posteriorResponse κ c t ∘ sourceObservation κ c t) sampleMeasure
    rwa [posteriorResponse_comp_sourceObservation_eq_displacement κ c t ht]
  exact (integrable_map_measure
    (continuous_posteriorResponse κ c t).stronglyMeasurable.aestronglyMeasurable
    (measurable_sourceObservation κ c t).aemeasurable).mpr hresponse

/-- The full joint source-observation law is a Lebesgue density on
`source × observation`.  This is the exact bridge from the probability
kernel to the real-valued numerator integrand. -/
theorem map_sourceObservation_eq_withDensity_jointLikelihood
    (κ : ℝ) {c t : ℝ} (hc : 0 < c) (ht : t < 1) :
    Measure.map (sourceObservation κ c t) sampleMeasure =
      (VPSP.GaussianRadialTwistDifferential.standardGaussianMeasure.prod volume).withDensity
        (fun p : Point × Point =>
          posteriorAdditiveKernel c t (ouContractedInterpolation κ c t p.1) p.2) := by
  letI : IsSFiniteKernel
      ((Kernel.const Point volume).withDensity
        (fun x z => posteriorAdditiveKernel c t (ouContractedInterpolation κ c t x) z)) :=
    Kernel.IsSFiniteKernel.withDensity (Kernel.const Point volume)
      (fun x z => posteriorAdditiveKernel_ne_top c t _ _)
  rw [map_sourceObservation_eq_compProd κ hc ht]
  change VPSP.GaussianRadialTwistDifferential.standardGaussianMeasure ⊗ₘ
    ((Kernel.const Point volume).withDensity
      (fun x z => posteriorAdditiveKernel c t (ouContractedInterpolation κ c t x) z)) = _
  rw [Measure.compProd_withDensity (measurable_ouObservationLikelihood κ c t),
    Measure.compProd_const]

theorem posteriorAdditiveKernel_toReal
    {c t : ℝ} (hc : 0 < c) (ht : t < 1) (m z : Point) :
    (posteriorAdditiveKernel c t m z).toReal =
      additiveGaussianKernelReal (ouPosteriorVariance c t) m z := by
  unfold posteriorAdditiveKernel additiveGaussianKernel
  rw [ENNReal.toReal_ofReal]
  unfold additiveGaussianKernelReal
  exact mul_nonneg
    (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos)
      (ouPosteriorVariance_pos hc ht))).le
    (Real.exp_pos _).le

/-- The real-kernel numerator integrand is jointly Bochner integrable in
source and observation coordinates.  This is derived from the literal
product-space displacement, not from a conditional-expectation estimate. -/
theorem posteriorNumeratorIntegrand_swap_integrable
    (κ : ℝ) {c t : ℝ} (hc : 0 < c) (ht : t < 1) :
    Integrable (fun p : Point × Point => posteriorNumeratorIntegrand κ c t p.2 p.1)
      (VPSP.GaussianRadialTwistDifferential.standardGaussianMeasure.prod volume) := by
  have hresponse := posteriorResponse_integrable_compProd κ hc ht
  rw [← map_sourceObservation_eq_compProd κ hc ht,
    map_sourceObservation_eq_withDensity_jointLikelihood κ hc ht] at hresponse
  have hfinite : ∀ᵐ p : Point × Point ∂
      VPSP.GaussianRadialTwistDifferential.standardGaussianMeasure.prod volume,
      posteriorAdditiveKernel c t (ouContractedInterpolation κ c t p.1) p.2 < ∞ :=
    Filter.Eventually.of_forall fun p =>
      (posteriorAdditiveKernel_ne_top c t _ _).lt_top
  have hweighted : Integrable (fun p : Point × Point =>
      (posteriorAdditiveKernel c t (ouContractedInterpolation κ c t p.1) p.2).toReal •
        posteriorResponse κ c t p)
      (VPSP.GaussianRadialTwistDifferential.standardGaussianMeasure.prod volume) :=
    (integrable_withDensity_iff_integrable_smul'
      (measurable_ouObservationLikelihood κ c t) hfinite).mp hresponse
  refine (integrable_congr ?_).mpr hweighted
  filter_upwards with p
  unfold posteriorResponse
  rw [posteriorAdditiveKernel_toReal hc ht]
  rfl

/-- The raw marked displacement integral may be transported exactly to the
source--observation joint law on every measurable observation event.  This is
the first (pre-Fubini) half of the vector Bayes identity. -/
theorem setIntegral_displacement_eq_setIntegral_posteriorResponse_joint
    (κ : ℝ) {c t : ℝ} (ht : t < 1) (A : Set Point) (hA : MeasurableSet A) :
    ∫ ω in (observation κ c t) ⁻¹' A, displacement κ c ω ∂sampleMeasure =
      ∫ p in (Set.univ ×ˢ A), posteriorResponse κ c t p ∂
        Measure.map (sourceObservation κ c t) sampleMeasure := by
  rw [MeasureTheory.setIntegral_map (MeasurableSet.univ.prod hA)
    (continuous_posteriorResponse κ c t).stronglyMeasurable.aestronglyMeasurable
    (measurable_sourceObservation κ c t).aemeasurable]
  rw [← posteriorResponse_comp_sourceObservation_eq_displacement κ c t ht]
  have hpre : (sourceObservation κ c t) ⁻¹' (Set.univ ×ˢ A) =
      (observation κ c t) ⁻¹' A := by
    ext ω
    simp [sourceObservation]
  rw [hpre]
  rfl

/-- On a marked observation event, the joint density converts the literal
response into the existing real-valued posterior-numerator integrand. -/
theorem setIntegral_posteriorResponse_joint_eq_setIntegral_numeratorIntegrand
    (κ : ℝ) {c t : ℝ} (hc : 0 < c) (ht : t < 1)
    (A : Set Point) (hA : MeasurableSet A) :
    ∫ p in (Set.univ ×ˢ A), posteriorResponse κ c t p ∂
        Measure.map (sourceObservation κ c t) sampleMeasure =
      ∫ p in (Set.univ ×ˢ A), posteriorNumeratorIntegrand κ c t p.2 p.1 ∂
        (VPSP.GaussianRadialTwistDifferential.standardGaussianMeasure.prod volume) := by
  let J : Set (Point × Point) := Set.univ ×ˢ A
  have hJ : MeasurableSet J := MeasurableSet.univ.prod hA
  rw [map_sourceObservation_eq_withDensity_jointLikelihood κ hc ht]
  have hfinite : ∀ᵐ p : Point × Point ∂
      (VPSP.GaussianRadialTwistDifferential.standardGaussianMeasure.prod volume).restrict J,
      posteriorAdditiveKernel c t (ouContractedInterpolation κ c t p.1) p.2 < ∞ :=
    Filter.Eventually.of_forall fun p =>
      (posteriorAdditiveKernel_ne_top c t _ _).lt_top
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
    (measurable_ouObservationLikelihood κ c t) hfinite _ hJ]
  apply setIntegral_congr_fun hJ
  intro p _
  change
    (posteriorAdditiveKernel c t (ouContractedInterpolation κ c t p.1) p.2).toReal •
      ((1 - t)⁻¹ • (affineRadialTwist κ p.1 - p.2)) =
      posteriorNumeratorIntegrand κ c t p.2 p.1
  rw [posteriorAdditiveKernel_toReal hc ht]
  rfl

/-- Bochner--Fubini exchange on a marked observation event.  The joint
integrability established above is exactly what licenses this exchange. -/
theorem setIntegral_numeratorIntegrand_eq_setIntegral_posteriorNumerator
    (κ : ℝ) {c t : ℝ} (hc : 0 < c) (ht : t < 1)
    (A : Set Point) :
    ∫ p in (Set.univ ×ˢ A), posteriorNumeratorIntegrand κ c t p.2 p.1 ∂
        (VPSP.GaussianRadialTwistDifferential.standardGaussianMeasure.prod volume) =
      ∫ z in A, posteriorNumerator κ c t z ∂volume := by
  let μ : Measure Point := VPSP.GaussianRadialTwistDifferential.standardGaussianMeasure
  let f : Point → Point → Point := fun x z => posteriorNumeratorIntegrand κ c t z x
  have hglobal : Integrable (Function.uncurry f) (μ.prod volume) := by
    convert posteriorNumeratorIntegrand_swap_integrable κ hc ht using 1
    all_goals rfl
  have hrestricted : Integrable (Function.uncurry f) (μ.prod (volume.restrict A)) := by
    rw [show μ = μ.restrict Set.univ by exact Measure.restrict_univ.symm,
      Measure.prod_restrict]
    exact hglobal.restrict
  have hmarked : IntegrableOn (Function.uncurry f) (Set.univ ×ˢ A) (μ.prod volume) :=
    hglobal.integrableOn
  calc
    ∫ p in (Set.univ ×ˢ A), posteriorNumeratorIntegrand κ c t p.2 p.1 ∂(μ.prod volume) =
        ∫ x in Set.univ, ∫ z in A, f x z ∂volume ∂μ := by
          convert setIntegral_prod (Function.uncurry f) hmarked using 1 <;> rfl
    _ = ∫ z in A, posteriorNumerator κ c t z ∂volume := by
      simpa only [setIntegral_univ, f, posteriorNumerator] using
        (integral_integral_swap hrestricted)

/-- Full vector marked disintegration at fixed positive OU noise.  For every
measurable observation event, the literal displacement integral equals the
event integral of the explicit Bochner numerator.  This closes the Fubini
half of the Bayes calibration without referencing `conditionalVelocity`. -/
theorem setIntegral_displacement_eq_setIntegral_posteriorNumerator
    (κ : ℝ) {c t : ℝ} (hc : 0 < c) (ht : t < 1)
    (A : Set Point) (hA : MeasurableSet A) :
    ∫ ω in (observation κ c t) ⁻¹' A, displacement κ c ω ∂sampleMeasure =
      ∫ z in A, posteriorNumerator κ c t z ∂volume := by
  calc
    ∫ ω in (observation κ c t) ⁻¹' A, displacement κ c ω ∂sampleMeasure =
        ∫ p in (Set.univ ×ˢ A), posteriorResponse κ c t p ∂
          Measure.map (sourceObservation κ c t) sampleMeasure :=
      setIntegral_displacement_eq_setIntegral_posteriorResponse_joint κ ht A hA
    _ = ∫ p in (Set.univ ×ˢ A), posteriorNumeratorIntegrand κ c t p.2 p.1 ∂
        (VPSP.GaussianRadialTwistDifferential.standardGaussianMeasure.prod volume) :=
      setIntegral_posteriorResponse_joint_eq_setIntegral_numeratorIntegrand κ hc ht A hA
    _ = ∫ z in A, posteriorNumerator κ c t z ∂volume :=
      setIntegral_numeratorIntegrand_eq_setIntegral_posteriorNumerator κ hc ht A

/-- Tonelli disintegration of the scalar observation mixture.  This closes
the unmarked positive-noise observation-law atom; the vector-valued marked
identity needed for posterior velocity remains separate. -/
theorem ouObservationKernel_comp_eq_withDensity_posteriorDenominator
    (κ c t : ℝ) :
    ouObservationKernel κ c t ∘ₘ
        VPSP.GaussianRadialTwistDifferential.standardGaussianMeasure =
      volume.withDensity (posteriorDenominator κ c t) := by
  letI : IsSFiniteKernel
      ((Kernel.const Point volume).withDensity
        (fun x z => posteriorAdditiveKernel c t (ouContractedInterpolation κ c t x) z)) :=
    Kernel.IsSFiniteKernel.withDensity (Kernel.const Point volume)
      (fun x z => posteriorAdditiveKernel_ne_top c t _ _)
  change ((Kernel.const Point volume).withDensity
      (fun x z => posteriorAdditiveKernel c t (ouContractedInterpolation κ c t x) z)) ∘ₘ
        VPSP.GaussianRadialTwistDifferential.standardGaussianMeasure = _
  rw [← Measure.snd_compProd
    VPSP.GaussianRadialTwistDifferential.standardGaussianMeasure
    ((Kernel.const Point volume).withDensity
      (fun x z => posteriorAdditiveKernel c t (ouContractedInterpolation κ c t x) z))]
  rw [Measure.compProd_withDensity (measurable_ouObservationLikelihood κ c t)]
  rw [Measure.compProd_const]
  ext s hs
  rw [Measure.snd_apply hs, withDensity_apply _ (measurable_snd hs),
    withDensity_apply _ hs, ← Set.univ_prod]
  rw [MeasureTheory.setLIntegral_prod_symm]
  · congr with z
    rw [Measure.restrict_univ]
    simpa only [posteriorDenominator] using
      (MeasureTheory.lintegral_map (measurable_posteriorAdditiveKernel_right c t z)
        (measurable_ouContractedInterpolation κ c t)).symm
  · exact (measurable_ouObservationLikelihood κ c t).aemeasurable.restrict

/-- The actual product-space observation has the full scalar posterior
denominator as its Lebesgue density. -/
theorem map_observation_eq_withDensity_posteriorDenominator
    (κ : ℝ) {c t : ℝ} (hc : 0 < c) (ht : t < 1) :
    Measure.map (observation κ c t) sampleMeasure =
      volume.withDensity (posteriorDenominator κ c t) := by
  rw [map_observation_eq_ouObservationKernel_comp κ hc ht,
    ouObservationKernel_comp_eq_withDensity_posteriorDenominator]

end

end VPSP.ScalarObservationDisintegration

#print axioms VPSP.ScalarObservationDisintegration.ouObservationKernel_eq_noise_map
#print axioms VPSP.ScalarObservationDisintegration.map_observation_eq_ouObservationKernel_comp
#print axioms VPSP.ScalarObservationDisintegration.map_sourceObservation_eq_compProd
#print axioms VPSP.ScalarObservationDisintegration.posteriorResponse_integrable_compProd
#print axioms VPSP.ScalarObservationDisintegration.map_sourceObservation_eq_withDensity_jointLikelihood
#print axioms VPSP.ScalarObservationDisintegration.posteriorNumeratorIntegrand_swap_integrable
#print axioms VPSP.ScalarObservationDisintegration.setIntegral_displacement_eq_setIntegral_posteriorResponse_joint
#print axioms VPSP.ScalarObservationDisintegration.setIntegral_posteriorResponse_joint_eq_setIntegral_numeratorIntegrand
#print axioms VPSP.ScalarObservationDisintegration.setIntegral_numeratorIntegrand_eq_setIntegral_posteriorNumerator
#print axioms VPSP.ScalarObservationDisintegration.setIntegral_displacement_eq_setIntegral_posteriorNumerator
#print axioms VPSP.ScalarObservationDisintegration.ouObservationKernel_comp_eq_withDensity_posteriorDenominator
#print axioms VPSP.ScalarObservationDisintegration.map_observation_eq_withDensity_posteriorDenominator
