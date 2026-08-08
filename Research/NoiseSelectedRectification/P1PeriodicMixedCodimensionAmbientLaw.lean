import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionFullRescaledLaw
import Research.NoiseSelectedRectification.P1ActualPosteriorAssembly

/-!
# Ambient posterior law for the periodic mixed-codimension witness

The normal-rescaled law is stronger than an ambient limit, but it cannot be
de-rescaled by a fixed-map continuous-mapping theorem because the map
`(s,u) ↦ (s, epsilon*u)` depends on epsilon.  This module proves that step
directly for the actual posterior, retaining the literal non-sheet complement.
-/

namespace VPSP.P1PeriodicMixedCodimensionAmbientLaw

open Filter Topology MeasureTheory Set
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P1PeriodicMixedCodimensionRescaledSheet
open VPSP.P1PeriodicMixedCodimensionFullRescaledLaw

noncomputable section

/-- A bounded ambient observable, represented in the physical normal
coordinates of the selected sheet. -/
def periodicAmbientObservableRescaledDensity
    (test : ℝ × ℝ → ℝ) (epsilon : ℝ) (p : ℝ × ℝ) : ℝ :=
  test (p.1, epsilon * p.2) * periodicSheetRescaledDensity epsilon p

def periodicAmbientObservableLimitDensity
    (test : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  test (p.1, 0) * periodicSheetRescaledLimitDensity p

theorem integrable_periodicAmbientObservableRescaledDensity
    {epsilon bound : ℝ} (hepsilon : 0 < epsilon)
    (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Integrable (periodicAmbientObservableRescaledDensity test epsilon) volume := by
  have hbound_nonneg : 0 ≤ bound := le_trans (norm_nonneg _) (hbound (0, 0))
  have htest : Continuous (fun p : ℝ × ℝ => test (p.1, epsilon * p.2)) := by
    apply hcontinuous.comp
    fun_prop
  have hmeas : AEStronglyMeasurable
      (periodicAmbientObservableRescaledDensity test epsilon) volume := by
    unfold periodicAmbientObservableRescaledDensity
    exact (htest.aestronglyMeasurable.mul
      (integrable_periodicSheetRescaledDensity hepsilon).aestronglyMeasurable)
  refine (integrable_periodicSheetRescaledMajorant.const_mul bound).mono' hmeas ?_
  filter_upwards with p
  unfold periodicAmbientObservableRescaledDensity
  rw [norm_mul, Real.norm_of_nonneg
    (periodicSheetRescaledDensity_le_majorant hepsilon p).1]
  exact mul_le_mul (hbound (p.1, epsilon * p.2))
    (periodicSheetRescaledDensity_le_majorant hepsilon p).2
    (periodicSheetRescaledDensity_le_majorant hepsilon p).1 hbound_nonneg

theorem integrable_periodicAmbientObservableLimitDensity
    (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Integrable (periodicAmbientObservableLimitDensity test) volume := by
  have hbound_nonneg : 0 ≤ bound := le_trans (norm_nonneg _) (hbound (0, 0))
  have hmeas : AEStronglyMeasurable
      (periodicAmbientObservableLimitDensity test) volume := by
    unfold periodicAmbientObservableLimitDensity
    have hcoordinate : Continuous (fun p : ℝ × ℝ => (p.1, (0 : ℝ))) := by fun_prop
    exact ((hcontinuous.comp hcoordinate).mul
      continuous_periodicSheetRescaledLimitDensity).aestronglyMeasurable
  refine (integrable_periodicSheetRescaledMajorant.const_mul bound).mono' hmeas ?_
  filter_upwards with p
  unfold periodicAmbientObservableLimitDensity
  have hlimit_le : periodicSheetRescaledLimitDensity p ≤ periodicSheetRescaledMajorant p := by
    unfold periodicSheetRescaledLimitDensity periodicSheetRescaledMajorant
    apply mul_le_mul_of_nonneg_left
    · apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (Real.sin (Real.pi * p.1))]
    · exact Real.exp_nonneg _
  rw [norm_mul, Real.norm_of_nonneg (periodicSheetRescaledLimitDensity_nonneg p)]
  exact mul_le_mul (hbound (p.1, 0)) hlimit_le
    (periodicSheetRescaledLimitDensity_nonneg p) hbound_nonneg

/-- This is the required epsilon-dependent de-rescaling step.  The test
itself moves with epsilon, so it is proved by pointwise continuity and DCT,
not by a fixed continuous-mapping assertion. -/
theorem periodicAmbientObservableRescaledDensity_integral_tendsto
    (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Tendsto (fun epsilon : ℝ =>
      ∫ p : ℝ × ℝ, periodicAmbientObservableRescaledDensity test epsilon p ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ,
        periodicAmbientObservableLimitDensity test p ∂volume)) := by
  have hbound_nonneg : 0 ≤ bound := le_trans (norm_nonneg _) (hbound (0, 0))
  apply tendsto_integral_filter_of_dominated_convergence
    (fun p : ℝ × ℝ => bound * periodicSheetRescaledMajorant p)
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact (integrable_periodicAmbientObservableRescaledDensity
      hepsilon test hcontinuous hbound).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact Filter.Eventually.of_forall fun p => by
      unfold periodicAmbientObservableRescaledDensity
      rw [norm_mul, Real.norm_of_nonneg
        (periodicSheetRescaledDensity_le_majorant hepsilon p).1]
      exact mul_le_mul (hbound (p.1, epsilon * p.2))
        (periodicSheetRescaledDensity_le_majorant hepsilon p).2
        (periodicSheetRescaledDensity_le_majorant hepsilon p).1 hbound_nonneg
  · exact integrable_periodicSheetRescaledMajorant.const_mul bound
  · exact Filter.Eventually.of_forall fun p => by
      have htest : Tendsto (fun epsilon : ℝ => test (p.1, epsilon * p.2))
          (𝓝[>] (0 : ℝ)) (𝓝 (test (p.1, 0))) := by
        have hcoordinate : ContinuousAt (fun epsilon : ℝ => (p.1, epsilon * p.2)) 0 := by fun_prop
        have hcont : ContinuousAt (fun epsilon : ℝ => test (p.1, epsilon * p.2)) 0 := by
          exact hcontinuous.continuousAt.comp hcoordinate
        simpa using hcont.tendsto.mono_left
          (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from inf_le_left)
      simpa [periodicAmbientObservableRescaledDensity,
        periodicAmbientObservableLimitDensity] using
        htest.mul (periodicSheetRescaledDensity_tendsto p)

/-- Exact COV for an ambient observable on the physical selected sheet. -/
theorem periodicSheetTube_ambientObservable_integral_eq_epsilon_mul_rescaled
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (test : ℝ × ℝ → ℝ) :
    (∫ x in periodicSheetTube, test x * periodicPosteriorDensity epsilon x ∂volume) =
      epsilon * ∫ p : ℝ × ℝ,
        periodicAmbientObservableRescaledDensity test epsilon p ∂volume := by
  have hwindow_measurable : MeasurableSet (periodicSheetRescaledWindow epsilon) :=
    measurableSet_periodicSheetRescaledWindow epsilon
  have hchange := VPSP.P1TwoVariableTubeJacobian.integralOn_image_eq_integralOn_abs_det_fderiv_mul
    (periodicSheetRescaling epsilon) (fun _ => periodicSheetRescalingDerivative epsilon)
    (periodicSheetRescaledWindow epsilon) hwindow_measurable
    (fun p _ => (hasFDerivAt_periodicSheetRescaling epsilon p).hasFDerivWithinAt)
    ((periodicSheetRescaling_bijective (ne_of_gt hepsilon)).injective.injOn)
    (fun x => test x * periodicPosteriorDensity epsilon x)
  rw [periodicSheetRescaling_image_window (ne_of_gt hepsilon)] at hchange
  calc
    ∫ x in periodicSheetTube, test x * periodicPosteriorDensity epsilon x ∂volume =
      ∫ p in periodicSheetRescaledWindow epsilon,
        |(periodicSheetRescalingDerivative epsilon).det| *
          (test (periodicSheetRescaling epsilon p) *
            periodicPosteriorDensity epsilon (periodicSheetRescaling epsilon p)) ∂volume := hchange
    _ = ∫ p in periodicSheetRescaledWindow epsilon,
        epsilon * (test (p.1, epsilon * p.2) *
          periodicPosteriorDensity epsilon (p.1, epsilon * p.2)) ∂volume := by
      apply setIntegral_congr_fun hwindow_measurable
      intro p _
      rw [periodicSheetRescalingDerivative_det, abs_of_pos hepsilon]
      rfl
    _ = epsilon * ∫ p in periodicSheetRescaledWindow epsilon,
        test (p.1, epsilon * p.2) *
          periodicPosteriorDensity epsilon (p.1, epsilon * p.2) ∂volume := by
      rw [MeasureTheory.integral_const_mul]
    _ = epsilon * ∫ p : ℝ × ℝ,
        periodicAmbientObservableRescaledDensity test epsilon p ∂volume := by
      congr 1
      unfold periodicAmbientObservableRescaledDensity periodicSheetRescaledDensity
      rw [← MeasureTheory.integral_indicator hwindow_measurable]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with p
      by_cases hp : p ∈ periodicSheetRescaledWindow epsilon
      · simp [Set.indicator_of_mem hp]
      · simp [Set.indicator_of_notMem hp]

theorem integrable_periodicAmbientObservable_mul_density
    (epsilon : ℝ) (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Integrable (fun x : ℝ × ℝ => test x * periodicPosteriorDensity epsilon x) volume := by
  have hbound_nonneg : 0 ≤ bound := le_trans (norm_nonneg _) (hbound (0, 0))
  have hmeas : AEStronglyMeasurable (fun x : ℝ × ℝ =>
      test x * periodicPosteriorDensity epsilon x) volume :=
    (hcontinuous.aestronglyMeasurable.mul
      (continuous_periodicPosteriorDensity epsilon).aestronglyMeasurable)
  refine (integrable_periodicGaussianPrior.const_mul bound).mono' hmeas ?_
  filter_upwards with x
  rw [norm_mul, Real.norm_of_nonneg (periodicPosteriorDensity_nonneg epsilon x)]
  exact mul_le_mul (hbound x) (periodicPosteriorDensity_le_prior epsilon x)
    (periodicPosteriorDensity_nonneg epsilon x) hbound_nonneg

/-- Every bounded ambient observable is negligible on the physical
non-sheet complement at the natural evidence scale. -/
theorem inv_mul_setIntegral_periodicAmbientObservable_sheetTube_compl_tendsto_zero
    (test : ℝ × ℝ → ℝ) (bound : ℝ) (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Tendsto (fun epsilon : ℝ => epsilon⁻¹ *
      ∫ x in periodicSheetTubeᶜ, test x * periodicPosteriorDensity epsilon x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hscalar := inv_mul_periodicPosteriorDensity_sheetTube_compl_mass_tendsto_zero
  have hscaled_scalar : Tendsto (fun epsilon : ℝ =>
      ∫ x in periodicSheetTubeᶜ, epsilon⁻¹ * periodicPosteriorDensity epsilon x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply Tendsto.congr' ?_ hscalar
    filter_upwards with epsilon
    rw [MeasureTheory.integral_const_mul]
  have htest := VPSP.P1ActualPosteriorAssembly.setIntegral_test_mul_tendsto_zero_of_scalarComplement
    volume (fun _ : ℝ => periodicSheetTubeᶜ) test
    (fun epsilon x => epsilon⁻¹ * periodicPosteriorDensity epsilon x) bound hbound
    (by
      filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon x
      exact mul_nonneg (inv_nonneg.mpr hepsilon.le)
        (periodicPosteriorDensity_nonneg epsilon x))
    (by
      filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
      exact (integrable_periodicPosteriorDensity epsilon).integrableOn.const_mul epsilon⁻¹)
    hscaled_scalar
  apply Tendsto.congr' ?_ htest
  filter_upwards with epsilon
  rw [← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  ring

/-- The globally integrated unnormalised ambient numerator has the correct
sheet-supported limit. -/
theorem inv_mul_periodicAmbientObservable_numerator_tendsto
    (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Tendsto (fun epsilon : ℝ => epsilon⁻¹ *
      ∫ x : ℝ × ℝ, test x * periodicPosteriorDensity epsilon x ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ,
        periodicAmbientObservableLimitDensity test p ∂volume)) := by
  have hsheet := periodicAmbientObservableRescaledDensity_integral_tendsto
    test hcontinuous bound hbound
  have hcomplement := inv_mul_setIntegral_periodicAmbientObservable_sheetTube_compl_tendsto_zero
    test bound hbound
  have hsum : Tendsto (fun epsilon : ℝ =>
      (∫ p : ℝ × ℝ, periodicAmbientObservableRescaledDensity test epsilon p ∂volume) +
        epsilon⁻¹ * ∫ x in periodicSheetTubeᶜ,
          test x * periodicPosteriorDensity epsilon x ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∫ p : ℝ × ℝ,
        periodicAmbientObservableLimitDensity test p ∂volume) + 0)) :=
    hsheet.add hcomplement
  have hidentity : ∀ {epsilon : ℝ}, 0 < epsilon →
      epsilon⁻¹ * ∫ x : ℝ × ℝ,
        test x * periodicPosteriorDensity epsilon x ∂volume =
        (∫ p : ℝ × ℝ, periodicAmbientObservableRescaledDensity test epsilon p ∂volume) +
          epsilon⁻¹ * ∫ x in periodicSheetTubeᶜ,
            test x * periodicPosteriorDensity epsilon x ∂volume := by
    intro epsilon hepsilon
    have hreassemble :
        (∫ x : ℝ × ℝ, test x * periodicPosteriorDensity epsilon x ∂volume) =
          (∫ x in periodicSheetTube,
            test x * periodicPosteriorDensity epsilon x ∂volume) +
            ∫ x in periodicSheetTubeᶜ,
              test x * periodicPosteriorDensity epsilon x ∂volume := by
      exact (integral_add_compl (MeasurableSet.univ.prod measurableSet_Icc)
        (integrable_periodicAmbientObservable_mul_density epsilon test hcontinuous bound hbound)).symm
    rw [hreassemble,
      periodicSheetTube_ambientObservable_integral_eq_epsilon_mul_rescaled hepsilon]
    field_simp [ne_of_gt hepsilon]
  have hsum' : Tendsto (fun epsilon : ℝ =>
      (∫ p : ℝ × ℝ, periodicAmbientObservableRescaledDensity test epsilon p ∂volume) +
        epsilon⁻¹ * ∫ x in periodicSheetTubeᶜ,
          test x * periodicPosteriorDensity epsilon x ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ,
        periodicAmbientObservableLimitDensity test p ∂volume)) := by
    simpa using hsum
  apply Tendsto.congr' ?_ hsum'
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  exact (hidentity hepsilon).symm

/-- The limiting ambient law is the fixed collapse `(s,u) ↦ (s,0)` of the
already normalized rescaled probability law. -/
def periodicAmbientLimitMap (p : ℝ × ℝ) : ℝ × ℝ := (p.1, 0)

theorem measurable_periodicAmbientLimitMap : Measurable periodicAmbientLimitMap := by
  unfold periodicAmbientLimitMap
  fun_prop

def periodicAmbientLimitMeasure : Measure (ℝ × ℝ) :=
  Measure.map periodicAmbientLimitMap periodicSheetRescaledLimitMeasure

theorem periodicAmbientLimitMeasure_isProbability :
    IsProbabilityMeasure periodicAmbientLimitMeasure := by
  unfold periodicAmbientLimitMeasure
  letI : IsProbabilityMeasure periodicSheetRescaledLimitMeasure :=
    periodicSheetRescaledLimitMeasure_isProbability
  exact Measure.isProbabilityMeasure_map measurable_periodicAmbientLimitMap.aemeasurable

theorem integral_test_periodicAmbientLimitMeasure
    (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test) :
    (∫ x : ℝ × ℝ, test x ∂periodicAmbientLimitMeasure) =
      (∫ p : ℝ × ℝ,
        periodicAmbientObservableLimitDensity test p ∂volume) /
        ∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume := by
  unfold periodicAmbientLimitMeasure
  rw [integral_map measurable_periodicAmbientLimitMap.aemeasurable
    hcontinuous.aestronglyMeasurable]
  simpa [periodicAmbientLimitMap, periodicAmbientObservableLimitDensity,
    periodicSheetRescaledLimitObservableDensity] using
    integral_test_periodicSheetRescaledLimitMeasure
      (fun p : ℝ × ℝ => test (p.1, 0))

/-- **Actual ambient posterior-law theorem.**  The original finite-noise
posteriors converge on every bounded continuous test to the sheet-supported
probability law; this directly proves the epsilon-dependent de-rescaling
that a generic continuous-mapping slogan cannot supply. -/
theorem periodicPosteriorWeight_ambient_test_tendsto_periodicAmbientLimitMeasure
    (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Tendsto (fun epsilon : ℝ =>
      ∫ x : ℝ × ℝ, test x * periodicPosteriorWeight epsilon x ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x : ℝ × ℝ, test x ∂periodicAmbientLimitMeasure)) := by
  rw [integral_test_periodicAmbientLimitMeasure test hcontinuous]
  have hnum := inv_mul_periodicAmbientObservable_numerator_tendsto
    test hcontinuous bound hbound
  have hden := inv_mul_periodicEvidence_tendsto_periodicSheetRescaledLimit
  have hden_ne : (∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume) ≠ 0 :=
    ne_of_gt periodicSheetRescaledLimitDensity_integral_pos
  have hquot := hnum.div hden hden_ne
  apply Tendsto.congr' ?_ hquot
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  have hepsilon_pos : 0 < epsilon := hepsilon
  symm
  calc
    ∫ x : ℝ × ℝ, test x * periodicPosteriorWeight epsilon x ∂volume =
      (∫ x : ℝ × ℝ, test x * periodicPosteriorDensity epsilon x ∂volume) /
        periodicEvidence epsilon := by
          unfold periodicPosteriorWeight
          rw [← MeasureTheory.integral_div]
          apply MeasureTheory.integral_congr_ae
          filter_upwards with x
          ring
    _ = (epsilon⁻¹ * ∫ x : ℝ × ℝ,
        test x * periodicPosteriorDensity epsilon x ∂volume) /
        (epsilon⁻¹ * periodicEvidence epsilon) := by
          field_simp [ne_of_gt hepsilon_pos, (periodicEvidence_pos epsilon).ne']

theorem periodicPosteriorMeasure_boundedLipschitzConverges_periodicAmbientLimit :
    VPSP.P1StratifiedTaggedPosteriorLaw.BoundedLipschitzConverges
      periodicPosteriorMeasure periodicAmbientLimitMeasure := by
  intro test htest
  have hweight := periodicPosteriorWeight_ambient_test_tendsto_periodicAmbientLimitMeasure
    test htest.2.continuous 1 htest.1
  apply Tendsto.congr' ?_ hweight
  filter_upwards with epsilon
  rw [show (∫ x : ℝ × ℝ, test x ∂periodicPosteriorMeasure epsilon) =
      ∫ x : ℝ × ℝ, test x * periodicPosteriorWeight epsilon x ∂volume by
        unfold periodicPosteriorMeasure
        have hdensity_meas : Measurable (fun x : ℝ × ℝ =>
            ENNReal.ofReal (periodicPosteriorWeight epsilon x)) :=
          (ENNReal.continuous_ofReal.comp
            (continuous_periodicPosteriorWeight epsilon)).measurable
        have hdensity_finite : ∀ᵐ x : ℝ × ℝ ∂volume,
            ENNReal.ofReal (periodicPosteriorWeight epsilon x) < ⊤ :=
          Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
        rw [integral_withDensity_eq_integral_toReal_smul hdensity_meas hdensity_finite]
        have htoReal : ∀ x : ℝ × ℝ,
            (ENNReal.ofReal (periodicPosteriorWeight epsilon x)).toReal =
              periodicPosteriorWeight epsilon x := fun x =>
          ENNReal.toReal_ofReal (periodicPosteriorWeight_nonneg epsilon x)
        simp_rw [htoReal, smul_eq_mul]
        apply MeasureTheory.integral_congr_ae
        filter_upwards with x
        ring]

end

end VPSP.P1PeriodicMixedCodimensionAmbientLaw

#print axioms VPSP.P1PeriodicMixedCodimensionAmbientLaw.periodicAmbientObservableRescaledDensity_integral_tendsto
#print axioms VPSP.P1PeriodicMixedCodimensionAmbientLaw.inv_mul_periodicAmbientObservable_numerator_tendsto
#print axioms VPSP.P1PeriodicMixedCodimensionAmbientLaw.periodicPosteriorWeight_ambient_test_tendsto_periodicAmbientLimitMeasure
#print axioms VPSP.P1PeriodicMixedCodimensionAmbientLaw.periodicPosteriorMeasure_boundedLipschitzConverges_periodicAmbientLimit
