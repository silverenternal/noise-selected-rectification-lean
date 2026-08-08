import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionRescaledSheet
import Research.NoiseSelectedRectification.P1StratifiedTaggedPosteriorLaw

/-!
# Full collapsed-rescaling posterior law for the periodic mixed witness

This module turns the periodic witness's actual normalized ambient posterior
into a sequence of probability measures.  The selected sheet records the
normal coordinate at the epsilon scale; all physical non-sheet regions are
sent to one cemetery point.  Their mass is proved to vanish before the
limiting law is claimed.
-/

namespace VPSP.P1PeriodicMixedCodimensionFullRescaledLaw

open Filter Topology MeasureTheory Set
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P1PeriodicMixedCodimensionSelection
open VPSP.P1PeriodicMixedCodimensionRescaledSheet

noncomputable section

def periodicSheetRescaledObservableDensity
    (test : ℝ × ℝ → ℝ) (epsilon : ℝ) (p : ℝ × ℝ) : ℝ :=
  test p * periodicSheetRescaledDensity epsilon p

def periodicSheetRescaledLimitObservableDensity
    (test : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  test p * periodicSheetRescaledLimitDensity p

theorem integrable_periodicSheetRescaledObservableDensity
    {epsilon bound : ℝ} (hepsilon : 0 < epsilon)
    (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Integrable (periodicSheetRescaledObservableDensity test epsilon) volume := by
  have hbound_nonneg : 0 ≤ bound := le_trans (norm_nonneg _) (hbound (0, 0))
  have hmeas : AEStronglyMeasurable
      (periodicSheetRescaledObservableDensity test epsilon) volume := by
    unfold periodicSheetRescaledObservableDensity
    exact (hcontinuous.aestronglyMeasurable.mul
      (integrable_periodicSheetRescaledDensity hepsilon).aestronglyMeasurable)
  refine (integrable_periodicSheetRescaledMajorant.const_mul bound).mono' hmeas ?_
  filter_upwards with p
  unfold periodicSheetRescaledObservableDensity
  rw [norm_mul, Real.norm_of_nonneg
    (periodicSheetRescaledDensity_le_majorant hepsilon p).1]
  exact mul_le_mul (hbound p) (periodicSheetRescaledDensity_le_majorant hepsilon p).2
    (periodicSheetRescaledDensity_le_majorant hepsilon p).1 hbound_nonneg

theorem integrable_periodicSheetRescaledLimitObservableDensity
    (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Integrable (periodicSheetRescaledLimitObservableDensity test) volume := by
  have hbound_nonneg : 0 ≤ bound := le_trans (norm_nonneg _) (hbound (0, 0))
  have hmeas : AEStronglyMeasurable
      (periodicSheetRescaledLimitObservableDensity test) volume := by
    unfold periodicSheetRescaledLimitObservableDensity
    exact (hcontinuous.mul continuous_periodicSheetRescaledLimitDensity).aestronglyMeasurable
  refine (integrable_periodicSheetRescaledMajorant.const_mul bound).mono' hmeas ?_
  filter_upwards with p
  unfold periodicSheetRescaledLimitObservableDensity
  have hlimit_le : periodicSheetRescaledLimitDensity p ≤ periodicSheetRescaledMajorant p := by
    unfold periodicSheetRescaledLimitDensity periodicSheetRescaledMajorant
    apply mul_le_mul_of_nonneg_left
    · apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (Real.sin (Real.pi * p.1))]
    · exact Real.exp_nonneg _
  rw [norm_mul, Real.norm_of_nonneg (periodicSheetRescaledLimitDensity_nonneg p)]
  exact mul_le_mul (hbound p) hlimit_le
    (periodicSheetRescaledLimitDensity_nonneg p) hbound_nonneg

/-- Dominated convergence holds for every bounded continuous observable of
both the tangential and rescaled normal coordinates. -/
theorem periodicSheetRescaledObservableDensity_integral_tendsto
    (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Tendsto (fun epsilon : ℝ =>
      ∫ p : ℝ × ℝ, periodicSheetRescaledObservableDensity test epsilon p ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ,
        periodicSheetRescaledLimitObservableDensity test p ∂volume)) := by
  have hbound_nonneg : 0 ≤ bound := le_trans (norm_nonneg _) (hbound (0, 0))
  apply tendsto_integral_filter_of_dominated_convergence
    (fun p : ℝ × ℝ => bound * periodicSheetRescaledMajorant p)
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact (integrable_periodicSheetRescaledObservableDensity
      hepsilon test hcontinuous hbound).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact Filter.Eventually.of_forall fun p => by
      unfold periodicSheetRescaledObservableDensity
      rw [norm_mul, Real.norm_of_nonneg
        (periodicSheetRescaledDensity_le_majorant hepsilon p).1]
      exact mul_le_mul (hbound p) (periodicSheetRescaledDensity_le_majorant hepsilon p).2
        (periodicSheetRescaledDensity_le_majorant hepsilon p).1 hbound_nonneg
  · exact integrable_periodicSheetRescaledMajorant.const_mul bound
  · exact Filter.Eventually.of_forall fun p => by
      simpa [periodicSheetRescaledObservableDensity,
        periodicSheetRescaledLimitObservableDensity] using
        (tendsto_const_nhds.mul (periodicSheetRescaledDensity_tendsto p))

/-- Exact COV for a rescaled observable on the physical selected sheet. -/
theorem periodicSheetTube_rescaledObservable_integral_eq_epsilon_mul_rescaled
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (test : ℝ × ℝ → ℝ) :
    (∫ x in periodicSheetTube,
      test (x.1, x.2 / epsilon) * periodicPosteriorDensity epsilon x ∂volume) =
      epsilon * ∫ p : ℝ × ℝ,
        periodicSheetRescaledObservableDensity test epsilon p ∂volume := by
  have hwindow_measurable : MeasurableSet (periodicSheetRescaledWindow epsilon) :=
    measurableSet_periodicSheetRescaledWindow epsilon
  have hchange := VPSP.P1TwoVariableTubeJacobian.integralOn_image_eq_integralOn_abs_det_fderiv_mul
    (periodicSheetRescaling epsilon) (fun _ => periodicSheetRescalingDerivative epsilon)
    (periodicSheetRescaledWindow epsilon) hwindow_measurable
    (fun p _ => (hasFDerivAt_periodicSheetRescaling epsilon p).hasFDerivWithinAt)
    ((periodicSheetRescaling_bijective (ne_of_gt hepsilon)).injective.injOn)
    (fun x => test (x.1, x.2 / epsilon) * periodicPosteriorDensity epsilon x)
  rw [periodicSheetRescaling_image_window (ne_of_gt hepsilon)] at hchange
  calc
    ∫ x in periodicSheetTube,
        test (x.1, x.2 / epsilon) * periodicPosteriorDensity epsilon x ∂volume =
      ∫ p in periodicSheetRescaledWindow epsilon,
        |(periodicSheetRescalingDerivative epsilon).det| *
          (test ((periodicSheetRescaling epsilon p).1,
            (periodicSheetRescaling epsilon p).2 / epsilon) *
            periodicPosteriorDensity epsilon (periodicSheetRescaling epsilon p)) ∂volume := hchange
    _ = ∫ p in periodicSheetRescaledWindow epsilon,
        epsilon * (test p * periodicPosteriorDensity epsilon (p.1, epsilon * p.2)) ∂volume := by
      apply setIntegral_congr_fun hwindow_measurable
      intro p _
      rw [periodicSheetRescalingDerivative_det, abs_of_pos hepsilon]
      unfold periodicSheetRescaling
      field_simp [ne_of_gt hepsilon]
    _ = epsilon * ∫ p in periodicSheetRescaledWindow epsilon,
        test p * periodicPosteriorDensity epsilon (p.1, epsilon * p.2) ∂volume := by
      rw [MeasureTheory.integral_const_mul]
    _ = epsilon * ∫ p : ℝ × ℝ,
        periodicSheetRescaledObservableDensity test epsilon p ∂volume := by
      congr 1
      unfold periodicSheetRescaledObservableDensity periodicSheetRescaledDensity
      rw [← MeasureTheory.integral_indicator hwindow_measurable]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with p
      by_cases hp : p ∈ periodicSheetRescaledWindow epsilon
      · simp [Set.indicator_of_mem hp]
      · simp [Set.indicator_of_notMem hp]

/-- The selected-sheet contribution of the true normalized posterior has the
full two-coordinate limiting quotient. -/
theorem periodicPosteriorWeight_rescaledSheetTube_test_tendsto
    (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Tendsto (fun epsilon : ℝ =>
      ∫ x in periodicSheetTube,
        test (x.1, x.2 / epsilon) * periodicPosteriorWeight epsilon x ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∫ p : ℝ × ℝ,
        periodicSheetRescaledLimitObservableDensity test p ∂volume) /
        ∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume)) := by
  have hnum := periodicSheetRescaledObservableDensity_integral_tendsto
    test hcontinuous bound hbound
  have hden := inv_mul_periodicEvidence_tendsto_periodicSheetRescaledLimit
  have hden_ne : (∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume) ≠ 0 :=
    ne_of_gt periodicSheetRescaledLimitDensity_integral_pos
  have hquot := hnum.div hden hden_ne
  apply Tendsto.congr' ?_ hquot
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  have hpositive : 0 < epsilon := hepsilon
  symm
  calc
    ∫ x in periodicSheetTube,
        test (x.1, x.2 / epsilon) * periodicPosteriorWeight epsilon x ∂volume =
      (∫ x in periodicSheetTube,
        test (x.1, x.2 / epsilon) * periodicPosteriorDensity epsilon x ∂volume) /
        periodicEvidence epsilon := by
          unfold periodicPosteriorWeight
          rw [← MeasureTheory.integral_div]
          apply MeasureTheory.integral_congr_ae
          filter_upwards with x
          ring
    _ = (epsilon⁻¹ * ∫ x in periodicSheetTube,
        test (x.1, x.2 / epsilon) * periodicPosteriorDensity epsilon x ∂volume) /
        (epsilon⁻¹ * periodicEvidence epsilon) := by
          field_simp [ne_of_gt hpositive, (periodicEvidence_pos epsilon).ne']
    _ = (∫ p : ℝ × ℝ,
        periodicSheetRescaledObservableDensity test epsilon p ∂volume) /
        (epsilon⁻¹ * periodicEvidence epsilon) := by
          rw [periodicSheetTube_rescaledObservable_integral_eq_epsilon_mul_rescaled hpositive]
          field_simp [ne_of_gt hpositive]

/-- The actual normalized ambient posterior represented as a probability
measure. -/
def periodicPosteriorMeasure (epsilon : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity (fun x => ENNReal.ofReal (periodicPosteriorWeight epsilon x))

theorem continuous_periodicPosteriorWeight (epsilon : ℝ) :
    Continuous (periodicPosteriorWeight epsilon) := by
  unfold periodicPosteriorWeight
  exact (continuous_periodicPosteriorDensity epsilon).div_const _

theorem periodicPosteriorMeasure_univ (epsilon : ℝ) :
    periodicPosteriorMeasure epsilon Set.univ = 1 := by
  unfold periodicPosteriorMeasure
  rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (integrable_periodicPosteriorWeight epsilon)
      (Filter.Eventually.of_forall (periodicPosteriorWeight_nonneg epsilon)),
    integral_periodicPosteriorWeight_eq_one]
  norm_num

theorem periodicPosteriorMeasure_isProbability (epsilon : ℝ) :
    IsProbabilityMeasure (periodicPosteriorMeasure epsilon) :=
  ⟨periodicPosteriorMeasure_univ epsilon⟩

/-- On the allocated sheet record the real rescaled coordinate; on every
literal non-sheet physical point record a fixed cemetery coordinate. -/
noncomputable def periodicCollapsedRescaledSheetMap (epsilon : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := by
  classical
  exact if x ∈ periodicSheetTube then (x.1, x.2 / epsilon) else (0, 0)

theorem measurable_periodicCollapsedRescaledSheetMap (epsilon : ℝ) :
    Measurable (periodicCollapsedRescaledSheetMap epsilon) := by
  classical
  unfold periodicCollapsedRescaledSheetMap
  apply Measurable.ite (MeasurableSet.univ.prod measurableSet_Icc)
  · fun_prop
  · fun_prop

def periodicCollapsedRescaledSheetMeasure (epsilon : ℝ) : Measure (ℝ × ℝ) :=
  Measure.map (periodicCollapsedRescaledSheetMap epsilon) (periodicPosteriorMeasure epsilon)

theorem periodicCollapsedRescaledSheetMeasure_isProbability (epsilon : ℝ) :
    IsProbabilityMeasure (periodicCollapsedRescaledSheetMeasure epsilon) := by
  unfold periodicCollapsedRescaledSheetMeasure
  letI : IsProbabilityMeasure (periodicPosteriorMeasure epsilon) :=
    periodicPosteriorMeasure_isProbability epsilon
  exact Measure.isProbabilityMeasure_map
    (measurable_periodicCollapsedRescaledSheetMap epsilon).aemeasurable

def periodicCollapsedRescaledSheetFunctional
    (epsilon : ℝ) (test : ℝ × ℝ → ℝ) : ℝ :=
  (∫ x in periodicSheetTube,
    test (x.1, x.2 / epsilon) * periodicPosteriorWeight epsilon x ∂volume) +
    test (0, 0) * ∫ x in periodicSheetTubeᶜ,
      periodicPosteriorWeight epsilon x ∂volume

theorem integrable_periodicCollapsedRescaledSheetObservable
    (epsilon bound : ℝ) (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Integrable (fun x : ℝ × ℝ =>
      test (periodicCollapsedRescaledSheetMap epsilon x) * periodicPosteriorWeight epsilon x) volume := by
  have hbound_nonneg : 0 ≤ bound := le_trans (norm_nonneg _) (hbound (0, 0))
  have hmeas : AEStronglyMeasurable (fun x : ℝ × ℝ =>
      test (periodicCollapsedRescaledSheetMap epsilon x) * periodicPosteriorWeight epsilon x) volume := by
    exact ((hcontinuous.measurable.comp
      (measurable_periodicCollapsedRescaledSheetMap epsilon)).aestronglyMeasurable.mul
        (integrable_periodicPosteriorWeight epsilon).aestronglyMeasurable)
  refine ((integrable_periodicPosteriorWeight epsilon).const_mul bound).mono' hmeas ?_
  filter_upwards with x
  rw [norm_mul, Real.norm_of_nonneg (periodicPosteriorWeight_nonneg epsilon x)]
  exact mul_le_mul (hbound (periodicCollapsedRescaledSheetMap epsilon x)) le_rfl
    (periodicPosteriorWeight_nonneg epsilon x) hbound_nonneg

theorem integral_test_periodicCollapsedRescaledSheetMeasure
    (epsilon bound : ℝ) (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (hbound : ∀ p, ‖test p‖ ≤ bound) :
    (∫ p : ℝ × ℝ, test p ∂periodicCollapsedRescaledSheetMeasure epsilon) =
      periodicCollapsedRescaledSheetFunctional epsilon test := by
  classical
  rw [show (∫ p : ℝ × ℝ, test p ∂periodicCollapsedRescaledSheetMeasure epsilon) =
      ∫ x : ℝ × ℝ, test (periodicCollapsedRescaledSheetMap epsilon x)
        ∂periodicPosteriorMeasure epsilon by
        exact integral_map (measurable_periodicCollapsedRescaledSheetMap epsilon).aemeasurable
          hcontinuous.aestronglyMeasurable]
  have hdensity_meas : Measurable (fun x : ℝ × ℝ =>
      ENNReal.ofReal (periodicPosteriorWeight epsilon x)) :=
    (ENNReal.continuous_ofReal.comp
      (continuous_periodicPosteriorWeight epsilon)).measurable
  have hdensity_finite : ∀ᵐ x : ℝ × ℝ ∂volume,
      ENNReal.ofReal (periodicPosteriorWeight epsilon x) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  unfold periodicPosteriorMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hdensity_meas hdensity_finite]
  have htoReal : ∀ x : ℝ × ℝ,
      (ENNReal.ofReal (periodicPosteriorWeight epsilon x)).toReal =
        periodicPosteriorWeight epsilon x := fun x =>
    ENNReal.toReal_ofReal (periodicPosteriorWeight_nonneg epsilon x)
  simp_rw [htoReal, smul_eq_mul]
  rw [show (∫ x : ℝ × ℝ,
      periodicPosteriorWeight epsilon x * test (periodicCollapsedRescaledSheetMap epsilon x)
        ∂volume) =
      ∫ x : ℝ × ℝ,
        test (periodicCollapsedRescaledSheetMap epsilon x) * periodicPosteriorWeight epsilon x
          ∂volume by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with x
        ring]
  have hintegrable := integrable_periodicCollapsedRescaledSheetObservable
    epsilon bound test hcontinuous hbound
  have hsheet : MeasurableSet periodicSheetTube :=
    MeasurableSet.univ.prod measurableSet_Icc
  rw [show (∫ x : ℝ × ℝ,
      test (periodicCollapsedRescaledSheetMap epsilon x) * periodicPosteriorWeight epsilon x
        ∂volume) =
      (∫ x in periodicSheetTube,
        test (periodicCollapsedRescaledSheetMap epsilon x) * periodicPosteriorWeight epsilon x
          ∂volume) +
        ∫ x in periodicSheetTubeᶜ,
          test (periodicCollapsedRescaledSheetMap epsilon x) * periodicPosteriorWeight epsilon x
            ∂volume by
        exact (integral_add_compl hsheet hintegrable).symm]
  have hinside :
      (∫ x in periodicSheetTube,
        test (periodicCollapsedRescaledSheetMap epsilon x) * periodicPosteriorWeight epsilon x
          ∂volume) =
        ∫ x in periodicSheetTube,
          test (x.1, x.2 / epsilon) * periodicPosteriorWeight epsilon x ∂volume := by
    apply setIntegral_congr_fun hsheet
    intro x hx
    simp [periodicCollapsedRescaledSheetMap, hx]
  have houtside :
      (∫ x in periodicSheetTubeᶜ,
        test (periodicCollapsedRescaledSheetMap epsilon x) * periodicPosteriorWeight epsilon x
          ∂volume) =
        test (0, 0) * ∫ x in periodicSheetTubeᶜ,
          periodicPosteriorWeight epsilon x ∂volume := by
    rw [← MeasureTheory.integral_const_mul]
    apply setIntegral_congr_fun hsheet.compl
    intro x hx
    have hnot : x ∉ periodicSheetTube := by simpa using hx
    simp [periodicCollapsedRescaledSheetMap, hnot]
  rw [hinside, houtside]
  rfl

theorem periodicCollapsedRescaledSheetFunctional_tendsto
    (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Tendsto (fun epsilon : ℝ => periodicCollapsedRescaledSheetFunctional epsilon test)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∫ p : ℝ × ℝ,
        periodicSheetRescaledLimitObservableDensity test p ∂volume) /
        ∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume)) := by
  have htube := periodicPosteriorWeight_rescaledSheetTube_test_tendsto
    test hcontinuous bound hbound
  have hcomplement := periodicPosteriorWeight_sheetTube_compl_mass_tendsto_zero
  have hcollapsed : Tendsto (fun epsilon : ℝ => test ((0, 0) : ℝ × ℝ) *
      ∫ x in periodicSheetTubeᶜ, periodicPosteriorWeight epsilon x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 (test ((0, 0) : ℝ × ℝ) * 0)) :=
    tendsto_const_nhds.mul hcomplement
  have hsum := htube.add hcollapsed
  simpa [periodicCollapsedRescaledSheetFunctional, mul_zero, add_zero] using hsum

theorem integral_test_periodicSheetRescaledLimitMeasure
    (test : ℝ × ℝ → ℝ) :
    (∫ p : ℝ × ℝ, test p ∂periodicSheetRescaledLimitMeasure) =
      (∫ p : ℝ × ℝ,
        periodicSheetRescaledLimitObservableDensity test p ∂volume) /
        ∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume := by
  have hmeas : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (periodicSheetRescaledLimitNormalizedDensity p)) :=
    (ENNReal.continuous_ofReal.comp
      continuous_periodicSheetRescaledLimitNormalizedDensity).measurable
  have hfinite : ∀ᵐ p : ℝ × ℝ ∂volume,
      ENNReal.ofReal (periodicSheetRescaledLimitNormalizedDensity p) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  unfold periodicSheetRescaledLimitMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hfinite]
  have htoReal : ∀ p : ℝ × ℝ,
      (ENNReal.ofReal (periodicSheetRescaledLimitNormalizedDensity p)).toReal =
        periodicSheetRescaledLimitNormalizedDensity p := fun p =>
    ENNReal.toReal_ofReal (periodicSheetRescaledLimitNormalizedDensity_nonneg p)
  simp_rw [htoReal, smul_eq_mul]
  unfold periodicSheetRescaledLimitObservableDensity
  rw [← MeasureTheory.integral_div]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with p
  unfold periodicSheetRescaledLimitNormalizedDensity
  ring

/-- **Actual finite-noise posterior-law theorem for the periodic mixed
witness.**  The finite laws are pushforwards of normalized ambient posterior
measures; every bounded continuous, hence bounded-Lipschitz, test converges
to the named nonconstant-Gram limit after literal complement collapse. -/
theorem periodicCollapsedRescaledSheetMeasure_test_tendsto_periodicSheetRescaledLimitMeasure
    (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Tendsto (fun epsilon : ℝ =>
      ∫ p : ℝ × ℝ, test p ∂periodicCollapsedRescaledSheetMeasure epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, test p ∂periodicSheetRescaledLimitMeasure)) := by
  rw [integral_test_periodicSheetRescaledLimitMeasure]
  have hfunctional := periodicCollapsedRescaledSheetFunctional_tendsto
    test hcontinuous bound hbound
  apply Tendsto.congr' ?_ hfunctional
  filter_upwards with epsilon
  exact (integral_test_periodicCollapsedRescaledSheetMeasure
    epsilon bound test hcontinuous hbound).symm

theorem periodicCollapsedRescaledSheetMeasure_boundedLipschitzConverges :
    VPSP.P1StratifiedTaggedPosteriorLaw.BoundedLipschitzConverges
      periodicCollapsedRescaledSheetMeasure periodicSheetRescaledLimitMeasure := by
  intro test htest
  exact periodicCollapsedRescaledSheetMeasure_test_tendsto_periodicSheetRescaledLimitMeasure
    test htest.2.continuous 1 htest.1

end

end VPSP.P1PeriodicMixedCodimensionFullRescaledLaw

#print axioms VPSP.P1PeriodicMixedCodimensionFullRescaledLaw.periodicSheetRescaledObservableDensity_integral_tendsto
#print axioms VPSP.P1PeriodicMixedCodimensionFullRescaledLaw.periodicPosteriorWeight_rescaledSheetTube_test_tendsto
#print axioms VPSP.P1PeriodicMixedCodimensionFullRescaledLaw.periodicCollapsedRescaledSheetMeasure_isProbability
#print axioms VPSP.P1PeriodicMixedCodimensionFullRescaledLaw.periodicCollapsedRescaledSheetMeasure_test_tendsto_periodicSheetRescaledLimitMeasure
#print axioms VPSP.P1PeriodicMixedCodimensionFullRescaledLaw.periodicCollapsedRescaledSheetMeasure_boundedLipschitzConverges
