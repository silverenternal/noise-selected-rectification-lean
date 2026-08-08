import Research.NoiseSelectedRectification.P1MixedCodimensionRescaledSheet
import Research.NoiseSelectedRectification.P1StratifiedTaggedPosteriorLaw

/-!
# Full collapsed-rescaling posterior law for the mixed-codimension witness

The preceding mixed-witness module proved the law only for observables of the
tangential coordinate.  This module keeps both rescaled coordinates and
accounts for the physical complement explicitly: outside the selected sheet
half-tube the rescaling is sent to the fixed cemetery point `(0,0)`.  Since
the actual posterior mass of that complement tends to zero, this is a total
probability-law statement rather than a selected-chart calculation.

It remains an explicit-witness theorem.  It does not turn a fixed-output
coarea formula into a variable-rank theorem for an arbitrary nonlinear map.
-/

namespace VPSP.P1MixedCodimensionFullRescaledLaw

open Filter Topology MeasureTheory Set
open VPSP.P1MixedCodimensionPolynomialWitness
open VPSP.P1MixedCodimensionRescaledSheet

noncomputable section

/-- A bounded observable of both sheet coordinates against the literal
finite-noise rescaled density. -/
def sheetRescaledObservableDensity
    (test : ℝ × ℝ → ℝ) (epsilon : ℝ) (p : ℝ × ℝ) : ℝ :=
  test p * sheetRescaledDensity epsilon p

/-- The corresponding explicit limiting observable density. -/
def sheetRescaledLimitObservableDensity
    (test : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  test p * sheetRescaledLimitDensity p

theorem integrable_sheetRescaledObservableDensity
    {epsilon bound : ℝ} (hepsilon : 0 < epsilon)
    (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Integrable (sheetRescaledObservableDensity test epsilon) volume := by
  have hbound_nonneg : 0 ≤ bound := le_trans (norm_nonneg _) (hbound (0, 0))
  have hmeas : AEStronglyMeasurable
      (sheetRescaledObservableDensity test epsilon) volume := by
    unfold sheetRescaledObservableDensity
    exact (hcontinuous.aestronglyMeasurable.mul
      (integrable_sheetRescaledDensity hepsilon).aestronglyMeasurable)
  refine (integrable_sheetRescaledMajorant.const_mul bound).mono' hmeas ?_
  filter_upwards with p
  unfold sheetRescaledObservableDensity
  rw [norm_mul, Real.norm_of_nonneg (sheetRescaledDensity_le_majorant hepsilon p).1]
  exact mul_le_mul (hbound p) (sheetRescaledDensity_le_majorant hepsilon p).2
    (sheetRescaledDensity_le_majorant hepsilon p).1 hbound_nonneg

theorem integrable_sheetRescaledLimitObservableDensity
    (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Integrable (sheetRescaledLimitObservableDensity test) volume := by
  have hbound_nonneg : 0 ≤ bound := le_trans (norm_nonneg _) (hbound (0, 0))
  have hmeas : AEStronglyMeasurable
      (sheetRescaledLimitObservableDensity test) volume := by
    unfold sheetRescaledLimitObservableDensity
    exact (hcontinuous.mul continuous_sheetRescaledLimitDensity).aestronglyMeasurable
  refine (integrable_sheetRescaledMajorant.const_mul bound).mono' hmeas ?_
  filter_upwards with p
  unfold sheetRescaledLimitObservableDensity
  have hlimit_le : sheetRescaledLimitDensity p ≤ sheetRescaledMajorant p := by
    unfold sheetRescaledLimitDensity sheetRescaledMajorant
    apply mul_le_mul_of_nonneg_left
    · apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg p.1]
    · exact Real.exp_nonneg _
  rw [norm_mul, Real.norm_of_nonneg (sheetRescaledLimitDensity_nonneg p)]
  exact mul_le_mul (hbound p) hlimit_le (sheetRescaledLimitDensity_nonneg p) hbound_nonneg

/-- Dominated convergence for every bounded continuous test of the complete
rescaled sheet coordinate, not only for a tangential marginal. -/
theorem sheetRescaledObservableDensity_integral_tendsto
    (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Tendsto (fun epsilon : ℝ =>
      ∫ p : ℝ × ℝ, sheetRescaledObservableDensity test epsilon p ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ,
        sheetRescaledLimitObservableDensity test p ∂volume)) := by
  have hbound_nonneg : 0 ≤ bound := le_trans (norm_nonneg _) (hbound (0, 0))
  apply tendsto_integral_filter_of_dominated_convergence
    (fun p : ℝ × ℝ => bound * sheetRescaledMajorant p)
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact (integrable_sheetRescaledObservableDensity
      hepsilon test hcontinuous hbound).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact Filter.Eventually.of_forall fun p => by
      unfold sheetRescaledObservableDensity
      rw [norm_mul, Real.norm_of_nonneg (sheetRescaledDensity_le_majorant hepsilon p).1]
      exact mul_le_mul (hbound p) (sheetRescaledDensity_le_majorant hepsilon p).2
        (sheetRescaledDensity_le_majorant hepsilon p).1 hbound_nonneg
  · exact integrable_sheetRescaledMajorant.const_mul bound
  · exact Filter.Eventually.of_forall fun p => by
      simpa [sheetRescaledObservableDensity, sheetRescaledLimitObservableDensity] using
        (tendsto_const_nhds.mul (sheetRescaledDensity_tendsto p))

/-- Exact COV for a complete rescaled-sheet observable on the physical sheet
tube.  The `epsilon` Jacobian remains visible. -/
theorem sheetHalfTube_rescaledObservable_integral_eq_epsilon_mul_rescaled
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (test : ℝ × ℝ → ℝ) :
    (∫ x in sheetHalfTube,
      test (x.1, x.2 / epsilon) * mixedPosteriorDensity epsilon x ∂volume) =
      epsilon * ∫ p : ℝ × ℝ,
        sheetRescaledObservableDensity test epsilon p ∂volume := by
  have hwindow_measurable : MeasurableSet (sheetRescaledWindow epsilon) :=
    measurableSet_sheetRescaledWindow epsilon
  have hchange := VPSP.P1TwoVariableTubeJacobian.integralOn_image_eq_integralOn_abs_det_fderiv_mul
    (sheetRescaling epsilon) (fun _ => sheetRescalingDerivative epsilon) (sheetRescaledWindow epsilon)
    hwindow_measurable
    (fun p _ => (hasFDerivAt_sheetRescaling epsilon p).hasFDerivWithinAt)
    ((sheetRescaling_bijective (ne_of_gt hepsilon)).injective.injOn)
    (fun x => test (x.1, x.2 / epsilon) * mixedPosteriorDensity epsilon x)
  rw [sheetRescaling_image_window (ne_of_gt hepsilon)] at hchange
  calc
    ∫ x in sheetHalfTube,
        test (x.1, x.2 / epsilon) * mixedPosteriorDensity epsilon x ∂volume =
      ∫ p in sheetRescaledWindow epsilon,
        |(sheetRescalingDerivative epsilon).det| *
          (test ((sheetRescaling epsilon p).1,
            (sheetRescaling epsilon p).2 / epsilon) *
            mixedPosteriorDensity epsilon (sheetRescaling epsilon p)) ∂volume := hchange
    _ = ∫ p in sheetRescaledWindow epsilon,
        epsilon * (test p * mixedPosteriorDensity epsilon (p.1, epsilon * p.2)) ∂volume := by
      apply setIntegral_congr_fun hwindow_measurable
      intro p _
      rw [sheetRescalingDerivative_det, abs_of_pos hepsilon]
      unfold sheetRescaling
      field_simp [ne_of_gt hepsilon]
    _ = epsilon * ∫ p in sheetRescaledWindow epsilon,
        test p * mixedPosteriorDensity epsilon (p.1, epsilon * p.2) ∂volume := by
      rw [MeasureTheory.integral_const_mul]
    _ = epsilon * ∫ p : ℝ × ℝ,
        sheetRescaledObservableDensity test epsilon p ∂volume := by
      congr 1
      unfold sheetRescaledObservableDensity sheetRescaledDensity
      rw [← MeasureTheory.integral_indicator hwindow_measurable]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with p
      by_cases hp : p ∈ sheetRescaledWindow epsilon
      · simp [Set.indicator_of_mem hp]
      · simp [Set.indicator_of_notMem hp]

theorem integrable_rescaledObservable_mul_mixedPosteriorDensity
    (epsilon : ℝ) (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Integrable (fun x : ℝ × ℝ =>
      test (x.1, x.2 / epsilon) * mixedPosteriorDensity epsilon x) volume := by
  have hbound_nonneg : 0 ≤ bound := le_trans (norm_nonneg _) (hbound (0, 0))
  have htest_continuous : Continuous (fun x : ℝ × ℝ => test (x.1, x.2 / epsilon)) := by
    apply hcontinuous.comp
    fun_prop
  have hmeas : AEStronglyMeasurable (fun x : ℝ × ℝ =>
      test (x.1, x.2 / epsilon) * mixedPosteriorDensity epsilon x) volume :=
    (htest_continuous.mul (continuous_mixedPosteriorDensity epsilon)).aestronglyMeasurable
  refine (integrable_gaussianPrior.const_mul bound).mono' hmeas ?_
  filter_upwards with x
  rw [norm_mul, Real.norm_of_nonneg (mixedPosteriorDensity_nonneg epsilon x)]
  exact mul_le_mul (hbound (x.1, x.2 / epsilon))
    (mixedPosteriorDensity_le_gaussianPrior epsilon x)
    (mixedPosteriorDensity_nonneg epsilon x) hbound_nonneg

/-- The globally normalized posterior, restricted to the physical sheet and
rescaled in both coordinates, has the explicit two-dimensional limit. -/
theorem mixedPosteriorWeight_rescaledSheetTube_test_tendsto
    (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Tendsto (fun epsilon : ℝ =>
      ∫ x in sheetHalfTube,
        test (x.1, x.2 / epsilon) * mixedPosteriorWeight epsilon x ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∫ p : ℝ × ℝ,
        sheetRescaledLimitObservableDensity test p ∂volume) /
        ∫ p : ℝ × ℝ, sheetRescaledLimitDensity p ∂volume)) := by
  have hnum := sheetRescaledObservableDensity_integral_tendsto test hcontinuous bound hbound
  have hden := inv_mul_mixedEvidence_tendsto_sheetRescaledLimit
  have hden_ne : (∫ p : ℝ × ℝ, sheetRescaledLimitDensity p ∂volume) ≠ 0 :=
    ne_of_gt sheetRescaledLimitDensity_integral_pos
  have hquot := hnum.div hden hden_ne
  apply Tendsto.congr' ?_ hquot
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  have hpositive : 0 < epsilon := hepsilon
  symm
  calc
    ∫ x in sheetHalfTube,
        test (x.1, x.2 / epsilon) * mixedPosteriorWeight epsilon x ∂volume =
      (∫ x in sheetHalfTube,
        test (x.1, x.2 / epsilon) * mixedPosteriorDensity epsilon x ∂volume) /
        mixedEvidence epsilon := by
          unfold mixedPosteriorWeight
          rw [← MeasureTheory.integral_div]
          apply MeasureTheory.integral_congr_ae
          filter_upwards with x
          ring
    _ = (epsilon⁻¹ * ∫ x in sheetHalfTube,
        test (x.1, x.2 / epsilon) * mixedPosteriorDensity epsilon x ∂volume) /
        (epsilon⁻¹ * mixedEvidence epsilon) := by
          field_simp [ne_of_gt hpositive, (mixedEvidence_pos epsilon).ne']
    _ = (∫ p : ℝ × ℝ,
        sheetRescaledObservableDensity test epsilon p ∂volume) /
        (epsilon⁻¹ * mixedEvidence epsilon) := by
          rw [sheetHalfTube_rescaledObservable_integral_eq_epsilon_mul_rescaled hpositive]
          field_simp [ne_of_gt hpositive]

/-- The total rescaling sends the physical complement to a fixed cemetery
point. This exact test functional includes every posterior branch instead of
silently dropping the isolated component or the exterior region. -/
def collapsedRescaledSheetFunctional (epsilon : ℝ) (test : ℝ × ℝ → ℝ) : ℝ :=
  (∫ x in sheetHalfTube,
    test (x.1, x.2 / epsilon) * mixedPosteriorWeight epsilon x ∂volume) +
    test (0, 0) * ∫ x in sheetHalfTubeᶜ, mixedPosteriorWeight epsilon x ∂volume

/-- The normalized ambient density of the mixed witness, represented as an
actual probability measure.  This prevents the subsequent collapse result
from being only a family of quotient functionals. -/
def mixedPosteriorMeasure (epsilon : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity (fun x => ENNReal.ofReal (mixedPosteriorWeight epsilon x))

theorem continuous_mixedPosteriorWeight (epsilon : ℝ) :
    Continuous (mixedPosteriorWeight epsilon) := by
  unfold mixedPosteriorWeight
  exact continuous_mixedPosteriorDensity epsilon |>.div_const _

theorem mixedPosteriorMeasure_univ (epsilon : ℝ) :
    mixedPosteriorMeasure epsilon Set.univ = 1 := by
  unfold mixedPosteriorMeasure
  rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (integrable_mixedPosteriorWeight epsilon)
      (Filter.Eventually.of_forall (mixedPosteriorWeight_nonneg epsilon)),
    integral_mixedPosteriorWeight_eq_one]
  norm_num

theorem mixedPosteriorMeasure_isProbability (epsilon : ℝ) :
    IsProbabilityMeasure (mixedPosteriorMeasure epsilon) :=
  ⟨mixedPosteriorMeasure_univ epsilon⟩

/-- The literal total rescaling used by the mixed witness.  On the selected
sheet tube it records both sheet coordinates with the normal direction scaled
by `epsilon`; every other physical point is sent to the declared cemetery
coordinate `(0,0)`. -/
noncomputable def collapsedRescaledSheetMap (epsilon : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := by
  classical
  exact if x ∈ sheetHalfTube then (x.1, x.2 / epsilon) else (0, 0)

theorem measurable_collapsedRescaledSheetMap (epsilon : ℝ) :
    Measurable (collapsedRescaledSheetMap epsilon) := by
  classical
  unfold collapsedRescaledSheetMap
  apply Measurable.ite (MeasurableSet.univ.prod measurableSet_Icc)
  · fun_prop
  · fun_prop

/-- The finite-noise collapsed law is the pushforward of the actual normalized
ambient posterior through `collapsedRescaledSheetMap`. -/
def collapsedRescaledSheetMeasure (epsilon : ℝ) : Measure (ℝ × ℝ) :=
  Measure.map (collapsedRescaledSheetMap epsilon) (mixedPosteriorMeasure epsilon)

theorem collapsedRescaledSheetMeasure_isProbability (epsilon : ℝ) :
    IsProbabilityMeasure (collapsedRescaledSheetMeasure epsilon) := by
  unfold collapsedRescaledSheetMeasure
  letI : IsProbabilityMeasure (mixedPosteriorMeasure epsilon) :=
    mixedPosteriorMeasure_isProbability epsilon
  exact Measure.isProbabilityMeasure_map
    (measurable_collapsedRescaledSheetMap epsilon).aemeasurable

theorem integrable_collapsedRescaledSheetObservable
    (epsilon bound : ℝ) (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Integrable (fun x : ℝ × ℝ =>
      test (collapsedRescaledSheetMap epsilon x) * mixedPosteriorWeight epsilon x) volume := by
  have hbound_nonneg : 0 ≤ bound := le_trans (norm_nonneg _) (hbound (0, 0))
  have hmeas : AEStronglyMeasurable (fun x : ℝ × ℝ =>
      test (collapsedRescaledSheetMap epsilon x) * mixedPosteriorWeight epsilon x) volume := by
    exact ((hcontinuous.measurable.comp
      (measurable_collapsedRescaledSheetMap epsilon)).aestronglyMeasurable.mul
        (integrable_mixedPosteriorWeight epsilon).aestronglyMeasurable)
  refine ((integrable_mixedPosteriorWeight epsilon).const_mul bound).mono' hmeas ?_
  filter_upwards with x
  rw [norm_mul, Real.norm_of_nonneg (mixedPosteriorWeight_nonneg epsilon x)]
  exact mul_le_mul (hbound (collapsedRescaledSheetMap epsilon x)) le_rfl
    (mixedPosteriorWeight_nonneg epsilon x) hbound_nonneg

/-- Integration against the explicitly constructed finite-noise collapsed
posterior law is exactly the previously retained tube-plus-cemetery
functional.  The equality keeps the complement mass; it does not identify a
selected chart integral with a probability law. -/
theorem integral_test_collapsedRescaledSheetMeasure
    (epsilon bound : ℝ) (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (hbound : ∀ p, ‖test p‖ ≤ bound) :
    (∫ p : ℝ × ℝ, test p ∂collapsedRescaledSheetMeasure epsilon) =
      collapsedRescaledSheetFunctional epsilon test := by
  classical
  rw [show (∫ p : ℝ × ℝ, test p ∂collapsedRescaledSheetMeasure epsilon) =
      ∫ x : ℝ × ℝ, test (collapsedRescaledSheetMap epsilon x) ∂mixedPosteriorMeasure epsilon by
        exact integral_map (measurable_collapsedRescaledSheetMap epsilon).aemeasurable
          hcontinuous.aestronglyMeasurable]
  have hdensity_meas : Measurable (fun x : ℝ × ℝ =>
      ENNReal.ofReal (mixedPosteriorWeight epsilon x)) :=
    (ENNReal.continuous_ofReal.comp
      (continuous_mixedPosteriorWeight epsilon)).measurable
  have hdensity_finite : ∀ᵐ x : ℝ × ℝ ∂volume,
      ENNReal.ofReal (mixedPosteriorWeight epsilon x) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  unfold mixedPosteriorMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hdensity_meas hdensity_finite]
  have htoReal : ∀ x : ℝ × ℝ,
      (ENNReal.ofReal (mixedPosteriorWeight epsilon x)).toReal =
        mixedPosteriorWeight epsilon x := fun x =>
    ENNReal.toReal_ofReal (mixedPosteriorWeight_nonneg epsilon x)
  simp_rw [htoReal, smul_eq_mul]
  rw [show (∫ x : ℝ × ℝ,
      mixedPosteriorWeight epsilon x * test (collapsedRescaledSheetMap epsilon x) ∂volume) =
      ∫ x : ℝ × ℝ,
        test (collapsedRescaledSheetMap epsilon x) * mixedPosteriorWeight epsilon x ∂volume by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with x
        ring]
  have hintegrable := integrable_collapsedRescaledSheetObservable
    epsilon bound test hcontinuous hbound
  have hsheet : MeasurableSet sheetHalfTube :=
    MeasurableSet.univ.prod measurableSet_Icc
  rw [show (∫ x : ℝ × ℝ,
      test (collapsedRescaledSheetMap epsilon x) * mixedPosteriorWeight epsilon x ∂volume) =
      (∫ x in sheetHalfTube,
        test (collapsedRescaledSheetMap epsilon x) * mixedPosteriorWeight epsilon x ∂volume) +
        ∫ x in sheetHalfTubeᶜ,
          test (collapsedRescaledSheetMap epsilon x) * mixedPosteriorWeight epsilon x ∂volume by
        exact (integral_add_compl hsheet hintegrable).symm]
  have hinside :
      (∫ x in sheetHalfTube,
        test (collapsedRescaledSheetMap epsilon x) * mixedPosteriorWeight epsilon x ∂volume) =
        ∫ x in sheetHalfTube,
          test (x.1, x.2 / epsilon) * mixedPosteriorWeight epsilon x ∂volume := by
    apply setIntegral_congr_fun hsheet
    intro x hx
    simp [collapsedRescaledSheetMap, hx]
  have houtside :
      (∫ x in sheetHalfTubeᶜ,
        test (collapsedRescaledSheetMap epsilon x) * mixedPosteriorWeight epsilon x ∂volume) =
        test (0, 0) * ∫ x in sheetHalfTubeᶜ,
          mixedPosteriorWeight epsilon x ∂volume := by
    rw [← MeasureTheory.integral_const_mul]
    apply setIntegral_congr_fun hsheet.compl
    intro x hx
    have hnot : x ∉ sheetHalfTube := by simpa using hx
    simp [collapsedRescaledSheetMap, hnot]
  rw [hinside, houtside]
  rfl

theorem collapsedRescaledSheetFunctional_tendsto
    (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Tendsto (fun epsilon : ℝ => collapsedRescaledSheetFunctional epsilon test)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∫ p : ℝ × ℝ,
        sheetRescaledLimitObservableDensity test p ∂volume) /
        ∫ p : ℝ × ℝ, sheetRescaledLimitDensity p ∂volume)) := by
  have htube := mixedPosteriorWeight_rescaledSheetTube_test_tendsto
    test hcontinuous bound hbound
  have hcomplement := mixedPosteriorWeight_sheetHalfTube_compl_mass_tendsto_zero
  have hcollapsed : Tendsto (fun epsilon : ℝ => test ((0, 0) : ℝ × ℝ) *
      ∫ x in sheetHalfTubeᶜ, mixedPosteriorWeight epsilon x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 (test ((0, 0) : ℝ × ℝ) * 0)) :=
    tendsto_const_nhds.mul hcomplement
  have hsum := htube.add hcollapsed
  simpa [collapsedRescaledSheetFunctional, mul_zero, add_zero] using hsum

/-- Integration against the named rescaled-sheet probability is the full
two-coordinate normalized density functional. -/
theorem integral_test_sheetRescaledLimitMeasure
    (test : ℝ × ℝ → ℝ) :
    (∫ p : ℝ × ℝ, test p ∂sheetRescaledLimitMeasure) =
      (∫ p : ℝ × ℝ,
        sheetRescaledLimitObservableDensity test p ∂volume) /
        ∫ p : ℝ × ℝ, sheetRescaledLimitDensity p ∂volume := by
  have hmeas : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (sheetRescaledLimitNormalizedDensity p)) :=
    (ENNReal.continuous_ofReal.comp
      continuous_sheetRescaledLimitNormalizedDensity).measurable
  have hfinite : ∀ᵐ p : ℝ × ℝ ∂volume,
      ENNReal.ofReal (sheetRescaledLimitNormalizedDensity p) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  unfold sheetRescaledLimitMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hfinite]
  have htoReal : ∀ p : ℝ × ℝ,
      (ENNReal.ofReal (sheetRescaledLimitNormalizedDensity p)).toReal =
        sheetRescaledLimitNormalizedDensity p := fun p =>
    ENNReal.toReal_ofReal (sheetRescaledLimitNormalizedDensity_nonneg p)
  simp_rw [htoReal, smul_eq_mul]
  unfold sheetRescaledLimitObservableDensity
  rw [← MeasureTheory.integral_div]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with p
  unfold sheetRescaledLimitNormalizedDensity
  ring

/-- **Actual full rescaled posterior-law theorem for the mixed witness.**
Every bounded continuous test of the two rescaled coordinates converges after
the literal non-sheet posterior mass is assigned to a cemetery point. Hence
the theorem applies in particular to every bounded-Lipschitz test. -/
theorem collapsedRescaledSheetFunctional_tendsto_sheetRescaledLimitMeasure
    (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Tendsto (fun epsilon : ℝ => collapsedRescaledSheetFunctional epsilon test)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, test p ∂sheetRescaledLimitMeasure)) := by
  rw [integral_test_sheetRescaledLimitMeasure]
  exact collapsedRescaledSheetFunctional_tendsto test hcontinuous bound hbound

/-- **Actual finite-noise posterior-law convergence for the mixed witness.**
The finite laws are explicitly constructed pushforwards of normalized ambient
posterior measures, not syntactic local integrals.  Every bounded continuous
test (and therefore every bounded-Lipschitz test) converges to the named
rescaled limit probability measure after the literal tube/complement collapse. -/
theorem collapsedRescaledSheetMeasure_test_tendsto_sheetRescaledLimitMeasure
    (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Tendsto (fun epsilon : ℝ =>
      ∫ p : ℝ × ℝ, test p ∂collapsedRescaledSheetMeasure epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, test p ∂sheetRescaledLimitMeasure)) := by
  have hfunctional :=
    collapsedRescaledSheetFunctional_tendsto_sheetRescaledLimitMeasure
      test hcontinuous bound hbound
  apply Tendsto.congr' ?_ hfunctional
  filter_upwards with epsilon
  exact (integral_test_collapsedRescaledSheetMeasure
    epsilon bound test hcontinuous hbound).symm

/-- The preceding complete finite-law theorem gives the named
bounded-Lipschitz convergence statement for the mixed-rank polynomial
witness.  This is intentionally a theorem about its literal posterior
pushforward and cemetery map, not an assertion for arbitrary clean
variable-codimension fibres. -/
theorem collapsedRescaledSheetMeasure_boundedLipschitzConverges :
    VPSP.P1StratifiedTaggedPosteriorLaw.BoundedLipschitzConverges
      collapsedRescaledSheetMeasure sheetRescaledLimitMeasure := by
  intro test htest
  exact collapsedRescaledSheetMeasure_test_tendsto_sheetRescaledLimitMeasure
    test htest.2.continuous 1 htest.1

end

end VPSP.P1MixedCodimensionFullRescaledLaw

#print axioms VPSP.P1MixedCodimensionFullRescaledLaw.sheetRescaledObservableDensity_integral_tendsto
#print axioms VPSP.P1MixedCodimensionFullRescaledLaw.mixedPosteriorWeight_rescaledSheetTube_test_tendsto
#print axioms VPSP.P1MixedCodimensionFullRescaledLaw.mixedPosteriorMeasure_isProbability
#print axioms VPSP.P1MixedCodimensionFullRescaledLaw.collapsedRescaledSheetMeasure_isProbability
#print axioms VPSP.P1MixedCodimensionFullRescaledLaw.integral_test_collapsedRescaledSheetMeasure
#print axioms VPSP.P1MixedCodimensionFullRescaledLaw.collapsedRescaledSheetFunctional_tendsto_sheetRescaledLimitMeasure
#print axioms VPSP.P1MixedCodimensionFullRescaledLaw.collapsedRescaledSheetMeasure_test_tendsto_sheetRescaledLimitMeasure
#print axioms VPSP.P1MixedCodimensionFullRescaledLaw.collapsedRescaledSheetMeasure_boundedLipschitzConverges
