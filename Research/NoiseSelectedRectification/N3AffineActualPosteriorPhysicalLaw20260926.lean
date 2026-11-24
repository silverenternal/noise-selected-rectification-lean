import Research.NoiseSelectedRectification.N1AffineActualPosteriorProductFactorization20260924
import Research.NoiseSelectedRectification.P2NSRSDerivedPosteriorComplement
import Research.NoiseSelectedRectification.N3AffineActualComplementLimit20260926
import Research.NoiseSelectedRectification.N1AffineFixedCandidatePosteriorComplement20260924
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Physical-coordinate weak limit of the genuine affine residual posterior. -/

namespace VPSP.N3AffineActualPosteriorPhysicalLaw20260926

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetGaussianPrior20260923
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineExplicitRawCoordinateBridge20260924
open VPSP.N1AffineHorizontalGaussianTransport20260924
open VPSP.P2NSRSDerivedPosteriorComplement
open VPSP.N1AffineActualPosteriorProductFactorization20260924
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.N1AffineFixedCandidatePosteriorComplement20260924

noncomputable section

/-- The physically named zero-fibre limit: a standard tangent Gaussian
transported by the actual horizontal embedding. -/
def affineActualZeroFibreGaussianLaw : Measure (NSRSAmbient 2) :=
  Measure.map affineSheetHorizontalParam (gaussianReal 0 1)

instance affineActualZeroFibreGaussianLaw_isProbability :
    IsProbabilityMeasure affineActualZeroFibreGaussianLaw := by
  unfold affineActualZeroFibreGaussianLaw
  exact Measure.isProbabilityMeasure_map
    affineSheetHorizontalParam_isometry.continuous.measurable.aemeasurable

theorem affineActualZeroFibreGaussianLaw_zeroFibre :
    affineActualZeroFibreGaussianLaw affineSheetNSRSSkeleton.zeroFibre = 1 := by
  rw [← range_affineSheetHorizontalParam_eq_zeroFibre]
  unfold affineActualZeroFibreGaussianLaw
  rw [Measure.map_apply
    affineSheetHorizontalParam_isometry.continuous.measurable
    (by rw [range_affineSheetHorizontalParam_eq_zeroFibre]
        rw [affineSheetNSRSSkeleton_zeroFibre]
        exact measurable_affineSheetPlaneStratum ())]
  simp

/-- The normal marginal of the genuine posterior, as a pushforward rather
than an independently normalized surrogate. -/
theorem map_normal_actualResidualPosterior
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Measure.map (fun z : NSRSAmbient 2 =>
      (affineSheetGlobalProductCoordinate z).1)
      (residualPosteriorMeasure affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon) =
      affineActualNormalPosteriorFactor epsilon := by
  letI : Fact (0 < epsilon) := ⟨hepsilon⟩
  rw [show (fun z : NSRSAmbient 2 =>
      (affineSheetGlobalProductCoordinate z).1) =
      Prod.fst ∘ affineSheetGlobalProductCoordinate by rfl]
  rw [← Measure.map_map measurable_fst
    continuous_affineSheetGlobalProductCoordinate.measurable]
  rw [map_actualResidualPosterior_eq_normal_prod_tangent hepsilon,
    Measure.map_fst_prod]
  simp

/-- Exact identification of the normal tail with a literal residual tail
under the complete physical posterior. -/
theorem affineActualNormalPosteriorFactor_tail_eq_residualTail
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (delta : ℝ) :
    affineActualNormalPosteriorFactor epsilon {a : ℝ | delta ≤ |a|} =
      residualPosteriorMeasure affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon
        {z : NSRSAmbient 2 |
          delta ≤ ‖affineSheetNSRSSkeleton.residual z‖} := by
  rw [← map_normal_actualResidualPosterior hepsilon]
  have hS : MeasurableSet {a : ℝ | delta ≤ |a|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  change (Measure.map (Prod.fst ∘ affineSheetGlobalProductCoordinate)
      (residualPosteriorMeasure affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon))
      {a : ℝ | delta ≤ |a|} = _
  rw [Measure.map_apply
    (continuous_fst.comp continuous_affineSheetGlobalProductCoordinate).measurable hS]
  congr 1
  ext z
  have hres := affineSheet_residual_globalInv
    (affineSheetGlobalProductCoordinate z).1
    (affineSheetGlobalProductCoordinate z).2
  rw [affineSheetGlobalProductCoordinate_left_inv] at hres
  change delta ≤ |(affineSheetGlobalProductCoordinate z).1| ↔
    delta ≤ ‖affineSheetNSRSSkeleton.residual z‖
  rw [hres]
  simp [scalarToLine, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

/-- The exact normal posterior concentrates at the zero normal fibre. -/
theorem tendsto_affineActualNormalPosteriorFactor_tail_toReal_zero
    (delta : ℝ) (hdelta : 0 < delta) :
    Tendsto (fun epsilon : ℝ =>
      (affineActualNormalPosteriorFactor epsilon
        {a : ℝ | delta ≤ |a|}).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  letI : IsProbabilityMeasure affineSheetStandardGaussianPrior :=
    affineSheet_standardGaussianPrior_isProbability
  have h := tendsto_residualPosteriorMeasure_residual_ge_toReal_zero
      affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership
      (⟨affineSheetHorizontalParam 0, by
        rw [← range_affineSheetHorizontalParam_eq_zeroFibre]
        exact ⟨0, rfl⟩⟩)
      affineSheetStandardGaussianPrior
      affineSheet_standardGaussianPriorCompatibility delta hdelta
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  exact congrArg ENNReal.toReal
    (affineActualNormalPosteriorFactor_tail_eq_residualTail hepsilon delta).symm

/-- The exact tangent marginal fixes the integral of every physical test
pulled back along the horizontal zero-fibre projection. -/
theorem integral_affineActualPosterior_horizontalProjection
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (test : NSRSAmbient 2 → ℝ)
    (htest : Continuous test) :
    (∫ z, test (affineSheetHorizontalParam
      (affineSheetGlobalProductCoordinate z).2)
      ∂residualPosteriorMeasure affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon) =
      ∫ t, test (affineSheetHorizontalParam t) ∂gaussianReal 0 1 := by
  let tangent : NSRSAmbient 2 → ℝ :=
    fun z => (affineSheetGlobalProductCoordinate z).2
  have htangent : Measurable tangent :=
    (continuous_snd.comp continuous_affineSheetGlobalProductCoordinate).measurable
  have htestmeas : AEStronglyMeasurable
      (fun t : ℝ => test (affineSheetHorizontalParam t))
      (Measure.map tangent
        (residualPosteriorMeasure affineSheetNSRSSkeleton
          affineSheetStandardGaussianPrior epsilon)) :=
    (htest.comp affineSheetHorizontalParam_isometry.continuous).measurable.aestronglyMeasurable
  rw [← integral_map htangent.aemeasurable htestmeas]
  exact congrArg (fun μ : Measure ℝ =>
    ∫ t, test (affineSheetHorizontalParam t) ∂μ)
    (map_tangent_actualResidualPosterior hepsilon)

/-- Quantitative coupling bound: project the actual posterior to its
zero-fibre tangent point, charging the exceptional normal tail only once. -/
theorem affineActualPosterior_BL_projection_error_le
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (test : NSRSAmbient 2 → ℝ) (htest : IsUnitBoundedLipschitz test)
    (delta : ℝ) (hdelta : 0 < delta) :
    |(∫ z, test z ∂residualPosteriorMeasure affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon) -
      ∫ t, test (affineSheetHorizontalParam t) ∂gaussianReal 0 1| ≤
      delta + 2 * (affineActualNormalPosteriorFactor epsilon
        {a : ℝ | delta ≤ |a|}).toReal := by
  letI : IsProbabilityMeasure affineSheetStandardGaussianPrior :=
    affineSheet_standardGaussianPrior_isProbability
  letI : IsProbabilityMeasure
      (residualPosteriorMeasure affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon) :=
    residualPosteriorMeasure_isProbability affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetStandardGaussianPrior hepsilon
  let μ := residualPosteriorMeasure affineSheetNSRSSkeleton
    affineSheetStandardGaussianPrior epsilon
  let P : NSRSAmbient 2 → NSRSAmbient 2 :=
    fun z => affineSheetHorizontalParam (affineSheetGlobalProductCoordinate z).2
  let bad : Set (NSRSAmbient 2) :=
    {z | delta ≤ |(affineSheetGlobalProductCoordinate z).1|}
  let f : NSRSAmbient 2 → ℝ := fun z => test z - test (P z)
  have hP : Continuous P :=
    affineSheetHorizontalParam_isometry.continuous.comp
      (continuous_snd.comp continuous_affineSheetGlobalProductCoordinate)
  have hbad : MeasurableSet bad := by
    unfold bad
    exact measurableSet_le measurable_const
      (continuous_abs.comp
        (continuous_fst.comp continuous_affineSheetGlobalProductCoordinate)).measurable
  have hf : Integrable f μ := by
    apply Integrable.of_bound (C := 2)
    · exact (htest.2.continuous.measurable.sub
        (htest.2.continuous.comp hP).measurable).aestronglyMeasurable
    · apply ae_of_all
      intro z
      change ‖test z - test (P z)‖ ≤ (2 : ℝ)
      calc
        ‖test z - test (P z)‖ ≤ ‖test z‖ + ‖test (P z)‖ := norm_sub_le _ _
        _ ≤ 2 := by linarith [htest.1 z, htest.1 (P z)]
  have hgoodBound : ∀ z ∈ badᶜ, ‖f z‖ ≤ delta := by
    intro z hz
    have hnorm : ‖affineSheetNSRSSkeleton.residual z‖ < delta := by
      have hres := affineSheet_residual_globalInv
        (affineSheetGlobalProductCoordinate z).1
        (affineSheetGlobalProductCoordinate z).2
      rw [affineSheetGlobalProductCoordinate_left_inv] at hres
      have hn : ‖affineSheetNSRSSkeleton.residual z‖ =
          |(affineSheetGlobalProductCoordinate z).1| := by
        rw [hres]
        simp [scalarToLine, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
      rw [hn]
      exact lt_of_not_ge hz
    change ‖test z - test (P z)‖ ≤ delta
    exact (htest.2.dist_le_mul z (P z)).trans
      (by simpa [P] using (dist_affineHorizontalProjection_eq_residualNorm z).le.trans hnorm.le)
  have hbadBound : ∀ z ∈ bad, ‖f z‖ ≤ (2 : ℝ) := by
    intro z _
    change ‖test z - test (P z)‖ ≤ (2 : ℝ)
    linarith [norm_sub_le (test z) (test (P z)), htest.1 z, htest.1 (P z)]
  have hgood := norm_setIntegral_le_of_norm_le_const
    (μ := μ) (f := f) (s := badᶜ) (by exact measure_lt_top _ _) hgoodBound
  have hbadInt := norm_setIntegral_le_of_norm_le_const
    (μ := μ) (f := f) (s := bad) (by exact measure_lt_top _ _) hbadBound
  have hmass : μ.real badᶜ ≤ 1 := by
    have hle : μ badᶜ ≤ μ Set.univ := measure_mono (subset_univ _)
    rw [measure_univ] at hle
    simpa only [Measure.real, ENNReal.toReal_one] using
      (ENNReal.toReal_mono (by norm_num : (1 : ℝ≥0∞) ≠ ∞) hle)
  have hbadEq : bad =
      {z : NSRSAmbient 2 | delta ≤ ‖affineSheetNSRSSkeleton.residual z‖} := by
    ext z
    change delta ≤ |(affineSheetGlobalProductCoordinate z).1| ↔
      delta ≤ ‖affineSheetNSRSSkeleton.residual z‖
    have hres := affineSheet_residual_globalInv
      (affineSheetGlobalProductCoordinate z).1
      (affineSheetGlobalProductCoordinate z).2
    rw [affineSheetGlobalProductCoordinate_left_inv] at hres
    rw [hres]
    simp [scalarToLine, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  have htail : μ.real bad =
      (affineActualNormalPosteriorFactor epsilon
        {a : ℝ | delta ≤ |a|}).toReal := by
    rw [affineActualNormalPosteriorFactor_tail_eq_residualTail hepsilon delta]
    simp only [Measure.real, hbadEq, μ]
  have hsplit : ∫ z, f z ∂μ =
      (∫ z in badᶜ, f z ∂μ) + ∫ z in bad, f z ∂μ := by
    simpa only [compl_compl] using (integral_add_compl hbad.compl hf).symm
  have herror : ‖∫ z, f z ∂μ‖ ≤ delta + 2 * μ.real bad := by
    rw [hsplit]
    calc
      ‖(∫ z in badᶜ, f z ∂μ) + ∫ z in bad, f z ∂μ‖ ≤
          ‖∫ z in badᶜ, f z ∂μ‖ + ‖∫ z in bad, f z ∂μ‖ := norm_add_le _ _
      _ ≤ delta * μ.real badᶜ + 2 * μ.real bad := add_le_add hgood hbadInt
      _ ≤ delta + 2 * μ.real bad := by
        have hh := mul_le_mul_of_nonneg_left hmass hdelta.le
        nlinarith
  have htestInt : Integrable test μ := by
    apply Integrable.of_bound (C := 1)
    · exact htest.2.continuous.measurable.aestronglyMeasurable
    · exact Filter.Eventually.of_forall htest.1
  have hprojInt : Integrable (fun z => test (P z)) μ := by
    apply Integrable.of_bound (C := 1)
    · exact (htest.2.continuous.comp hP).measurable.aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun z => htest.1 (P z))
  rw [← integral_affineActualPosterior_horizontalProjection hepsilon test
    htest.2.continuous]
  rw [← integral_sub htestInt hprojInt]
  simpa only [Real.norm_eq_abs, f, μ, P, htail] using herror

/-- Every unit bounded-Lipschitz physical observable converges to the
standard tangent Gaussian evaluated on the literal zero fibre. -/
theorem tendsto_affineActualPosterior_BL_integral
    (test : NSRSAmbient 2 → ℝ) (htest : IsUnitBoundedLipschitz test) :
    Tendsto (fun epsilon : ℝ =>
      ∫ z, test z ∂residualPosteriorMeasure affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ t, test (affineSheetHorizontalParam t) ∂gaussianReal 0 1)) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  have hdelta : 0 < η / 2 := by linarith
  have hquarter : 0 < η / 4 := by linarith
  have htail := Metric.tendsto_nhds.mp
    (tendsto_affineActualNormalPosteriorFactor_tail_toReal_zero
      (η / 2) hdelta) (η / 4) hquarter
  filter_upwards [htail, self_mem_nhdsWithin] with epsilon htailε hepsilon
  have hbound := affineActualPosterior_BL_projection_error_le
    hepsilon test htest (η / 2) hdelta
  rw [Real.dist_eq]
  have htailnonneg : 0 ≤
      (affineActualNormalPosteriorFactor epsilon
        {a : ℝ | η / 2 ≤ |a|}).toReal := ENNReal.toReal_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg htailnonneg] at htailε
  linarith

/-- The genuine affine posterior converges in the project's unit-BL sense
to a named physical probability law supported on the affine zero fibre. -/
theorem affineActualPosterior_boundedLipschitzConverges_zeroFibreGaussian :
    BoundedLipschitzConverges
      (fun epsilon => residualPosteriorMeasure affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon)
      affineActualZeroFibreGaussianLaw := by
  intro test htest
  have hlimit := tendsto_affineActualPosterior_BL_integral test htest
  have hmap : (∫ z, test z ∂affineActualZeroFibreGaussianLaw) =
      ∫ t, test (affineSheetHorizontalParam t) ∂gaussianReal 0 1 := by
    unfold affineActualZeroFibreGaussianLaw
    exact integral_map
      affineSheetHorizontalParam_isometry.continuous.measurable.aemeasurable
      htest.2.continuous.measurable.aestronglyMeasurable
  rw [hmap]
  exact hlimit

end
end VPSP.N3AffineActualPosteriorPhysicalLaw20260926

#print axioms VPSP.N3AffineActualPosteriorPhysicalLaw20260926.tendsto_affineActualNormalPosteriorFactor_tail_toReal_zero
#print axioms VPSP.N3AffineActualPosteriorPhysicalLaw20260926.affineActualPosterior_boundedLipschitzConverges_zeroFibreGaussian
