import Research.NoiseSelectedRectification.N3PeriodicOriginalSelectedOffTubeTaggedBridge20260927
import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionAmbientLaw
import Research.NoiseSelectedRectification.N1AffineNormalizeMeasureProbabilityMiddleware20260924

/-! The tagged image is normalized only after transporting its branchwise
mass back to the original physical pair space. -/

namespace VPSP.N3PeriodicTaggedPhysicalPosteriorLaw20260927

open Set Filter Topology MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P2NSRSPeriodicGenericPosteriorBridge
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P1PeriodicMixedCodimensionFullRescaledLaw
open VPSP.P1PeriodicMixedCodimensionRescaledSheet
open VPSP.P1PeriodicMixedCodimensionAmbientLaw
open VPSP.N2PeriodicSelectedPhysicalTailNSRSTransport20260927
open VPSP.N2PeriodicTaggedJointSelectedImageAssembly20260927
open VPSP.N2PeriodicExplicitIsolatedOriginalAllocationCOVBridge20260927
open VPSP.N2PeriodicFullCanonicalOwnerIncidenceSplit20260927
open VPSP.N2PeriodicExplicitFullEvidenceSecondOrder20260927
open VPSP.N3PeriodicOriginalSelectedOffTubeTaggedBridge20260927
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924
open VPSP.N1AffineNormalizeMeasureProbabilityMiddleware20260924
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.N3PeriodicTaggedJointSelectedImage20260927
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.N1PeriodicExplicitNonlinearSheetCOV20260927
open VPSP.N1PeriodicExplicitNonlinearSheetInverseDensity20260927
open VPSP.N2PeriodicExplicitIsolatedCOV20260927
open VPSP.N2PeriodicExplicitIsolatedInverseDensity20260927

noncomputable section

def taggedPhysicalRegion
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) : Set (ℝ × ℝ) :=
  selectedSheetPhysicalUnion hnonescape hne ∪
    originalSelectedIsolatedPairSet hnonescape hne

theorem measurableSet_taggedPhysicalRegion
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    MeasurableSet (taggedPhysicalRegion hnonescape hne) :=
  (selectedSheetPhysicalUnion_measurable hnonescape hne).union
    (originalSelectedIsolatedPairSet_measurable hnonescape hne)

/-- The coordinate image, with its two separate inverse branches, pulls
back exactly to integration on the represented physical region for every
real observable. This is the observable-level tagged-image COV bridge. -/
theorem taggedImage_weightedNumerator_eq_physical
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (epsilon : ℝ) (test : ℝ × ℝ → ℝ)
    (hInt : Integrable (fun p => test p * periodicPosteriorDensity epsilon p) volume) :
    (∫ w in selectedSheetImage hnonescape hne,
      test (nonlinearSheetInverse w) *
        nonlinearSheetCoordinatePosteriorDensity epsilon w) +
    (∫ w in selectedIsolatedImage hnonescape hne,
      test (isolatedCOVInverse w) *
        isolatedCOVCoordinatePosteriorDensity epsilon w) =
      ∫ p in taggedPhysicalRegion hnonescape hne,
        test p * periodicPosteriorDensity epsilon p ∂volume := by
  have hs : (∫ w in selectedSheetImage hnonescape hne,
      test (nonlinearSheetInverse w) *
        nonlinearSheetCoordinatePosteriorDensity epsilon w) =
      ∫ p in selectedSheetPhysicalUnion hnonescape hne,
        test p * periodicPosteriorDensity epsilon p ∂volume := by
    let C := selectedSheetOpenUnion hnonescape hne
    have hC : MeasurableSet C := selectedSheetOpenUnion_measurable hnonescape hne
    have hsub : C ⊆ nonlinearSheetSource :=
      selectedSheetOpenUnion_subset_source hnonescape hne
    have hcov := nonlinearSheetChart_integralOn_image_eq_explicit C hC hsub
      (fun w => test (nonlinearSheetInverse w) *
        nonlinearSheetCoordinatePosteriorDensity epsilon w)
    change (∫ w in selectedSheetImage hnonescape hne,
        test (nonlinearSheetInverse w) *
          nonlinearSheetCoordinatePosteriorDensity epsilon w) = _
      at hcov
    rw [hcov]
    have hfun : (∫ p in C,
        (1 - 2 * p.2) *
          (test (nonlinearSheetInverse (nonlinearSheetChart p)) *
            nonlinearSheetCoordinatePosteriorDensity epsilon
              (nonlinearSheetChart p))) =
      ∫ p in C, test p * periodicPosteriorDensity epsilon p := by
      apply setIntegral_congr_fun hC
      intro p hp
      dsimp only
      rw [nonlinearSheetInverse_rightInverse_on_source (hsub hp)]
      rw [← nonlinearSheetCoordinatePosterior_pullback epsilon (hsub hp)]
      ring
    rw [hfun]
    exact setIntegral_congr_set
      (selectedSheetOpenUnion_ae_eq_physicalUnion hnonescape hne)
  have hi : (∫ w in selectedIsolatedImage hnonescape hne,
      test (isolatedCOVInverse w) *
        isolatedCOVCoordinatePosteriorDensity epsilon w) =
      ∫ p in originalSelectedIsolatedPairSet hnonescape hne,
        test p * periodicPosteriorDensity epsilon p ∂volume := by
    let C := originalSelectedIsolatedPairSet hnonescape hne
    have hC : MeasurableSet C := originalSelectedIsolatedPairSet_measurable hnonescape hne
    have hsub : C ⊆ isolatedCOVSource :=
      originalSelectedIsolatedPairSet_subset_explicit_source hnonescape hne
    have hcov := isolatedCOV_integralOn_image_eq_explicit C hC hsub
      (fun w => test (isolatedCOVInverse w) *
        isolatedCOVCoordinatePosteriorDensity epsilon w)
    change (∫ w in selectedIsolatedImage hnonescape hne,
        test (isolatedCOVInverse w) *
          isolatedCOVCoordinatePosteriorDensity epsilon w) = _ at hcov
    rw [hcov]
    apply setIntegral_congr_fun hC
    intro p hp
    dsimp only
    rw [isolatedCOVInverse_rightInverse_on_source (hsub hp)]
    rw [← isolatedCOVCoordinatePosterior_pullback epsilon (hsub hp)]
    ring
  rw [hs, hi]
  change (∫ p in selectedSheetPhysicalUnion hnonescape hne,
      test p * periodicPosteriorDensity epsilon p ∂volume) +
    (∫ p in originalSelectedIsolatedPairSet hnonescape hne,
      test p * periodicPosteriorDensity epsilon p ∂volume) =
    ∫ p in taggedPhysicalRegion hnonescape hne,
      test p * periodicPosteriorDensity epsilon p ∂volume
  exact (setIntegral_union
    (selectedSheet_isolated_physical_disjoint hnonescape hne)
    (originalSelectedIsolatedPairSet_measurable hnonescape hne)
    hInt.integrableOn hInt.integrableOn).symm

/-- This is a measure on the physical pair space, obtained by conditioning
the actual full physical posterior on the region represented by the tagged
chart image. It is not a measure on the tagged coordinate sum. -/
def taggedPhysicalPosteriorMeasure
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (epsilon : ℝ) :
    Measure (ℝ × ℝ) :=
  affineNormalizeMeasure
    ((periodicPosteriorMeasure epsilon).restrict
      (taggedPhysicalRegion hnonescape hne))

theorem periodicPosteriorMeasure_toReal_apply_eq_setIntegral
    (epsilon : ℝ) (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    (periodicPosteriorMeasure epsilon S).toReal =
      ∫ p in S, periodicPosteriorWeight epsilon p ∂volume := by
  unfold periodicPosteriorMeasure
  rw [MeasureTheory.withDensity_apply _ hS,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (integrable_periodicPosteriorWeight epsilon).integrableOn
      (Filter.Eventually.of_forall fun _ => periodicPosteriorWeight_nonneg epsilon _)]
  exact ENNReal.toReal_ofReal (integral_nonneg fun _ =>
    periodicPosteriorWeight_nonneg epsilon _)

theorem taggedPhysicalRegion_fullPosteriorMass_eq_taggedEvidenceRatio
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (epsilon : ℝ) :
    (periodicPosteriorMeasure epsilon
      (taggedPhysicalRegion hnonescape hne)).toReal =
      VPSP.N3PeriodicTaggedJointSelectedImage20260927.taggedJointImageEvidence
        hnonescape hne epsilon / explicitFullGaussianEvidence epsilon := by
  let U := taggedPhysicalRegion hnonescape hne
  have hmass := periodicPosteriorMeasure_toReal_apply_eq_setIntegral
    epsilon U (measurableSet_taggedPhysicalRegion hnonescape hne)
  have hphys := taggedJointImageMass_eq_originalPhysicalUnion
    hnonescape hne epsilon
  have htag := taggedJointImageEvidence_eq_normalizer_mul_taggedJointImageMass
    hnonescape hne epsilon
  have hE : 0 < periodicEvidence epsilon := periodicEvidence_pos epsilon
  have hc : 0 < standardGaussianNormalizingConstant 2 :=
    standardGaussianNormalizingConstant_pos 2
  rw [hmass]
  have hraw : (∫ p in U, periodicPosteriorWeight epsilon p ∂volume) =
      taggedJointImageMass hnonescape hne epsilon /
        periodicEvidence epsilon := by
    unfold periodicPosteriorWeight
    rw [integral_div]
    exact congrArg (fun t : ℝ => t / periodicEvidence epsilon) hphys.symm
  rw [hraw, htag]
  unfold explicitFullGaussianEvidence
  rw [periodicNSRS_standardGaussianEvidence_eq_normalizingConstant_mul_periodicEvidence]
  field_simp [ne_of_gt hc, ne_of_gt hE]

theorem tendsto_taggedPhysicalRegion_fullPosteriorMass_one
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Tendsto (fun epsilon : ℝ =>
      (periodicPosteriorMeasure epsilon
        (taggedPhysicalRegion hnonescape hne)).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  let L := standardGaussianNormalizingConstant 2 *
    ∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume
  have hL : L ≠ 0 := ne_of_gt (mul_pos
    (standardGaussianNormalizingConstant_pos 2)
    periodicSheetRescaledLimitDensity_integral_pos)
  have htag := tendsto_taggedJointImageEvidence_div_epsilon_fullCoefficient
    hnonescape hne
  have hfull : Tendsto (fun epsilon : ℝ =>
      explicitFullGaussianEvidence epsilon / epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    convert periodic_full_gaussianPrior_evidence_div_epsilon_tendsto using 1
    ext epsilon
    unfold explicitFullGaussianEvidence
    rw [residualGaussianLikelihood_eq_energyGapLikelihood]
    ring
  have hquot := htag.div hfull hL
  have heq : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (periodicPosteriorMeasure epsilon
        (taggedPhysicalRegion hnonescape hne)).toReal =
        (VPSP.N3PeriodicTaggedJointSelectedImage20260927.taggedJointImageEvidence
          hnonescape hne epsilon / epsilon) /
          (explicitFullGaussianEvidence epsilon / epsilon) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    rw [taggedPhysicalRegion_fullPosteriorMass_eq_taggedEvidenceRatio]
    exact (div_div_div_cancel_right₀ (ne_of_gt hepsilon) _ _).symm
  have htarget : Tendsto (fun epsilon : ℝ =>
      (periodicPosteriorMeasure epsilon
        (taggedPhysicalRegion hnonescape hne)).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 (L / L)) := by
    apply hquot.congr'
    filter_upwards [heq] with epsilon hε
    exact hε.symm
  simpa only [div_self hL] using htarget

private theorem integral_affineNormalize_restrict_eq_div
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (U : Set X) (f : X → ℝ) :
    (∫ x, f x ∂affineNormalizeMeasure (μ.restrict U)) =
      (∫ x in U, f x ∂μ) / (μ U).toReal := by
  unfold affineNormalizeMeasure
  rw [integral_smul_measure]
  simp only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    ENNReal.toReal_inv, smul_eq_mul, div_eq_mul_inv]
  ring

/-- Conditioning a probability measure on a measurable region changes every
unit-bounded test by at most twice the omitted mass. This is the physical-space
total-variation comparison used below. -/
theorem dist_integral_normalized_restrict_le_two_complement
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (U : Set X) (hU : MeasurableSet U)
    (f : X → ℝ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hfm : AEStronglyMeasurable f μ) (hpos : 0 < (μ U).toReal) :
    dist (∫ x, f x ∂μ)
      (∫ x, f x ∂affineNormalizeMeasure (μ.restrict U)) ≤
        2 * (μ Uᶜ).toReal := by
  let a := ∫ x in U, f x ∂μ
  let b := ∫ x in Uᶜ, f x ∂μ
  let u := (μ U).toReal
  let r := (μ Uᶜ).toReal
  have hfi : Integrable f μ :=
    Integrable.of_bound hfm 1 (Filter.Eventually.of_forall hf)
  have hsplit := (integral_add_compl hU hfi).symm
  change (∫ x, f x ∂μ) = a + b at hsplit
  have hprob : u + r = 1 := by
    have hconst := (integral_add_compl hU (integrable_const (1 : ℝ) (μ := μ))).symm
    rw [integral_const, setIntegral_const, setIntegral_const] at hconst
    simpa only [smul_eq_mul, mul_one, measureReal_def,
      measure_univ, ENNReal.toReal_one] using hconst.symm
  have ha : |a| ≤ u := by
    have h := norm_setIntegral_le_of_norm_le_const
      (μ := μ) (s := U) (f := f) (C := 1) (measure_lt_top _ _)
      (fun x _ => hf x)
    simpa only [Real.norm_eq_abs, one_mul, Measure.real_def] using h
  have hb : |b| ≤ r := by
    have h := norm_setIntegral_le_of_norm_le_const
      (μ := μ) (s := Uᶜ) (f := f) (C := 1) (measure_lt_top _ _)
      (fun x _ => hf x)
    simpa only [Real.norm_eq_abs, one_mul, Measure.real_def] using h
  rw [integral_affineNormalize_restrict_eq_div]
  rw [hsplit, Real.dist_eq]
  have hr : 0 ≤ r := ENNReal.toReal_nonneg
  have hrat : |a / u| ≤ 1 := by
    rw [abs_div, abs_of_pos hpos]
    exact (div_le_iff₀ hpos).2 (by simpa using ha)
  have hid : a + b - a / u = b - (a / u) * r := by
    have hu : u ≠ 0 := ne_of_gt hpos
    have hmul := congrArg (fun x : ℝ => a * x) hprob
    calc
      a + b - a / u = ((a + b) * u - a) / u := by
        field_simp [hu]
      _ = (b * u - a * r) / u := by
        congr 1
        nlinarith [hmul]
      _ = b - (a / u) * r := by
        field_simp [hu]
  rw [hid]
  calc
    |b - (a / u) * r| ≤ |b| + |(a / u) * r| := by
      simpa using (abs_sub_le b 0 ((a / u) * r))
    _ ≤ r + r := by
      rw [abs_mul, abs_of_nonneg hr]
      simpa only [one_mul] using
        (add_le_add hb (mul_le_mul_of_nonneg_right hrat hr))
    _ = 2 * r := by ring

theorem tendsto_taggedPhysicalRegion_fullPosteriorComplementMass_zero
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Tendsto (fun epsilon : ℝ =>
      (periodicPosteriorMeasure epsilon
        (taggedPhysicalRegion hnonescape hne)ᶜ).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hmass := tendsto_taggedPhysicalRegion_fullPosteriorMass_one hnonescape hne
  have hlim := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ))
    (𝓝[>] (0 : ℝ)) (𝓝 1)).sub hmass
  have heq : ∀ epsilon : ℝ,
      (periodicPosteriorMeasure epsilon
        (taggedPhysicalRegion hnonescape hne)ᶜ).toReal =
      1 - (periodicPosteriorMeasure epsilon
        (taggedPhysicalRegion hnonescape hne)).toReal := by
    intro epsilon
    letI : IsProbabilityMeasure (periodicPosteriorMeasure epsilon) :=
      periodicPosteriorMeasure_isProbability epsilon
    have hconst := (integral_add_compl
      (measurableSet_taggedPhysicalRegion hnonescape hne)
      (integrable_const (1 : ℝ) (μ := periodicPosteriorMeasure epsilon))).symm
    rw [integral_const, setIntegral_const, setIntegral_const] at hconst
    have hsum :
        (periodicPosteriorMeasure epsilon
          (taggedPhysicalRegion hnonescape hne)).toReal +
        (periodicPosteriorMeasure epsilon
          (taggedPhysicalRegion hnonescape hne)ᶜ).toReal = 1 := by
      simpa only [smul_eq_mul, mul_one, measureReal_def,
        measure_univ, ENNReal.toReal_one] using hconst.symm
    linarith
  have htarget : Tendsto (fun epsilon : ℝ =>
      (periodicPosteriorMeasure epsilon
        (taggedPhysicalRegion hnonescape hne)ᶜ).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 : ℝ) - 1)) := by
    apply hlim.congr'
    filter_upwards with epsilon
    exact (heq epsilon).symm
  simpa only [sub_self] using htarget

theorem eventually_taggedPhysicalPosterior_isProbability
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      IsProbabilityMeasure
        (taggedPhysicalPosteriorMeasure hnonescape hne epsilon) := by
  have hpos := (tendsto_taggedPhysicalRegion_fullPosteriorMass_one
    hnonescape hne).eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hpos] with epsilon hepsilon
  letI : IsProbabilityMeasure (periodicPosteriorMeasure epsilon) :=
    periodicPosteriorMeasure_isProbability epsilon
  unfold taggedPhysicalPosteriorMeasure
  apply affineNormalizeMeasure_isProbability
  · simpa only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] using
      (ENNReal.toReal_pos_iff.mp hepsilon).1
  · exact measure_ne_top _ _

/-- Uniform total-variation-style bound for the actual physical tagged law:
the omitted probability is measured in the same physical posterior space. -/
theorem taggedPhysicalPosterior_uniformBL_error_le_two_omittedMass
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ}
    (hpos : 0 < (periodicPosteriorMeasure epsilon
      (taggedPhysicalRegion hnonescape hne)).toReal)
    (test : ℝ × ℝ → ℝ) (htest : IsUnitBoundedLipschitz test) :
    dist (∫ p, test p ∂periodicPosteriorMeasure epsilon)
      (∫ p, test p ∂taggedPhysicalPosteriorMeasure hnonescape hne epsilon) ≤
      2 * (periodicPosteriorMeasure epsilon
        (taggedPhysicalRegion hnonescape hne)ᶜ).toReal := by
  letI : IsProbabilityMeasure (periodicPosteriorMeasure epsilon) :=
    periodicPosteriorMeasure_isProbability epsilon
  exact dist_integral_normalized_restrict_le_two_complement
    (periodicPosteriorMeasure epsilon)
    (taggedPhysicalRegion hnonescape hne)
    (measurableSet_taggedPhysicalRegion hnonescape hne) test htest.1
    htest.measurable.aestronglyMeasurable hpos

/-- The normalized tagged physical law and the actual full posterior have
the same bounded-Lipschitz limit in physical pair coordinates. -/
theorem taggedPhysicalPosterior_boundedLipschitzConverges_ambientLimit
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    BoundedLipschitzConverges
      (taggedPhysicalPosteriorMeasure hnonescape hne)
      periodicAmbientLimitMeasure := by
  intro test htest
  have hfull := periodicPosteriorMeasure_boundedLipschitzConverges_periodicAmbientLimit
    test htest
  have hmass := tendsto_taggedPhysicalRegion_fullPosteriorMass_one hnonescape hne
  have hpos := hmass.eventually
    (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hupper : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      dist (∫ p, test p ∂periodicPosteriorMeasure epsilon)
        (∫ p, test p ∂taggedPhysicalPosteriorMeasure hnonescape hne epsilon) ≤
        2 * (periodicPosteriorMeasure epsilon
          (taggedPhysicalRegion hnonescape hne)ᶜ).toReal := by
    filter_upwards [hpos] with epsilon hε
    exact taggedPhysicalPosterior_uniformBL_error_le_two_omittedMass
      hnonescape hne hε test htest
  have hdist : Tendsto (fun epsilon : ℝ =>
      dist (∫ p, test p ∂periodicPosteriorMeasure epsilon)
        (∫ p, test p ∂taggedPhysicalPosteriorMeasure hnonescape hne epsilon))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg)
      hupper
    simpa using
      ((tendsto_taggedPhysicalRegion_fullPosteriorComplementMass_zero
        hnonescape hne).const_mul 2)
  exact hfull.congr_dist hdist

private theorem periodicPosteriorMeasure_boundedContinuous_tendsto_ambientLimit
    (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (M : ℝ) (hbound : ∀ p, ‖test p‖ ≤ M) :
    Tendsto (fun epsilon : ℝ =>
      ∫ p, test p ∂periodicPosteriorMeasure epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p, test p ∂periodicAmbientLimitMeasure)) := by
  have hweight := periodicPosteriorWeight_ambient_test_tendsto_periodicAmbientLimitMeasure
    test hcontinuous M hbound
  apply hweight.congr'
  filter_upwards with epsilon
  unfold periodicPosteriorMeasure
  have hdensity_meas : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (periodicPosteriorWeight epsilon p)) :=
    (ENNReal.continuous_ofReal.comp
      (continuous_periodicPosteriorWeight epsilon)).measurable
  have hdensity_finite : ∀ᵐ p : ℝ × ℝ ∂volume,
      ENNReal.ofReal (periodicPosteriorWeight epsilon p) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hdensity_meas hdensity_finite]
  have htoReal : ∀ p : ℝ × ℝ,
      (ENNReal.ofReal (periodicPosteriorWeight epsilon p)).toReal =
        periodicPosteriorWeight epsilon p := fun p =>
    ENNReal.toReal_ofReal (periodicPosteriorWeight_nonneg epsilon p)
  simp_rw [htoReal, smul_eq_mul]
  apply integral_congr_ae
  filter_upwards with p
  ring

theorem taggedPhysicalPosterior_boundedContinuous_tendsto_ambientLimit
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (C : ℝ) (hbound : ∀ p, ‖test p‖ ≤ C) :
    Tendsto (fun epsilon : ℝ =>
      ∫ p, test p ∂taggedPhysicalPosteriorMeasure hnonescape hne epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p, test p ∂periodicAmbientLimitMeasure)) := by
  let M := max C 0 + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hg : ∀ p, ‖test p / M‖ ≤ 1 := by
    intro p
    rw [norm_div, Real.norm_eq_abs M, abs_of_pos hM]
    apply (div_le_iff₀ hM).2
    have hC : C ≤ M := by dsimp [M]; linarith [le_max_left C 0]
    simpa only [one_mul] using (hbound p).trans hC
  have hfull := periodicPosteriorMeasure_boundedContinuous_tendsto_ambientLimit
    test hcontinuous C hbound
  have hmass := tendsto_taggedPhysicalRegion_fullPosteriorMass_one hnonescape hne
  have hpos := hmass.eventually
    (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hupper : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      dist (∫ p, test p ∂periodicPosteriorMeasure epsilon)
        (∫ p, test p ∂taggedPhysicalPosteriorMeasure hnonescape hne epsilon) ≤
      2 * M * (periodicPosteriorMeasure epsilon
        (taggedPhysicalRegion hnonescape hne)ᶜ).toReal := by
    filter_upwards [hpos] with epsilon hε
    letI : IsProbabilityMeasure (periodicPosteriorMeasure epsilon) :=
      periodicPosteriorMeasure_isProbability epsilon
    have hunit := dist_integral_normalized_restrict_le_two_complement
      (periodicPosteriorMeasure epsilon)
      (taggedPhysicalRegion hnonescape hne)
      (measurableSet_taggedPhysicalRegion hnonescape hne)
      (fun p => test p / M) hg
      (hcontinuous.div_const M).measurable.aestronglyMeasurable hε
    have hdist : dist
        (∫ p, test p / M ∂periodicPosteriorMeasure epsilon)
        (∫ p, test p / M ∂taggedPhysicalPosteriorMeasure hnonescape hne epsilon) =
      dist (∫ p, test p ∂periodicPosteriorMeasure epsilon)
        (∫ p, test p ∂taggedPhysicalPosteriorMeasure hnonescape hne epsilon) / M := by
      simp only [integral_div, Real.dist_eq, ← sub_div, abs_div,
        abs_of_pos hM]
    change dist
      (∫ p, test p / M ∂periodicPosteriorMeasure epsilon)
      (∫ p, test p / M ∂taggedPhysicalPosteriorMeasure hnonescape hne epsilon) ≤
      2 * (periodicPosteriorMeasure epsilon
        (taggedPhysicalRegion hnonescape hne)ᶜ).toReal at hunit
    rw [hdist] at hunit
    have hscaled := mul_le_mul_of_nonneg_right hunit hM.le
    have hright : (2 *
      (periodicPosteriorMeasure epsilon
        (taggedPhysicalRegion hnonescape hne)ᶜ).toReal) * M =
      2 * M *
        (periodicPosteriorMeasure epsilon
          (taggedPhysicalRegion hnonescape hne)ᶜ).toReal := by ring
    rw [div_mul_cancel₀ _ hM.ne', hright] at hscaled
    exact hscaled
  have hdist : Tendsto (fun epsilon : ℝ =>
      dist (∫ p, test p ∂periodicPosteriorMeasure epsilon)
        (∫ p, test p ∂taggedPhysicalPosteriorMeasure hnonescape hne epsilon))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg)
      hupper
    simpa using
      ((tendsto_taggedPhysicalRegion_fullPosteriorComplementMass_zero
        hnonescape hne).const_mul (2 * M))
  exact hfull.congr_dist hdist

end
end VPSP.N3PeriodicTaggedPhysicalPosteriorLaw20260927

#print axioms VPSP.N3PeriodicTaggedPhysicalPosteriorLaw20260927.dist_integral_normalized_restrict_le_two_complement
#print axioms VPSP.N3PeriodicTaggedPhysicalPosteriorLaw20260927.taggedImage_weightedNumerator_eq_physical
#print axioms VPSP.N3PeriodicTaggedPhysicalPosteriorLaw20260927.taggedPhysicalPosterior_uniformBL_error_le_two_omittedMass
#print axioms VPSP.N3PeriodicTaggedPhysicalPosteriorLaw20260927.taggedPhysicalPosterior_boundedLipschitzConverges_ambientLimit
#print axioms VPSP.N3PeriodicTaggedPhysicalPosteriorLaw20260927.taggedPhysicalPosterior_boundedContinuous_tendsto_ambientLimit
