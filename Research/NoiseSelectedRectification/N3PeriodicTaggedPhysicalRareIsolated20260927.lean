import Research.NoiseSelectedRectification.N3PeriodicTaggedPhysicalPosteriorLaw20260927
import Research.NoiseSelectedRectification.N2PeriodicCanonicalTailTransportOwnerChargeBridge20260927
import Research.NoiseSelectedRectification.N2PeriodicOriginalSelectedIsolatedPosteriorRate20260927

/-! Rare isolated events for the normalized tagged physical law on the
literal original canonical selected allocation. -/

namespace VPSP.N3PeriodicTaggedPhysicalRareIsolated20260927

open Set Filter Topology MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.P2NSRSPeriodicGenericPosteriorBridge
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P1PeriodicMixedCodimensionFullRescaledLaw
open VPSP.N2PeriodicExplicitIsolatedOriginalAllocationCOVBridge20260927
open VPSP.N2PeriodicExplicitFullEvidenceSecondOrder20260927
open VPSP.N2PeriodicExplicitRarePosteriorRate20260927
open VPSP.N2PeriodicOriginalSelectedIsolatedPosteriorRate20260927
open VPSP.N2PeriodicOriginalSelectedIsolatedLabelCharge20260927
open VPSP.N2PeriodicFullCanonicalOwnerIncidenceSplit20260927
open VPSP.N3PeriodicTaggedPhysicalPosteriorLaw20260927
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924
open VPSP.P1StratifiedTaggedPosteriorLaw

noncomputable section

def taggedPhysicalIsolatedPosteriorMass
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (epsilon : ℝ) : ℝ :=
  (taggedPhysicalPosteriorMeasure hnonescape hne epsilon
    (originalSelectedIsolatedPairSet hnonescape hne)).toReal

theorem fullPhysicalIsolatedMass_eq_originalSelectedIsolatedPosteriorMass
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (periodicPosteriorMeasure epsilon
      (originalSelectedIsolatedPairSet hnonescape hne)).toReal =
      originalSelectedIsolatedPosteriorMass hnonescape hne epsilon := by
  let I := originalSelectedIsolatedPairSet hnonescape hne
  have hmass := periodicPosteriorMeasure_toReal_apply_eq_setIntegral epsilon I
    (originalSelectedIsolatedPairSet_measurable hnonescape hne)
  have hraw := periodic_gaussianPrior_setIntegral_eq_pairDensity
    (originalSelectedIsolatedLabelUnion hnonescape hne)
    (measurableSet_originalSelectedIsolatedLabelUnion hnonescape hne) epsilon
  have hratio := originalSelectedIsolatedPosteriorMass_eq_fullEvidenceRatio
    hnonescape hne hepsilon
  have hE : 0 < periodicEvidence epsilon := periodicEvidence_pos epsilon
  have hc : 0 < standardGaussianNormalizingConstant 2 :=
    standardGaussianNormalizingConstant_pos 2
  rw [hmass]
  have hweight : (∫ p in I, periodicPosteriorWeight epsilon p ∂volume) =
      (∫ p in I, periodicPosteriorDensity epsilon p ∂volume) /
        periodicEvidence epsilon := by
    unfold periodicPosteriorWeight
    rw [integral_div]
  rw [hweight, hratio]
  change (∫ p in I, periodicPosteriorDensity epsilon p ∂volume) /
      periodicEvidence epsilon =
    (∫ z in originalSelectedIsolatedLabelUnion hnonescape hne,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
        periodicStandardGaussianPrior) / explicitFullGaussianEvidence epsilon
  rw [hraw]
  unfold explicitFullGaussianEvidence
  rw [periodicNSRS_standardGaussianEvidence_eq_normalizingConstant_mul_periodicEvidence]
  field_simp [ne_of_gt hc, ne_of_gt hE]
  rfl

/-- The rare event in the normalized tagged physical law is exactly the
same literal original isolated-label event under the full posterior, divided
by the full posterior mass of the represented physical region. -/
theorem taggedPhysicalIsolatedPosteriorMass_eq_fullRatio
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    taggedPhysicalIsolatedPosteriorMass hnonescape hne epsilon =
      originalSelectedIsolatedPosteriorMass hnonescape hne epsilon /
        (periodicPosteriorMeasure epsilon
          (taggedPhysicalRegion hnonescape hne)).toReal := by
  let μ := periodicPosteriorMeasure epsilon
  let I := originalSelectedIsolatedPairSet hnonescape hne
  let U := taggedPhysicalRegion hnonescape hne
  have hsub : I ⊆ U := by
    intro p hp
    exact Or.inr hp
  have hI : MeasurableSet I :=
    originalSelectedIsolatedPairSet_measurable hnonescape hne
  have hfull := fullPhysicalIsolatedMass_eq_originalSelectedIsolatedPosteriorMass
    hnonescape hne hepsilon
  unfold taggedPhysicalIsolatedPosteriorMass taggedPhysicalPosteriorMeasure
    affineNormalizeMeasure
  rw [Measure.smul_apply, Measure.restrict_apply hI,
    Set.inter_eq_left.mpr hsub, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv]
  change (μ.restrict U Set.univ).toReal⁻¹ * (μ I).toReal = _
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  rw [hfull]
  ring

theorem eventually_taggedPhysicalIsolatedPosteriorMass_le_linear
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      taggedPhysicalIsolatedPosteriorMass hnonescape hne epsilon ≤
        2 * selectedIsolatedPosteriorRateConstant * epsilon := by
  have hmass := tendsto_taggedPhysicalRegion_fullPosteriorMass_one hnonescape hne
  have hfloor : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      1 / 2 < (periodicPosteriorMeasure epsilon
        (taggedPhysicalRegion hnonescape hne)).toReal :=
    hmass.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hsmall : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      epsilon ≤ 1 / 2 :=
    ((show ∀ᶠ epsilon : ℝ in 𝓝 (0 : ℝ), epsilon < 1 / 2 from
      Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono
      nhdsWithin_le_nhds).mono fun _ h => h.le
  filter_upwards [self_mem_nhdsWithin, hfloor, hsmall] with
    epsilon hε hU hεsmall
  let u := (periodicPosteriorMeasure epsilon
    (taggedPhysicalRegion hnonescape hne)).toReal
  let t := selectedIsolatedPosteriorRateConstant * epsilon
  have hu : 0 < u := by dsimp [u]; linarith
  have ht : 0 ≤ t := mul_nonneg selectedIsolatedPosteriorRateConstant_pos.le hε.le
  have hnum := originalSelectedIsolatedPosteriorMass_le_linear
    hnonescape hne hε hεsmall
  rw [taggedPhysicalIsolatedPosteriorMass_eq_fullRatio hnonescape hne hε]
  apply (div_le_iff₀ hu).2
  have hprod : t ≤ (2 * t) * u := by
    have h := mul_le_mul_of_nonneg_left (le_of_lt hU)
      (by positivity : 0 ≤ 2 * t)
    nlinarith
  nlinarith [hnum, hprod]

/-- If a genuine rare-event coefficient is later proved for the literal
original isolated labels, conditioning on the tagged physical region preserves
that coefficient. The premise deliberately concerns the original allocation,
not the separate explicit isolated atlas. -/
theorem taggedPhysicalIsolated_div_epsilon_tendsto_of_originalCoefficient
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (K : ℝ)
    (hcoefficient : Tendsto (fun epsilon : ℝ =>
      originalSelectedIsolatedPosteriorMass hnonescape hne epsilon / epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 K)) :
    Tendsto (fun epsilon : ℝ =>
      taggedPhysicalIsolatedPosteriorMass hnonescape hne epsilon / epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 K) := by
  have hmass := tendsto_taggedPhysicalRegion_fullPosteriorMass_one hnonescape hne
  have hquot := hcoefficient.div hmass (by norm_num : (1 : ℝ) ≠ 0)
  have heq : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      taggedPhysicalIsolatedPosteriorMass hnonescape hne epsilon / epsilon =
      (originalSelectedIsolatedPosteriorMass hnonescape hne epsilon / epsilon) /
        (periodicPosteriorMeasure epsilon
          (taggedPhysicalRegion hnonescape hne)).toReal := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hε
    rw [taggedPhysicalIsolatedPosteriorMass_eq_fullRatio hnonescape hne hε]
    ring
  have htarget : Tendsto (fun epsilon : ℝ =>
      taggedPhysicalIsolatedPosteriorMass hnonescape hne epsilon / epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 (K / 1)) := by
    apply hquot.congr'
    filter_upwards [heq] with epsilon hε
    exact hε.symm
  simpa only [div_one] using htarget

/-- Exact signed observable identity on the original isolated-label event.
The tagged physical law conditions the full physical posterior on its tagged
region, so all signed rare-event observables acquire one common denominator. -/
theorem taggedPhysical_isolatedTest_eq_fullTest_div_regionMass
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (epsilon : ℝ) (test : ℝ × ℝ → ℝ) :
    (∫ p in originalSelectedIsolatedPairSet hnonescape hne,
      test p ∂taggedPhysicalPosteriorMeasure hnonescape hne epsilon) =
      (∫ p in originalSelectedIsolatedPairSet hnonescape hne,
        test p ∂periodicPosteriorMeasure epsilon) /
      (periodicPosteriorMeasure epsilon
        (taggedPhysicalRegion hnonescape hne)).toReal := by
  let μ := periodicPosteriorMeasure epsilon
  let I := originalSelectedIsolatedPairSet hnonescape hne
  let U := taggedPhysicalRegion hnonescape hne
  have hsub : I ⊆ U := by
    intro p hp
    exact Or.inr hp
  unfold taggedPhysicalPosteriorMeasure affineNormalizeMeasure
  change (∫ p, test p ∂((μ.restrict U Set.univ)⁻¹ • μ.restrict U).restrict I) =
    (∫ p, test p ∂μ.restrict I) / (μ U).toReal
  rw [Measure.restrict_smul, Measure.restrict_restrict_of_subset hsub,
    integral_smul_measure, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, ENNReal.toReal_inv, smul_eq_mul,
    div_eq_mul_inv]
  ring

/-- Signed first-order rare-event coefficients, whenever supplied for the
literal original physical isolated labels, survive tagged conditioning with
the same coefficient. This is a test-function transfer theorem, not an
assertion of an unavailable original-label second-order coefficient. -/
theorem taggedPhysical_isolatedTest_div_epsilon_tendsto_of_originalCoefficient
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (test : ℝ × ℝ → ℝ) (K : ℝ)
    (hcoefficient : Tendsto (fun epsilon : ℝ =>
      (∫ p in originalSelectedIsolatedPairSet hnonescape hne,
        test p ∂periodicPosteriorMeasure epsilon) / epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 K)) :
    Tendsto (fun epsilon : ℝ =>
      (∫ p in originalSelectedIsolatedPairSet hnonescape hne,
        test p ∂taggedPhysicalPosteriorMeasure hnonescape hne epsilon) / epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 K) := by
  have hmass := tendsto_taggedPhysicalRegion_fullPosteriorMass_one hnonescape hne
  have hquot := hcoefficient.div hmass (by norm_num : (1 : ℝ) ≠ 0)
  have heq : ∀ epsilon : ℝ,
      (∫ p in originalSelectedIsolatedPairSet hnonescape hne,
        test p ∂taggedPhysicalPosteriorMeasure hnonescape hne epsilon) / epsilon =
      ((∫ p in originalSelectedIsolatedPairSet hnonescape hne,
        test p ∂periodicPosteriorMeasure epsilon) / epsilon) /
        (periodicPosteriorMeasure epsilon
          (taggedPhysicalRegion hnonescape hne)).toReal := by
    intro epsilon
    rw [taggedPhysical_isolatedTest_eq_fullTest_div_regionMass]
    ring
  have htarget : Tendsto (fun epsilon : ℝ =>
      (∫ p in originalSelectedIsolatedPairSet hnonescape hne,
        test p ∂taggedPhysicalPosteriorMeasure hnonescape hne epsilon) / epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 (K / 1)) := by
    apply hquot.congr'
    filter_upwards with epsilon
    exact (heq epsilon).symm
  simpa only [div_one] using htarget

/-- Every unit bounded-Lipschitz observable sees at most linear posterior
mass on the original isolated-labelled event under the normalized tagged
physical law. The test is evaluated in physical coordinates. -/
theorem eventually_taggedPhysical_isolatedTest_le_linear
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (test : ℝ × ℝ → ℝ) (htest : IsUnitBoundedLipschitz test) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ‖∫ p in originalSelectedIsolatedPairSet hnonescape hne,
        test p ∂taggedPhysicalPosteriorMeasure hnonescape hne epsilon‖ ≤
      2 * selectedIsolatedPosteriorRateConstant * epsilon := by
  have hrare := eventually_taggedPhysicalIsolatedPosteriorMass_le_linear
    hnonescape hne
  have hprob := eventually_taggedPhysicalPosterior_isProbability
    hnonescape hne
  filter_upwards [hrare, hprob] with epsilon hε hP
  let μ := taggedPhysicalPosteriorMeasure hnonescape hne epsilon
  letI : IsProbabilityMeasure μ := hP
  have hnorm := norm_setIntegral_le_of_norm_le_const
    (μ := μ) (s := originalSelectedIsolatedPairSet hnonescape hne)
    (f := test) (C := 1) (measure_lt_top _ _)
    (fun p _ => htest.1 p)
  change ‖∫ p in originalSelectedIsolatedPairSet hnonescape hne,
      test p ∂μ‖ ≤ _
  have hnorm' : ‖∫ p in originalSelectedIsolatedPairSet hnonescape hne,
      test p ∂μ‖ ≤ taggedPhysicalIsolatedPosteriorMass hnonescape hne epsilon := by
    simpa only [one_mul, Measure.real_def,
      taggedPhysicalIsolatedPosteriorMass] using hnorm
  exact hnorm'.trans hε

end
end VPSP.N3PeriodicTaggedPhysicalRareIsolated20260927

#print axioms VPSP.N3PeriodicTaggedPhysicalRareIsolated20260927.fullPhysicalIsolatedMass_eq_originalSelectedIsolatedPosteriorMass
#print axioms VPSP.N3PeriodicTaggedPhysicalRareIsolated20260927.taggedPhysicalIsolatedPosteriorMass_eq_fullRatio
#print axioms VPSP.N3PeriodicTaggedPhysicalRareIsolated20260927.eventually_taggedPhysicalIsolatedPosteriorMass_le_linear
#print axioms VPSP.N3PeriodicTaggedPhysicalRareIsolated20260927.taggedPhysicalIsolated_div_epsilon_tendsto_of_originalCoefficient
#print axioms VPSP.N3PeriodicTaggedPhysicalRareIsolated20260927.taggedPhysical_isolatedTest_eq_fullTest_div_regionMass
#print axioms VPSP.N3PeriodicTaggedPhysicalRareIsolated20260927.taggedPhysical_isolatedTest_div_epsilon_tendsto_of_originalCoefficient
#print axioms VPSP.N3PeriodicTaggedPhysicalRareIsolated20260927.eventually_taggedPhysical_isolatedTest_le_linear
