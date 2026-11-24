import Research.NoiseSelectedRectification.N2PeriodicOriginalIsolatedSourceCharge20260927

/-! Genuine residual-Gaussian likelihood on the literal original least-grid
isolated-root sources, with no replacement by explicit physical boxes. -/

namespace VPSP.N2PeriodicOriginalIsolatedSourceLikelihood20260927

open Set MeasureTheory ProbabilityTheory
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.N2PeriodicIsolatedOriginalSourceUniformity20260927
open VPSP.N2PeriodicOriginalIsolatedSourceCharge20260927
open VPSP.N2PeriodicSheetCanonicalIncidenceCharge20260927

noncomputable section

/-- Each source is a literal original reciprocal-grid metric ball, so the
countable truncated union is measurable for every physical radius. -/
theorem measurableSet_originalIsolatedGridTruncatedTube (r : ℝ) :
    MeasurableSet (originalIsolatedGridTruncatedTube r) := by
  apply IsOpen.measurableSet
  unfold originalIsolatedGridTruncatedTube
  apply isOpen_iUnion
  intro n
  exact (reciprocalGridCanonicalOwnedCOVCellSource_isOpen
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inr n)
    (isolatedRootStratumPoint n)).inter Metric.isOpen_ball

/-- The *actual* residual-Gaussian likelihood integral over all original
isolated-root least-grid sources truncated at radius `r` has an `O(r²)`
physical bound. No selected-cell or explicit-box identification is used. -/
theorem originalIsolatedGridTruncatedTube_likelihood_rankTwo
    {epsilon r : ℝ} (hepsilon : 0 < epsilon)
    (hr : 0 < r) (hrsmall : r ≤ 1 / 4) :
    (∫ z in originalIsolatedGridTruncatedTube r,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
        periodicStandardGaussianPrior) ≤
      ((2 * gaussianPDFReal 0 1 0) *
        (2 * gaussianPDFReal 0 1 0 * Real.exp (1 / 32) *
          ∑' i : ℕ, periodicIsolatedGaussianBudget i)) * r ^ 2 := by
  letI : IsProbabilityMeasure periodicStandardGaussianPrior :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  have hf : Integrable (residualGaussianLikelihood periodicNSRSSkeleton epsilon)
      periodicStandardGaussianPrior := by
    have hmeas : AEStronglyMeasurable
        (residualGaussianLikelihood periodicNSRSSkeleton epsilon)
        periodicStandardGaussianPrior :=
      (continuous_residualGaussianLikelihood periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility epsilon).aestronglyMeasurable
    refine (integrable_const (1 : ℝ)).mono' hmeas ?_
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (residualGaussianLikelihood_nonneg_le_one
          periodicNSRSSkeleton hepsilon z).1]
      exact (residualGaussianLikelihood_nonneg_le_one
        periodicNSRSSkeleton hepsilon z).2
  have hle : (∫ z in originalIsolatedGridTruncatedTube r,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
        periodicStandardGaussianPrior) ≤
      periodicStandardGaussianPrior.real (originalIsolatedGridTruncatedTube r) := by
    have hone : (∫ z in originalIsolatedGridTruncatedTube r,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          periodicStandardGaussianPrior) ≤
        ∫ z in originalIsolatedGridTruncatedTube r,
          (1 : ℝ) ∂periodicStandardGaussianPrior := by
      apply setIntegral_mono_on hf.integrableOn
        (integrable_const _).integrableOn
        (measurableSet_originalIsolatedGridTruncatedTube r)
      intro z _
      exact (residualGaussianLikelihood_nonneg_le_one
        periodicNSRSSkeleton hepsilon z).2
    simpa only [integral_const, Measure.restrict_apply_univ, Measure.real,
      smul_eq_mul, mul_one] using hone
  exact hle.trans (originalIsolatedGridTruncatedTube_gaussian_rankTwo hr hrsmall)

/-- At matching physical and noise scales, the genuine likelihood from the
original isolated-root sources is second order in noise. -/
theorem originalIsolatedGridTruncatedTube_likelihood_matchingScale
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hsmall : epsilon ≤ 1 / 4) :
    (∫ z in originalIsolatedGridTruncatedTube epsilon,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
        periodicStandardGaussianPrior) ≤
      ((2 * gaussianPDFReal 0 1 0) *
        (2 * gaussianPDFReal 0 1 0 * Real.exp (1 / 32) *
          ∑' i : ℕ, periodicIsolatedGaussianBudget i)) * epsilon ^ 2 :=
  originalIsolatedGridTruncatedTube_likelihood_rankTwo hepsilon hepsilon hsmall

#print axioms originalIsolatedGridTruncatedTube_likelihood_rankTwo
#print axioms originalIsolatedGridTruncatedTube_likelihood_matchingScale

end
end VPSP.N2PeriodicOriginalIsolatedSourceLikelihood20260927
