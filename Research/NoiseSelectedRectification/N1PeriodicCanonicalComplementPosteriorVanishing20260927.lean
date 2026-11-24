import Research.NoiseSelectedRectification.P2NSRSPeriodicGenericPosteriorBridge
import Research.NoiseSelectedRectification.P2BoundedLipschitzWeakTopology
import Research.NoiseSelectedRectification.P2NSRSCanonicalPhysicalRegion
import Research.NoiseSelectedRectification.P2NSRSDerivedPosteriorComplement

/-! Unconditional posterior concentration on the original periodic canonical
physical source union, using the genuine ambient weak law. -/

namespace VPSP.N1PeriodicCanonicalComplementPosteriorVanishing20260927

open Filter Topology MeasureTheory Set
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSPeriodicGenericPosteriorBridge
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.P1PeriodicMixedCodimensionAmbientLaw
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility
open VPSP.P2NSRSFiniteHeadPosteriorSuppression
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P1PeriodicMixedCodimensionRescaledSheet
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P2BoundedLipschitzWeakTopology
open VPSP.P1StratifiedTaggedPosteriorLaw

noncomputable section

def periodicOriginalCanonicalRegion : Set Plane :=
  canonicalPhysicalRegion periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership

theorem periodicOriginalCanonicalRegion_open :
    IsOpen periodicOriginalCanonicalRegion :=
  isOpen_canonicalPhysicalRegion periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership

/-- The actual selected ambient limit is supported by the sheet and hence
by the original canonical physical source union. -/
theorem periodic_ambient_limit_canonical_complement_null :
    periodicNSRSAmbientLimitMeasure periodicOriginalCanonicalRegionᶜ = 0 := by
  have hC : MeasurableSet periodicOriginalCanonicalRegionᶜ :=
    periodicOriginalCanonicalRegion_open.measurableSet.compl
  unfold periodicNSRSAmbientLimitMeasure periodicAmbientLimitMeasure
  rw [Measure.map_apply measurableEmbedding_pairToPlane.measurable hC]
  rw [Measure.map_apply measurable_periodicAmbientLimitMap
    (hC.preimage measurableEmbedding_pairToPlane.measurable)]
  have hpre : periodicAmbientLimitMap ⁻¹'
      (pairToPlane ⁻¹' periodicOriginalCanonicalRegionᶜ) = ∅ := by
    ext p
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
    intro hp
    apply hp
    apply zeroFibre_subset_canonicalPhysicalRegion periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership
    change periodicPlaneForward (pairToPlane (p.1, 0)) - periodicPlaneTarget = 0
    simp [periodicPlaneForward, periodicPlaneTarget,
      periodicMixedForward, planeToPair_pairToPlane]
  rw [hpre]
  simp

/-- Package the true finite-noise posterior on positive noise values. The
off-domain branch only makes a total function for the weak topology API. -/
def periodicFullPosteriorProbability (epsilon : ℝ) : ProbabilityMeasure Plane := by
  classical
  by_cases h : 0 < epsilon
  · exact ⟨residualPosteriorMeasure periodicNSRSSkeleton
      periodicStandardGaussianPrior epsilon,
      residualPosteriorMeasure_periodic_isProbability h⟩
  · exact ⟨periodicNSRSAmbientLimitMeasure,
      periodicNSRSAmbientLimitMeasure_isProbability⟩

def periodicAmbientLimitProbability : ProbabilityMeasure Plane :=
  ⟨periodicNSRSAmbientLimitMeasure,
    periodicNSRSAmbientLimitMeasure_isProbability⟩

theorem periodicFullPosteriorProbability_weak_limit :
    Tendsto periodicFullPosteriorProbability (𝓝[>] (0 : ℝ))
      (𝓝 periodicAmbientLimitProbability) := by
  apply probabilityMeasure_tendsto_of_boundedLipschitzConverges
  intro test htest
  have h := residualPosteriorMeasure_periodic_boundedLipschitzConverges test htest
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  have hpos : 0 < epsilon := hepsilon
  simp [periodicFullPosteriorProbability, hpos]

/-- Full genuine posterior probability of the original canonical region's
complement tends to zero, without canonical nonescape. -/
theorem periodic_full_posterior_canonical_complement_tendsto_zero :
    Tendsto (fun epsilon : ℝ =>
      (residualPosteriorMeasure periodicNSRSSkeleton
        periodicStandardGaussianPrior epsilon periodicOriginalCanonicalRegionᶜ).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let F := periodicOriginalCanonicalRegionᶜ
  have hF : IsClosed F := periodicOriginalCanonicalRegion_open.isClosed_compl
  have hnull : (periodicAmbientLimitProbability : Measure Plane) F = 0 :=
    periodic_ambient_limit_canonical_complement_null
  have hfrontier : (periodicAmbientLimitProbability : Measure Plane)
      (frontier F) = 0 := by
    exact measure_mono_null frontier_subset_closure (by simpa [hF.closure_eq] using hnull)
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    periodicFullPosteriorProbability_weak_limit hfrontier
  have hzero : Tendsto (fun epsilon : ℝ =>
      (periodicFullPosteriorProbability epsilon : Measure Plane) F)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by simpa [hnull] using h
  have hreal := ENNReal.tendsto_toReal (by norm_num : (0 : ENNReal) ≠ ⊤) |>.comp hzero
  apply hreal.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  have hpos : 0 < epsilon := hepsilon
  simp [periodicFullPosteriorProbability, hpos, F]

/-- The true full Gaussian evidence has the already established positive
first-order coefficient. -/
theorem periodic_full_evidence_div_epsilon_tendsto :
    Tendsto (fun epsilon : ℝ =>
      (∫ x, residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
        periodicStandardGaussianPrior) / epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (standardGaussianNormalizingConstant 2 *
        (∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume))) := by
  have h := (inv_mul_periodicEvidence_tendsto_periodicSheetRescaledLimit.const_mul
    (standardGaussianNormalizingConstant 2))
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  rw [periodicNSRS_standardGaussianEvidence_eq_normalizingConstant_mul_periodicEvidence]
  field_simp [ne_of_gt (show 0 < epsilon from hepsilon)]

/-- The unnormalised true Gaussian-prior likelihood outside the original
canonical region is little-o of the full first-order scale `epsilon`.
This asserts neither a uniform residual gap nor an `o(epsilon²)` rate. -/
theorem periodic_canonical_complement_likelihood_div_epsilon_tendsto_zero :
    Tendsto (fun epsilon : ℝ =>
      (∫ x in periodicOriginalCanonicalRegionᶜ,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
          periodicStandardGaussianPrior) / epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  letI : IsProbabilityMeasure periodicStandardGaussianPrior :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  have hprod := periodic_full_posterior_canonical_complement_tendsto_zero.mul
    periodic_full_evidence_div_epsilon_tendsto
  have hzero : (0 : ℝ) * (standardGaussianNormalizingConstant 2 *
      (∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume)) = 0 := by ring
  rw [hzero] at hprod
  apply hprod.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  have hpos : 0 < epsilon := hepsilon
  have hratio := residualPosteriorMeasure_toReal_apply
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicStandardGaussianPrior periodicOriginalCanonicalRegionᶜ
    periodicOriginalCanonicalRegion_open.measurableSet.compl hpos
  rw [hratio]
  have hdenpos : 0 <
      ∫ x, residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
        periodicStandardGaussianPrior := by
    rw [periodicNSRS_standardGaussianEvidence_eq_normalizingConstant_mul_periodicEvidence]
    exact mul_pos (standardGaussianNormalizingConstant_pos 2) (periodicEvidence_pos epsilon)
  field_simp [ne_of_gt hdenpos, ne_of_gt hpos]

/-- Because the actual full evidence is asymptotic to a strictly positive
multiple of `epsilon`, posterior complement mass vanishes exactly when its
unnormalised likelihood is `o(epsilon)`. -/
theorem periodic_canonical_complement_mass_iff_likelihood_o_epsilon :
    Tendsto (fun epsilon : ℝ =>
      (residualPosteriorMeasure periodicNSRSSkeleton
        periodicStandardGaussianPrior epsilon periodicOriginalCanonicalRegionᶜ).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 0) ↔
    Tendsto (fun epsilon : ℝ =>
      (∫ x in periodicOriginalCanonicalRegionᶜ,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
          periodicStandardGaussianPrior) / epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  constructor
  · intro _
    exact periodic_canonical_complement_likelihood_div_epsilon_tendsto_zero
  · intro hnum
    letI : IsProbabilityMeasure periodicStandardGaussianPrior :=
      standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
    have hcoef : 0 < standardGaussianNormalizingConstant 2 *
        (∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume) :=
      mul_pos (standardGaussianNormalizingConstant_pos 2)
        periodicSheetRescaledLimitDensity_integral_pos
    have hquot := hnum.div periodic_full_evidence_div_epsilon_tendsto
      (ne_of_gt hcoef)
    have hzero : (0 : ℝ) /
        (standardGaussianNormalizingConstant 2 *
          (∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume)) = 0 := by simp
    rw [hzero] at hquot
    apply hquot.congr'
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    have hpos : 0 < epsilon := hepsilon
    rw [residualPosteriorMeasure_toReal_apply periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicStandardGaussianPrior periodicOriginalCanonicalRegionᶜ
      periodicOriginalCanonicalRegion_open.measurableSet.compl hpos]
    have hdenpos : 0 <
        ∫ x, residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
          periodicStandardGaussianPrior := by
      rw [periodicNSRS_standardGaussianEvidence_eq_normalizingConstant_mul_periodicEvidence]
      exact mul_pos (standardGaussianNormalizingConstant_pos 2) (periodicEvidence_pos epsilon)
    simp only [Pi.div_apply]
    field_simp [ne_of_gt hdenpos, ne_of_gt hpos]

end
end VPSP.N1PeriodicCanonicalComplementPosteriorVanishing20260927

#print axioms VPSP.N1PeriodicCanonicalComplementPosteriorVanishing20260927.periodic_ambient_limit_canonical_complement_null
#print axioms VPSP.N1PeriodicCanonicalComplementPosteriorVanishing20260927.periodicFullPosteriorProbability_weak_limit
#print axioms VPSP.N1PeriodicCanonicalComplementPosteriorVanishing20260927.periodic_full_posterior_canonical_complement_tendsto_zero
#print axioms VPSP.N1PeriodicCanonicalComplementPosteriorVanishing20260927.periodic_canonical_complement_likelihood_div_epsilon_tendsto_zero
#print axioms VPSP.N1PeriodicCanonicalComplementPosteriorVanishing20260927.periodic_canonical_complement_mass_iff_likelihood_o_epsilon
