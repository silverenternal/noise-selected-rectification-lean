import Research.NoiseSelectedRectification.N1AffineC1LiveFullPhysicalNumeratorBridge20260924
import Research.NoiseSelectedRectification.N1AffineNormalizeMeasureProbabilityMiddleware20260924

/-!
# Full posterior to refined candidate-union middleware

The complete affine physical numerator is the unnormalised measure underlying
the genuine finite-noise residual posterior.  This file proves that literal
identification after normalization, then rewrites the refined owned source as
the normalization of the same numerator restricted to the refined candidate
union.  It also exposes the exact normalized mass of the omitted complement.
-/

namespace VPSP.N1AffineFullPosteriorCandidateUnionMiddleware20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924
open VPSP.N1AffineNormalizeMeasureProbabilityMiddleware20260924
open VPSP.N1AffineC1LiveFullPhysicalNumeratorBridge20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- The total mass of the literal Bayesian numerator is the `ENNReal` form of
the full residual evidence used by the genuine posterior. -/
theorem affineActualPhysicalNumeratorMeasure_univ
    (priorMeasure : Measure Plane) [IsProbabilityMeasure priorMeasure]
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    affineActualPhysicalNumeratorMeasure
        (priorMeasure := priorMeasure) epsilon Set.univ =
      ENNReal.ofReal
        (VPSP.P1EnergyGapPosteriorTail.energyGapEvidence priorMeasure
          (residualEnergy affineSheetNSRSSkeleton) epsilon) := by
  rw [affineActualPhysicalNumeratorMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal]
  · rw [residualGaussianLikelihood_eq_energyGapLikelihood]
    rfl
  · rw [residualGaussianLikelihood_eq_energyGapLikelihood]
    exact VPSP.P1EnergyGapPosteriorTail.integrable_energyGapLikelihood priorMeasure
      (measurable_residualEnergy affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
      (residualEnergy_nonneg affineSheetNSRSSkeleton) hepsilon
  · exact Filter.Eventually.of_forall fun _ => Real.exp_nonneg _

/-- The genuine finite-noise residual posterior is exactly the algebraic
normalization of its complete literal Bayesian numerator. -/
theorem residualPosteriorMeasure_eq_affineNormalize_actualNumerator
    (priorMeasure : Measure Plane) [IsProbabilityMeasure priorMeasure]
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    residualPosteriorMeasure affineSheetNSRSSkeleton priorMeasure epsilon =
      affineNormalizeMeasure
        (affineActualPhysicalNumeratorMeasure
          (priorMeasure := priorMeasure) epsilon) := by
  ext S hS
  rw [residualPosteriorMeasure, withDensity_apply _ hS,
    affineNormalizeMeasure, Measure.smul_apply, smul_eq_mul,
    affineActualPhysicalNumeratorMeasure_univ priorMeasure hepsilon,
    affineActualPhysicalNumeratorMeasure, withDensity_apply _ hS]
  rw [← lintegral_const_mul _
    ((measurable_residualGaussianLikelihood affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility epsilon).ennreal_ofReal)]
  apply lintegral_congr
  intro z
  rw [residualPosteriorWeight, ENNReal.ofReal_div_of_pos
    (residualEvidence_pos affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      priorMeasure hepsilon)]
  rw [ENNReal.div_eq_inv_mul]

/-- Under Gaussian-prior compatibility, the genuine posterior is the
normalization of the common ambient-volume numerator used by every refined
cell. -/
theorem residualPosteriorMeasure_eq_affineNormalize_completeNumerator
    {priorMeasure : Measure Plane} [IsProbabilityMeasure priorMeasure]
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    residualPosteriorMeasure affineSheetNSRSSkeleton priorMeasure epsilon =
      affineNormalizeMeasure
        (affineCompletePhysicalNumeratorMeasure prior epsilon) := by
  rw [residualPosteriorMeasure_eq_affineNormalize_actualNumerator
    priorMeasure hepsilon,
    affineActualPhysicalNumeratorMeasure_eq_complete prior epsilon]

/-- The normalized refined owned source is exactly the normalization of the
complete numerator restricted to the literal refined candidate union. -/
theorem affineNormalize_ownedPhysicalNumeratorSum_eq_complete_restrict_candidateUnion
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    affineNormalizeMeasure
        (affineC1LiveOwnedPhysicalNumeratorSum
          A hnonescape hne prior hepsilon) =
      affineNormalizeMeasure
        ((affineCompletePhysicalNumeratorMeasure prior epsilon).restrict
          (affineC1LivePhysicalCandidateUnion
            (A := A) (hnonescape := hnonescape) (hne := hne)
            prior hepsilon)) := by
  rw [affineC1LiveOwnedPhysicalNumeratorSum_eq_complete_restrict_candidateUnion]

/-- Exact complement formula for the genuine posterior.  Thus a raw
candidate-union complement estimate becomes a posterior error simply by
multiplication by the inverse full evidence. -/
theorem residualPosteriorMeasure_candidateUnion_compl
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane} [IsProbabilityMeasure priorMeasure]
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    residualPosteriorMeasure affineSheetNSRSSkeleton priorMeasure epsilon
        (affineC1LivePhysicalCandidateUnion
          (A := A) (hnonescape := hnonescape) (hne := hne)
          prior hepsilon)ᶜ =
      (affineCompletePhysicalNumeratorMeasure prior epsilon Set.univ)⁻¹ *
        affineCompletePhysicalNumeratorMeasure prior epsilon
          (affineC1LivePhysicalCandidateUnion
            (A := A) (hnonescape := hnonescape) (hne := hne)
            prior hepsilon)ᶜ := by
  rw [residualPosteriorMeasure_eq_affineNormalize_completeNumerator
    prior hepsilon]
  unfold affineNormalizeMeasure
  rw [Measure.smul_apply, smul_eq_mul]

/-- The normalized refined source gives zero mass to the literal complement
of its candidate union, independently of positivity of its normalizer. -/
theorem affineNormalize_ownedPhysicalNumeratorSum_candidateUnion_compl_eq_zero
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    affineNormalizeMeasure
        (affineC1LiveOwnedPhysicalNumeratorSum
          A hnonescape hne prior hepsilon)
        (affineC1LivePhysicalCandidateUnion
          (A := A) (hnonescape := hnonescape) (hne := hne)
          prior hepsilon)ᶜ = 0 := by
  rw [affineNormalize_ownedPhysicalNumeratorSum_eq_complete_restrict_candidateUnion]
  unfold affineNormalizeMeasure
  rw [Measure.smul_apply, Measure.restrict_apply
    (measurableSet_affineC1LivePhysicalCandidateUnion
      (A := A) (hnonescape := hnonescape) (hne := hne)
      prior hepsilon).compl]
  simp

end
end VPSP.N1AffineFullPosteriorCandidateUnionMiddleware20260924

#print axioms VPSP.N1AffineFullPosteriorCandidateUnionMiddleware20260924.affineActualPhysicalNumeratorMeasure_univ
#print axioms VPSP.N1AffineFullPosteriorCandidateUnionMiddleware20260924.residualPosteriorMeasure_eq_affineNormalize_actualNumerator
#print axioms VPSP.N1AffineFullPosteriorCandidateUnionMiddleware20260924.residualPosteriorMeasure_eq_affineNormalize_completeNumerator
#print axioms VPSP.N1AffineFullPosteriorCandidateUnionMiddleware20260924.affineNormalize_ownedPhysicalNumeratorSum_eq_complete_restrict_candidateUnion
#print axioms VPSP.N1AffineFullPosteriorCandidateUnionMiddleware20260924.residualPosteriorMeasure_candidateUnion_compl
#print axioms VPSP.N1AffineFullPosteriorCandidateUnionMiddleware20260924.affineNormalize_ownedPhysicalNumeratorSum_candidateUnion_compl_eq_zero
