import Research.NoiseSelectedRectification.N3PeriodicSelectedCountableExchange20260927

/-! The original periodic canonical selected allocation carries the entire
leading evidence coefficient, conditional on its explicit nonescape premise. -/

namespace VPSP.N3PeriodicSelectedComplementLimit20260927

open Set Filter Topology MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P1PeriodicMixedCodimensionRescaledSheet
open VPSP.N2PeriodicSelectedPhysicalTailNSRSTransport20260927
open VPSP.N3PeriodicSelectedCountableExchange20260927

noncomputable section

def periodicSelectedComplementNormalizedMass
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (epsilon : ℝ) : ℝ :=
  (∫ x in (nearLevelCanonicalAllocatedRegion periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne)ᶜ,
    residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
      gaussianDensityPrior periodicNSRSSkeleton
        (standardGaussianNormalizingConstant 2)) / epsilon

/-- Exact normalized partition of the literal Gaussian-prior evidence. -/
theorem periodicSelectedComplementNormalizedMass_eq_full_sub_selected
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    periodicSelectedComplementNormalizedMass hnonescape hne epsilon =
      (∫ x : Plane, residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
        gaussianDensityPrior periodicNSRSSkeleton
          (standardGaussianNormalizingConstant 2)) / epsilon -
      ∑' n, periodicSelectedCellNormalizedMass hnonescape hne n epsilon := by
  let μ := gaussianDensityPrior periodicNSRSSkeleton
    (standardGaussianNormalizingConstant 2)
  letI : IsProbabilityMeasure μ :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  have hpartition := residualEvidence_eq_tsum_promotedAllocatedCells_add_complement
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne μ hepsilon
  change (∫ x : Plane, residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂μ) =
      (∑' n, ∫ x in nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂μ) +
      ∫ x in (nearLevelCanonicalAllocatedRegion periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne)ᶜ,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂μ at hpartition
  unfold periodicSelectedComplementNormalizedMass periodicSelectedCellNormalizedMass
  rw [tsum_div_const, ← sub_div]
  congr 1
  linarith

/-- No leading-order likelihood remains outside the same original periodic
selected allocation. -/
theorem tendsto_periodicSelectedComplementNormalizedMass_zero
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Tendsto (periodicSelectedComplementNormalizedMass hnonescape hne)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let L := standardGaussianNormalizingConstant 2 *
    ∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume
  have hfull : Tendsto (fun epsilon : ℝ =>
      (∫ x : Plane, residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
        gaussianDensityPrior periodicNSRSSkeleton
          (standardGaussianNormalizingConstant 2)) / epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    convert periodic_full_gaussianPrior_evidence_div_epsilon_tendsto using 1
    ext epsilon
    ring
  have hselected :=
    tendsto_tsum_periodicSelectedCellNormalizedMass_fullEvidence hnonescape hne
  have hlim := hfull.sub hselected
  have heq : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      periodicSelectedComplementNormalizedMass hnonescape hne epsilon =
        (∫ x : Plane, residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
          gaussianDensityPrior periodicNSRSSkeleton
            (standardGaussianNormalizingConstant 2)) / epsilon -
        ∑' n, periodicSelectedCellNormalizedMass hnonescape hne n epsilon := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact periodicSelectedComplementNormalizedMass_eq_full_sub_selected
      hnonescape hne hepsilon
  have htarget : Tendsto (periodicSelectedComplementNormalizedMass hnonescape hne)
      (𝓝[>] (0 : ℝ)) (𝓝 (L - L)) := by
    apply hlim.congr'
    filter_upwards [heq] with epsilon hε
    exact hε.symm
  simpa only [sub_self] using htarget

/-- The genuine full-evidence-normalized posterior gives asymptotically
zero mass to the complement of the original periodic selected allocation. -/
theorem tendsto_periodicSelectedComplementPosteriorWeight_zero
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Tendsto (fun epsilon : ℝ =>
      VPSP.P1EnergyGapPosteriorTail.energyGapPosteriorRegionWeight
        (gaussianDensityPrior periodicNSRSSkeleton
          (standardGaussianNormalizingConstant 2))
        (residualEnergy periodicNSRSSkeleton) epsilon
        (nearLevelCanonicalAllocatedRegion periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne)ᶜ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let L := standardGaussianNormalizingConstant 2 *
    ∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume
  have hL : L ≠ 0 := ne_of_gt (mul_pos
    (standardGaussianNormalizingConstant_pos 2)
    periodicSheetRescaledLimitDensity_integral_pos)
  have hfull : Tendsto (fun epsilon : ℝ =>
      (∫ x : Plane, residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
        gaussianDensityPrior periodicNSRSSkeleton
          (standardGaussianNormalizingConstant 2)) / epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    convert periodic_full_gaussianPrior_evidence_div_epsilon_tendsto using 1
    ext epsilon
    ring
  have hquot := (tendsto_periodicSelectedComplementNormalizedMass_zero
    hnonescape hne).div hfull hL
  have heq : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      VPSP.P1EnergyGapPosteriorTail.energyGapPosteriorRegionWeight
        (gaussianDensityPrior periodicNSRSSkeleton
          (standardGaussianNormalizingConstant 2))
        (residualEnergy periodicNSRSSkeleton) epsilon
        (nearLevelCanonicalAllocatedRegion periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne)ᶜ =
      periodicSelectedComplementNormalizedMass hnonescape hne epsilon /
        ((∫ x : Plane, residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
          gaussianDensityPrior periodicNSRSSkeleton
            (standardGaussianNormalizingConstant 2)) / epsilon) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    simp only [VPSP.P1EnergyGapPosteriorTail.energyGapPosteriorRegionWeight,
      VPSP.P1EnergyGapPosteriorTail.energyGapEvidence,
      residualGaussianLikelihood_eq_energyGapLikelihood,
      periodicSelectedComplementNormalizedMass]
    exact (div_div_div_cancel_right₀ hepsilon.ne' _ _).symm
  have htarget : Tendsto (fun epsilon : ℝ =>
      VPSP.P1EnergyGapPosteriorTail.energyGapPosteriorRegionWeight
        (gaussianDensityPrior periodicNSRSSkeleton
          (standardGaussianNormalizingConstant 2))
        (residualEnergy periodicNSRSSkeleton) epsilon
        (nearLevelCanonicalAllocatedRegion periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne)ᶜ)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 / L)) := by
    apply hquot.congr'
    filter_upwards [heq] with epsilon hε
    exact hε.symm
  simpa only [zero_div] using htarget

end
end VPSP.N3PeriodicSelectedComplementLimit20260927

#print axioms VPSP.N3PeriodicSelectedComplementLimit20260927.periodicSelectedComplementNormalizedMass_eq_full_sub_selected
#print axioms VPSP.N3PeriodicSelectedComplementLimit20260927.tendsto_periodicSelectedComplementNormalizedMass_zero
#print axioms VPSP.N3PeriodicSelectedComplementLimit20260927.tendsto_periodicSelectedComplementPosteriorWeight_zero
