import Research.NoiseSelectedRectification.N3AffineActualFullEvidenceLimit20260926
import Research.NoiseSelectedRectification.N3AffineActualSelectedCellCountableExchange20260926

/-! The actual promoted affine region captures the entire leading-order
evidence.  This compares two independently proved limits through the exact
finite-noise partition of the same physical prior and likelihood. -/

namespace VPSP.N3AffineActualComplementLimit20260926

open Set Filter Topology MeasureTheory ProbabilityTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSPromotedComplementTail
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetGaussianPrior20260923
open VPSP.N3AffineActualSelectedCellCountableExchange20260926
open VPSP.N3AffineActualFullEvidenceLimit20260926

noncomputable section

def affineActualComplementNormalizedMass
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (epsilon : ℝ) : ℝ :=
  (∫ z in (nearLevelCanonicalAllocatedRegion affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne)ᶜ,
    residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
      ∂affineSheetStandardGaussianPrior) / epsilon

/-- The normalized likelihood on the literal complement is the difference
between full evidence and the countable selected-cell integral. -/
theorem affineActualComplementNormalizedMass_eq_full_sub_selected
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    affineActualComplementNormalizedMass hnonescape hne epsilon =
      (∫ z : NSRSAmbient 2,
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
          ∂affineSheetStandardGaussianPrior) / epsilon -
      ∑' n, affineSelectedCellNormalizedMass hnonescape hne n epsilon := by
  letI : IsProbabilityMeasure affineSheetStandardGaussianPrior :=
    affineSheet_standardGaussianPrior_isProbability
  have hpartition := residualEvidence_eq_tsum_promotedAllocatedCells_add_complement
    affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership
    hnonescape hne affineSheetStandardGaussianPrior hepsilon
  change (∫ z : NSRSAmbient 2,
      residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
        ∂affineSheetStandardGaussianPrior) =
    (∑' n, ∫ z in nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
      residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
        ∂affineSheetStandardGaussianPrior) +
    ∫ z in (nearLevelCanonicalAllocatedRegion affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne)ᶜ,
      residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
        ∂affineSheetStandardGaussianPrior at hpartition
  unfold affineActualComplementNormalizedMass affineSelectedCellNormalizedMass
  rw [tsum_div_const]
  rw [← sub_div]
  congr 1
  linarith

/-- There is no leading-order cemetery mass for the actual affine allocation. -/
theorem tendsto_affineActualComplementNormalizedMass_zero
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    Tendsto (affineActualComplementNormalizedMass hnonescape hne)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hlim := (tendsto_affine_actualFullEvidence_div_epsilon_eq_one).sub
    (tendsto_tsum_affine_actualSelectedCellNormalizedMass_one hnonescape hne)
  have heq : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      affineActualComplementNormalizedMass hnonescape hne epsilon =
        (∫ z : NSRSAmbient 2,
          residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
            ∂affineSheetStandardGaussianPrior) / epsilon -
        ∑' n, affineSelectedCellNormalizedMass hnonescape hne n epsilon := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact affineActualComplementNormalizedMass_eq_full_sub_selected
      hnonescape hne hepsilon
  have htarget : Tendsto (affineActualComplementNormalizedMass hnonescape hne)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 - 1)) := by
    apply hlim.congr'
    filter_upwards [heq] with epsilon hε
    exact hε.symm
  simpa only [sub_self] using htarget

/-- The literal posterior assigns vanishing weight to the promoted-region
complement; its denominator is the complete affine evidence. -/
theorem tendsto_affineActualComplementPosteriorWeight_zero
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    Tendsto (fun epsilon : ℝ =>
      VPSP.P1EnergyGapPosteriorTail.energyGapPosteriorRegionWeight
        affineSheetStandardGaussianPrior
        (residualEnergy affineSheetNSRSSkeleton) epsilon
        (nearLevelCanonicalAllocatedRegion affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne)ᶜ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hquot := (tendsto_affineActualComplementNormalizedMass_zero hnonescape hne).div
    tendsto_affine_actualFullEvidence_div_epsilon_eq_one (by norm_num : (1 : ℝ) ≠ 0)
  have heq : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      VPSP.P1EnergyGapPosteriorTail.energyGapPosteriorRegionWeight
        affineSheetStandardGaussianPrior
        (residualEnergy affineSheetNSRSSkeleton) epsilon
        (nearLevelCanonicalAllocatedRegion affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne)ᶜ =
      affineActualComplementNormalizedMass hnonescape hne epsilon /
        ((∫ z : NSRSAmbient 2,
          residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
            ∂affineSheetStandardGaussianPrior) / epsilon) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    simp only [VPSP.P1EnergyGapPosteriorTail.energyGapPosteriorRegionWeight,
      VPSP.P1EnergyGapPosteriorTail.energyGapEvidence,
      residualGaussianLikelihood_eq_energyGapLikelihood,
      affineActualComplementNormalizedMass]
    exact (div_div_div_cancel_right₀ hepsilon.ne' _ _).symm
  have htarget : Tendsto (fun epsilon : ℝ =>
      VPSP.P1EnergyGapPosteriorTail.energyGapPosteriorRegionWeight
        affineSheetStandardGaussianPrior
        (residualEnergy affineSheetNSRSSkeleton) epsilon
        (nearLevelCanonicalAllocatedRegion affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne)ᶜ)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 / 1)) := by
    apply hquot.congr'
    filter_upwards [heq] with epsilon hε
    exact hε.symm
  simpa only [zero_div] using htarget

end
end VPSP.N3AffineActualComplementLimit20260926

#print axioms VPSP.N3AffineActualComplementLimit20260926.tendsto_affineActualComplementNormalizedMass_zero
#print axioms VPSP.N3AffineActualComplementLimit20260926.tendsto_affineActualComplementPosteriorWeight_zero
