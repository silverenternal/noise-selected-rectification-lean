import Research.NoiseSelectedRectification.N2PeriodicOriginalSelectedIsolatedUnweightedImageJ20260927
import Research.NoiseSelectedRectification.G2_2LocalIntrinsicGqDensityFloor20260923

/-! The likelihood-weighted intrinsic root charge is an integral on the
literal image of each original selected chart. This uses the same allocated
physical owner and the same inverse Jacobian as the unweighted image charge.
The likelihood factor is essential: the unweighted image charge has a fixed
source mass and need not have the quadratic noise rate. -/

namespace VPSP.N2PeriodicOriginalSelectedIsolatedWeightedImageCOV20260927

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSClosedGridTaylor
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.P2NSRSPeriodicGenericPosteriorBridge
open VPSP.P2NSRSPeriodicBudgetReduction
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.N2PeriodicOriginalSelectedIsolatedLabelCharge20260927
open VPSP.N2PeriodicOriginalSelectedIsolatedRootWeightedCharge20260927
open VPSP.N2PeriodicOriginalSelectedIsolatedUnweightedImageJ20260927
open VPSP.G2_2LocalIntrinsicGqDensityFloor20260923
open VPSP.P2NSRSPeriodicNormalGram
open VPSP.N2PeriodicOriginalSelectedMixedChargeBridge20260927
open VPSP.N2PeriodicOriginalIsolatedGqGaussianTransferObstruction20260927
open VPSP.N2PeriodicOriginalSelectedIsolatedPosteriorRate20260927
open VPSP.N2SelectedCellGapGeometry20260926
open VPSP.N2PeriodicCanonicalSelectedGqDeterminantInterface20260927
open VPSP.N2SelectedCellPhysicalInverseCOV20260926

noncomputable section

/-- The original chart-image integral equals the likelihood-weighted charge
of its very same disjointified physical owner cell. -/
theorem isolatedRootGq_weighted_image_eq_owner
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (epsilon : ℝ) (i : originalSelectedIsolatedIndices hnonescape hne) :
    (∫ w in selectedCellChartImage periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne i.1,
      closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
        periodicNSRSSkeleton_contDiff
        (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne i.1).2 *
      (periodicOriginalSelectedJacobian hnonescape hne i.1 w *
        ((standardGaussianNormalizingConstant 2 *
          periodicNSRSSkeleton.gaussianWeight
            (periodicOriginalSelectedInverse hnonescape hne i.1 w)) *
          residualGaussianLikelihood periodicNSRSSkeleton epsilon
            (periodicOriginalSelectedInverse hnonescape hne i.1 w)))) =
    closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
      periodicNSRSSkeleton_contDiff
      (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne i.1).2 *
      (∫ z in nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne i.1,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          periodicStandardGaussianPrior) := by
  rw [integral_const_mul]
  rw [selectedCell_gaussianLikelihood_inverseCOV
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne i.1
    (standardGaussianDensityPriorCompatibility periodicNSRSSkeleton) epsilon]
  rfl

/-- The countable sum of the literal likelihood-weighted image integrals
inherits the quadratic bound from the original disjoint physical owners. -/
theorem weighted_image_sum_le_quadratic
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∑' i : originalSelectedIsolatedIndices hnonescape hne,
      ENNReal.ofReal
        (∫ w in selectedCellChartImage periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne i.1,
          closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
            periodicNSRSSkeleton_contDiff
            (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
              periodicNSRSSkeleton_hasCleanStratumCompatibility
              periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne i.1).2 *
          (periodicOriginalSelectedJacobian hnonescape hne i.1 w *
            ((standardGaussianNormalizingConstant 2 *
              periodicNSRSSkeleton.gaussianWeight
                (periodicOriginalSelectedInverse hnonescape hne i.1 w)) *
              residualGaussianLikelihood periodicNSRSSkeleton epsilon
                (periodicOriginalSelectedInverse hnonescape hne i.1 w))))) ≤
      ENNReal.ofReal
        ((1 + (924 : ℝ) ^ q + (462 : ℝ) ^ q + (3234 : ℝ) ^ q) / Real.pi) *
      ENNReal.ofReal (selectedIsolatedLikelihoodConstant * epsilon ^ 2) := by
  have hcell : ∀ i : originalSelectedIsolatedIndices hnonescape hne,
      ENNReal.ofReal
        (∫ w in selectedCellChartImage periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne i.1,
          closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
            periodicNSRSSkeleton_contDiff
            (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
              periodicNSRSSkeleton_hasCleanStratumCompatibility
              periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne i.1).2 *
          (periodicOriginalSelectedJacobian hnonescape hne i.1 w *
            ((standardGaussianNormalizingConstant 2 *
              periodicNSRSSkeleton.gaussianWeight
                (periodicOriginalSelectedInverse hnonescape hne i.1 w)) *
              residualGaussianLikelihood periodicNSRSSkeleton epsilon
                (periodicOriginalSelectedInverse hnonescape hne i.1 w)))) =
      originalSelectedIsolatedRootWeightedCharge q hnonescape hne epsilon i := by
    intro i
    rw [isolatedRootGq_weighted_image_eq_owner]
    have hnonneg : 0 ≤ closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
        periodicNSRSSkeleton_contDiff
        (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne i.1).2 := by
      obtain ⟨k, hk⟩ := i.2
      rw [originalSelected_isolatedLabel_has_rootCentre hnonescape hne i.1 k hk]
      have hgram : 0 < periodicNSRSSkeleton.normalGram
          (pairToPlane (periodicIsolatedPoint k)) := by
        rw [periodicNSRSSkeleton_normalGram_at_isolatedPoint]
        exact Real.pi_pos
      have hfloor := gaussian_div_normalGram_le_closedGridDerivedIntrinsicGqIntegrand
        q periodicNSRSSkeleton periodicNSRSSkeleton_contDiff
        (pairToPlane (periodicIsolatedPoint k)) hgram
      exact (div_nonneg
        (by unfold NSRSFibreSkeleton.gaussianWeight; exact (Real.exp_pos _).le)
        hgram.le).trans hfloor
    rw [ENNReal.ofReal_mul hnonneg]
    rfl
  simp_rw [hcell]
  exact originalSelectedIsolatedRootWeightedCharge_sum_le_quadratic
    q hnonescape hne hepsilon

end
end VPSP.N2PeriodicOriginalSelectedIsolatedWeightedImageCOV20260927

#print axioms VPSP.N2PeriodicOriginalSelectedIsolatedWeightedImageCOV20260927.isolatedRootGq_weighted_image_eq_owner
#print axioms VPSP.N2PeriodicOriginalSelectedIsolatedWeightedImageCOV20260927.weighted_image_sum_le_quadratic
