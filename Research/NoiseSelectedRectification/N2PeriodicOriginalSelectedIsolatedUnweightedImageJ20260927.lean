import Research.NoiseSelectedRectification.N2PeriodicOriginalSelectedIsolatedRootWeightedCharge20260927

/-! The actual isolated selected chart has an exact unweighted Gaussian/Jacobian
transport. Its source mass is independent of posterior noise; the quadratic
likelihood charge is a different integral. -/

namespace VPSP.N2PeriodicOriginalSelectedIsolatedUnweightedImageJ20260927

set_option maxHeartbeats 800000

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
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.N2SelectedCellGapGeometry20260926
open VPSP.N2PeriodicOriginalSelectedIsolatedLabelCharge20260927
open VPSP.N2PeriodicOriginalSelectedIsolatedRootWeightedCharge20260927
open VPSP.N2PeriodicOriginalIsolatedGqGaussianTransferObstruction20260927
open VPSP.N2PeriodicOriginalSelectedMixedChargeBridge20260927
open VPSP.N2PeriodicCanonicalSelectedGqDeterminantInterface20260927
open VPSP.N2SelectedCellPhysicalInverseCOV20260926

noncomputable section

private theorem residualGaussianLikelihood_zero (z : Plane) :
    residualGaussianLikelihood periodicNSRSSkeleton 0 z = 1 := by
  simp [residualGaussianLikelihood]

/-- Exact unweighted Gaussian/Jacobian transfer through the original
selected inverse on the whole original selected cell. -/
theorem originalSelected_gaussianJacobian_image_eq_priorCell
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    (∫ w in selectedCellChartImage periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
      periodicOriginalSelectedJacobian hnonescape hne n w *
        (standardGaussianNormalizingConstant 2 *
          periodicNSRSSkeleton.gaussianWeight
            (periodicOriginalSelectedInverse hnonescape hne n w))) =
    (periodicStandardGaussianPrior
      (nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)).toReal := by
  have hcov := selectedCell_gaussianLikelihood_inverseCOV
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
    (standardGaussianDensityPriorCompatibility periodicNSRSSkeleton) 0
  simpa [residualGaussianLikelihood_zero, Measure.real_def,
    standardGaussianDensityPriorCompatibility, gaussianDensityPriorCompatibility,
    periodicOriginalSelectedJacobian, periodicOriginalSelectedInverse,
    periodicStandardGaussianPrior] using hcov.symm

/-- Same-cell transport for the literal intrinsic `G_q` at an isolated
selected root. The integrand has the actual selected inverse Jacobian and
physical Gaussian, with no residual likelihood factor. -/
theorem originalSelected_isolatedRootGq_imageJ_eq_priorCell
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (k : ℤ)
    (hlabel : nearLevelCanonicalAllocationLabel periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n = Sum.inr k) :
    (∫ w in selectedCellChartImage periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
      closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
        periodicNSRSSkeleton_contDiff
        (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 *
      (periodicOriginalSelectedJacobian hnonescape hne n w *
        (standardGaussianNormalizingConstant 2 *
          periodicNSRSSkeleton.gaussianWeight
            (periodicOriginalSelectedInverse hnonescape hne n w)))) =
    closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
      periodicNSRSSkeleton_contDiff (pairToPlane (periodicIsolatedPoint k)) *
      (periodicStandardGaussianPrior
        (nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)).toReal := by
  rw [originalSelected_isolatedLabel_has_rootCentre hnonescape hne n k hlabel]
  rw [integral_const_mul]
  rw [originalSelected_gaussianJacobian_image_eq_priorCell hnonescape hne n]

/-- The unweighted image charge, expressed via its exact same-cell COV
source identity. It contains no residual likelihood. -/
def originalSelectedIsolatedRootGqImageJCharge
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (i : originalSelectedIsolatedIndices hnonescape hne) : ENNReal :=
  ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
    periodicNSRSSkeleton_contDiff
    (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne i.1).2) *
  periodicStandardGaussianPrior
    (nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne i.1)

/-- The real chart integral defining each isolated image charge agrees with
the `ENNReal` source-mass form used by the countable budget. -/
theorem originalSelected_isolatedRootGq_imageJ_ofReal_eq_charge
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (i : originalSelectedIsolatedIndices hnonescape hne) :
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
          (standardGaussianNormalizingConstant 2 *
            periodicNSRSSkeleton.gaussianWeight
              (periodicOriginalSelectedInverse hnonescape hne i.1 w)))) =
      originalSelectedIsolatedRootGqImageJCharge q hnonescape hne i := by
  obtain ⟨k, hk⟩ := i.2
  rw [originalSelected_isolatedRootGq_imageJ_eq_priorCell
    q hnonescape hne i.1 k hk]
  let cell := nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne i.1
  let μ : Measure Plane := periodicStandardGaussianPrior
  letI : IsProbabilityMeasure μ :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  have hmass : 0 ≤ (μ cell).toReal := ENNReal.toReal_nonneg
  have hfinite : μ cell ≠ ∞ := measure_ne_top μ cell
  rw [mul_comm, ENNReal.ofReal_mul hmass, ENNReal.ofReal_toReal hfinite]
  simp only [originalSelectedIsolatedRootGqImageJCharge]
  rw [originalSelected_isolatedLabel_has_rootCentre hnonescape hne i.1 k hk]
  exact mul_comm _ _

/-- Disjoint original physical owner cells give a finite universal budget
for the countable unweighted isolated root-Gq image charges. -/
theorem originalSelectedIsolatedRootGqImageJCharge_sum_le_uniform
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    (∑' i : originalSelectedIsolatedIndices hnonescape hne,
      originalSelectedIsolatedRootGqImageJCharge q hnonescape hne i) ≤
    ENNReal.ofReal
      ((1 + (924 : ℝ) ^ q + (462 : ℝ) ^ q + (3234 : ℝ) ^ q) / Real.pi) := by
  let S := originalSelectedIsolatedIndices hnonescape hne
  let C : S → Set Plane := fun i => nearLevelCanonicalAllocatedCell
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne i.1
  let μ : Measure Plane := periodicStandardGaussianPrior
  let K : ENNReal := ENNReal.ofReal
    ((1 + (924 : ℝ) ^ q + (462 : ℝ) ^ q + (3234 : ℝ) ^ q) / Real.pi)
  letI : IsProbabilityMeasure μ :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  have hCmeas : ∀ i : S, MeasurableSet (C i) := by
    intro i
    exact measurableSet_nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne i.1
  have hCdis : Pairwise (Function.onFun Disjoint C) := by
    intro i j hij
    apply pairwiseDisjoint_nearLevelCanonicalAllocatedCell
      periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
    intro heq
    exact hij (Subtype.ext heq)
  have hsum : (∑' i : S, μ (C i)) = μ (⋃ i : S, C i) :=
    (measure_iUnion (μ := μ) hCdis hCmeas).symm
  have hunion : μ (⋃ i : S, C i) ≤ 1 := by
    simpa only [measure_univ] using
      (measure_mono (μ := μ) (show (⋃ i : S, C i) ⊆ Set.univ from Set.subset_univ _))
  calc
    _ ≤ ∑' i : S, K * μ (C i) := by
      apply ENNReal.tsum_le_tsum
      intro i
      obtain ⟨k, hk⟩ := i.2
      have hroot := originalSelected_isolatedLabel_rootGq_le_uniform
        q hnonescape hne i.1 k hk
      simpa only [originalSelectedIsolatedRootGqImageJCharge, K, μ, C] using
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal hroot) (μ (C i)))
    _ = K * (∑' i : S, μ (C i)) := ENNReal.tsum_mul_left
    _ ≤ K * 1 := by
      rw [hsum]
      simpa only [mul_comm] using (mul_le_mul_right hunion K)
    _ = _ := by simp [K]

end
end VPSP.N2PeriodicOriginalSelectedIsolatedUnweightedImageJ20260927

#print axioms VPSP.N2PeriodicOriginalSelectedIsolatedUnweightedImageJ20260927.originalSelected_gaussianJacobian_image_eq_priorCell
#print axioms VPSP.N2PeriodicOriginalSelectedIsolatedUnweightedImageJ20260927.originalSelected_isolatedRootGq_imageJ_eq_priorCell
#print axioms VPSP.N2PeriodicOriginalSelectedIsolatedUnweightedImageJ20260927.originalSelected_isolatedRootGq_imageJ_ofReal_eq_charge
#print axioms VPSP.N2PeriodicOriginalSelectedIsolatedUnweightedImageJ20260927.originalSelectedIsolatedRootGqImageJCharge_sum_le_uniform
