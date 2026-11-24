import Research.NoiseSelectedRectification.N2PeriodicOriginalIsolatedGqGaussianTransferObstruction20260927
import Research.NoiseSelectedRectification.N2PeriodicOriginalSelectedMixedChargeBridge20260927

/-! The live intrinsic root `G_q` value can weight the genuine likelihood of
each original isolated-labelled selected cell. This is a physical-source
charge: it does not identify the unweighted intrinsic chart-image integral. -/

namespace VPSP.N2PeriodicOriginalSelectedIsolatedRootWeightedCharge20260927

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSClosedGridTaylor
open VPSP.P2NSRSPeriodicBudgetReduction
open VPSP.P2NSRSPeriodicGenericPosteriorBridge
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.N2PeriodicOriginalSelectedIsolatedLabelCharge20260927
open VPSP.N2PeriodicOriginalSelectedMixedChargeBridge20260927
open VPSP.N2PeriodicOriginalSelectedIsolatedPosteriorRate20260927
open VPSP.N2PeriodicOriginalSelectedAllSheetGqSourceCharge20260927
open VPSP.N2PeriodicOriginalSelectedGqSourceMassReverse20260927
open VPSP.N2PeriodicOriginalIsolatedGqGaussianTransferObstruction20260927

noncomputable section

private def isolatedLabelRoot
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (i : originalSelectedIsolatedIndices hnonescape hne) : ℤ :=
  Classical.choose i.2

/-- The exact live root `G_q` field times the actual physical likelihood of
one original allocated cell. The intrinsic factor is evaluated at the cell's
selected base; the likelihood is integrated on that same original cell. -/
def originalSelectedIsolatedRootWeightedCharge
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (epsilon : ℝ)
    (i : originalSelectedIsolatedIndices hnonescape hne) : ENNReal :=
  ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
    periodicNSRSSkeleton_contDiff
    (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne i.1).2) *
  ENNReal.ofReal
    (∫ z in nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne i.1,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
        periodicStandardGaussianPrior)

/-- The actual selected isolated base gives a uniform intrinsic multiplier,
with no new radius or normal-Gram assumption. -/
theorem originalSelectedIsolatedRootWeightedCharge_le_cellLikelihood
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (epsilon : ℝ)
    (i : originalSelectedIsolatedIndices hnonescape hne) :
    originalSelectedIsolatedRootWeightedCharge q hnonescape hne epsilon i ≤
      ENNReal.ofReal
        ((1 + (924 : ℝ) ^ q + (462 : ℝ) ^ q + (3234 : ℝ) ^ q) / Real.pi) *
      ENNReal.ofReal
        (∫ z in nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne i.1,
          residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
            periodicStandardGaussianPrior) := by
  have hlabel := Classical.choose_spec i.2
  have hroot := originalSelected_isolatedLabel_rootGq_le_uniform
    q hnonescape hne i.1 (isolatedLabelRoot hnonescape hne i) hlabel
  unfold originalSelectedIsolatedRootWeightedCharge
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hroot) _

/-- The root-weighted charge has the actual isolated selected union as its
countable source budget. In particular it is quadratic in the noise scale. -/
theorem originalSelectedIsolatedRootWeightedCharge_sum_le_likelihood
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∑' i : originalSelectedIsolatedIndices hnonescape hne,
      originalSelectedIsolatedRootWeightedCharge q hnonescape hne epsilon i) ≤
      ENNReal.ofReal
        ((1 + (924 : ℝ) ^ q + (462 : ℝ) ^ q + (3234 : ℝ) ^ q) / Real.pi) *
      ENNReal.ofReal
        (∫ z in originalSelectedIsolatedLabelUnion hnonescape hne,
          residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
            periodicStandardGaussianPrior) := by
  let S := originalSelectedIsolatedIndices hnonescape hne
  let C : S → Set Plane := fun i => nearLevelCanonicalAllocatedCell
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne i.1
  let L : Plane → ℝ := residualGaussianLikelihood periodicNSRSSkeleton epsilon
  let K : ENNReal := ENNReal.ofReal
    ((1 + (924 : ℝ) ^ q + (462 : ℝ) ^ q + (3234 : ℝ) ^ q) / Real.pi)
  letI : IsProbabilityMeasure periodicStandardGaussianPrior :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  have hLint : Integrable L periodicStandardGaussianPrior := by
    have hm : AEStronglyMeasurable L periodicStandardGaussianPrior :=
      (continuous_residualGaussianLikelihood periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility epsilon).aestronglyMeasurable
    refine (integrable_const (1 : ℝ)).mono' hm ?_
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (residualGaussianLikelihood_nonneg_le_one periodicNSRSSkeleton hepsilon z).1]
      exact (residualGaussianLikelihood_nonneg_le_one periodicNSRSSkeleton hepsilon z).2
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
  have hunion : (⋃ i : S, C i) =
      originalSelectedIsolatedLabelUnion hnonescape hne := by
    ext z
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
      obtain ⟨k, hk⟩ := i.2
      exact Set.mem_iUnion.mpr ⟨i.1, Set.mem_iUnion.mpr ⟨k, hk, hi⟩⟩
    · intro hz
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hn
      exact Set.mem_iUnion.mpr ⟨⟨n, ⟨k, hk.1⟩⟩, hk.2⟩
  have hcellcast : ∀ i : S,
      ENNReal.ofReal (∫ z in C i, L z ∂periodicStandardGaussianPrior) =
        ∫⁻ z in C i, ENNReal.ofReal (L z) ∂periodicStandardGaussianPrior := by
    intro i
    exact ofReal_integral_eq_lintegral_ofReal hLint.integrableOn
      (Filter.Eventually.of_forall fun z =>
        (residualGaussianLikelihood_nonneg_le_one periodicNSRSSkeleton hepsilon z).1)
  have hsource :
      (∑' i : S, ENNReal.ofReal
        (∫ z in C i, L z ∂periodicStandardGaussianPrior)) =
      ENNReal.ofReal
        (∫ z in originalSelectedIsolatedLabelUnion hnonescape hne,
          L z ∂periodicStandardGaussianPrior) := by
    simp_rw [hcellcast]
    rw [← lintegral_iUnion hCmeas hCdis, hunion]
    exact (ofReal_integral_eq_lintegral_ofReal hLint.integrableOn
      (Filter.Eventually.of_forall fun z =>
        (residualGaussianLikelihood_nonneg_le_one periodicNSRSSkeleton hepsilon z).1)).symm
  calc
    _ ≤ ∑' i : S, K * ENNReal.ofReal
        (∫ z in C i, L z ∂periodicStandardGaussianPrior) := by
          apply ENNReal.tsum_le_tsum
          intro i
          exact originalSelectedIsolatedRootWeightedCharge_le_cellLikelihood
            q hnonescape hne epsilon i
    _ = K * (∑' i : S, ENNReal.ofReal
        (∫ z in C i, L z ∂periodicStandardGaussianPrior)) := ENNReal.tsum_mul_left
    _ = _ := by rw [hsource]

/-- Explicit rank-two consequence for the root-weighted original allocation. -/
theorem originalSelectedIsolatedRootWeightedCharge_sum_le_quadratic
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∑' i : originalSelectedIsolatedIndices hnonescape hne,
      originalSelectedIsolatedRootWeightedCharge q hnonescape hne epsilon i) ≤
      ENNReal.ofReal
        ((1 + (924 : ℝ) ^ q + (462 : ℝ) ^ q + (3234 : ℝ) ^ q) / Real.pi) *
      ENNReal.ofReal (selectedIsolatedLikelihoodConstant * epsilon ^ 2) := by
  exact (originalSelectedIsolatedRootWeightedCharge_sum_le_likelihood
    q hnonescape hne hepsilon).trans
      (mul_le_mul_right (ENNReal.ofReal_le_ofReal
        (by simpa [selectedIsolatedLikelihoodConstant] using
          (originalSelectedIsolatedLabelUnion_likelihood_rankTwo
            hnonescape hne hepsilon))) _)

/-- The mixed all-label theorem is instantiated by a concrete live-root
physical-source charge on the original isolated selected cells. This makes
no claim about an unweighted chart-image `G_q` charge. -/
theorem originalSelected_allLabel_rootWeightedCharge_le
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∑' i : originalSelectedSheetIndices hnonescape hne,
      periodicOriginalSelectedProjectedGqCharge q hnonescape hne epsilon i.1) +
    (∑' i : originalSelectedIsolatedIndices hnonescape hne,
      originalSelectedIsolatedRootWeightedCharge q hnonescape hne epsilon i) ≤
    ENNReal.ofReal ((4 : ℝ) *
      ((1 + (108 : ℝ) ^ q + (54 : ℝ) ^ q + (162 : ℝ) ^ q) *
        Real.exp (1 / 2))) *
      ENNReal.ofReal
        (standardGaussianNormalizingConstant 2 * periodicEvidence epsilon) +
    ENNReal.ofReal
      ((1 + (924 : ℝ) ^ q + (462 : ℝ) ^ q + (3234 : ℝ) ^ q) / Real.pi) *
      ENNReal.ofReal (selectedIsolatedLikelihoodConstant * epsilon ^ 2) := by
  exact originalSelected_allLabelGq_of_isolatedComparison q hnonescape hne
    hepsilon (originalSelectedIsolatedRootWeightedCharge q hnonescape hne epsilon)
    (ENNReal.ofReal
      ((1 + (924 : ℝ) ^ q + (462 : ℝ) ^ q + (3234 : ℝ) ^ q) / Real.pi))
    (originalSelectedIsolatedRootWeightedCharge_sum_le_likelihood
      q hnonescape hne hepsilon)

end
end VPSP.N2PeriodicOriginalSelectedIsolatedRootWeightedCharge20260927

#print axioms VPSP.N2PeriodicOriginalSelectedIsolatedRootWeightedCharge20260927.originalSelectedIsolatedRootWeightedCharge_le_cellLikelihood
#print axioms VPSP.N2PeriodicOriginalSelectedIsolatedRootWeightedCharge20260927.originalSelectedIsolatedRootWeightedCharge_sum_le_likelihood
#print axioms VPSP.N2PeriodicOriginalSelectedIsolatedRootWeightedCharge20260927.originalSelectedIsolatedRootWeightedCharge_sum_le_quadratic
#print axioms VPSP.N2PeriodicOriginalSelectedIsolatedRootWeightedCharge20260927.originalSelected_allLabel_rootWeightedCharge_le
