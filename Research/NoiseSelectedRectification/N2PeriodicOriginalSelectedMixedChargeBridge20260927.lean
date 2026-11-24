import Research.NoiseSelectedRectification.N2PeriodicOriginalSelectedAllSheetGqSourceCharge20260927
import Research.NoiseSelectedRectification.N2PeriodicOriginalSelectedLabelPartition20260927
import Research.NoiseSelectedRectification.N2PeriodicOriginalSelectedIsolatedPosteriorRate20260927

/-! A mixed, fully original-allocation budget. The sheet term is the
likelihood-weighted projected `G_q` charge, including off-sheet source points
owned by a sheet label. The isolated term is genuine physical likelihood,
not an intrinsic `G_q` chart charge. -/

namespace VPSP.N2PeriodicOriginalSelectedMixedChargeBridge20260927

open Set MeasureTheory
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.N2PeriodicOriginalSelectedGqSourceMassReverse20260927
open VPSP.N2PeriodicOriginalSelectedAllSheetGqSourceCharge20260927
open VPSP.N2PeriodicOriginalSelectedIsolatedLabelCharge20260927
open VPSP.N2PeriodicOriginalSelectedIsolatedPosteriorRate20260927
open VPSP.N2PeriodicOriginalSelectedLabelPartition20260927
open VPSP.N2PeriodicSheetCanonicalIncidenceCharge20260927

noncomputable section

/-- Every label of the actual selected allocation is accounted for by a
projected-Gq sheet charge or by a rank-two isolated likelihood charge.
The two summands have different meanings; this is deliberately not called
an intrinsic all-label `G_q` budget. -/
theorem originalSelected_mixedProjectedGq_and_isolatedLikelihood_le
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∑' i : originalSelectedSheetIndices hnonescape hne,
      periodicOriginalSelectedProjectedGqCharge q hnonescape hne epsilon i.1) +
      ENNReal.ofReal
        (∫ z in originalSelectedIsolatedLabelUnion hnonescape hne,
          residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
            periodicStandardGaussianPrior) ≤
    ENNReal.ofReal ((4 : ℝ) *
      ((1 + (108 : ℝ) ^ q + (54 : ℝ) ^ q + (162 : ℝ) ^ q) *
        Real.exp (1 / 2))) *
      ENNReal.ofReal
        (standardGaussianNormalizingConstant 2 * periodicEvidence epsilon) +
      ENNReal.ofReal (selectedIsolatedLikelihoodConstant * epsilon ^ 2) := by
  apply add_le_add
  · exact periodicOriginalSelectedProjectedGqCharge_allSheetLabels_le_evidence
      q hnonescape hne hepsilon
  · apply ENNReal.ofReal_le_ofReal
    simpa [selectedIsolatedLikelihoodConstant] using
      (originalSelectedIsolatedLabelUnion_likelihood_rankTwo
        hnonescape hne hepsilon)

/-- The mixed charge accompanies an exact physical likelihood partition of
the same original disjointified selected region. No comparison of the sheet
likelihood integral with the projected `G_q` charge is asserted. -/
theorem originalSelected_physicalLikelihood_partition_and_isolatedRate
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ z in nearLevelCanonicalAllocatedRegion periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          periodicStandardGaussianPrior) =
      (∫ z in originalSelectedSheetLabelUnion hnonescape hne,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          periodicStandardGaussianPrior) +
      (∫ z in originalSelectedIsolatedLabelUnion hnonescape hne,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          periodicStandardGaussianPrior) ∧
    (∫ z in originalSelectedIsolatedLabelUnion hnonescape hne,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
        periodicStandardGaussianPrior) ≤
      selectedIsolatedLikelihoodConstant * epsilon ^ 2 := by
  constructor
  · exact originalSelected_likelihood_eq_sheet_add_isolated hnonescape hne hepsilon
  · simpa [selectedIsolatedLikelihoodConstant] using
      (originalSelectedIsolatedLabelUnion_likelihood_rankTwo
        hnonescape hne hepsilon)

/-- The missing isolated `G_q` producer must concern these literal original
selected labels, not a substitute root-box atlas. -/
def originalSelectedIsolatedIndices
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) : Set ℕ :=
  {n | ∃ k : ℤ, nearLevelCanonicalAllocationLabel periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n = Sum.inr k}

/-- Exact unclosed interface for a genuine all-label `G_q` theorem: an
actual isolated-chart `G_q` charge `J` must be shown to be controlled by
the isolated-labelled physical likelihood with a constant independent of
noise. Under that additional statement, the all-label countable sum follows.
No such comparison is manufactured by the rank-two likelihood theorem. -/
theorem originalSelected_allLabelGq_of_isolatedComparison
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (J : originalSelectedIsolatedIndices hnonescape hne → ENNReal)
    (C : ENNReal)
    (hJ : (∑' i, J i) ≤ C * ENNReal.ofReal
      (∫ z in originalSelectedIsolatedLabelUnion hnonescape hne,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          periodicStandardGaussianPrior)) :
    (∑' i : originalSelectedSheetIndices hnonescape hne,
      periodicOriginalSelectedProjectedGqCharge q hnonescape hne epsilon i.1) +
      (∑' i, J i) ≤
    ENNReal.ofReal ((4 : ℝ) *
      ((1 + (108 : ℝ) ^ q + (54 : ℝ) ^ q + (162 : ℝ) ^ q) *
        Real.exp (1 / 2))) *
      ENNReal.ofReal
        (standardGaussianNormalizingConstant 2 * periodicEvidence epsilon) +
      C * ENNReal.ofReal
        (selectedIsolatedLikelihoodConstant * epsilon ^ 2) := by
  apply add_le_add
  · exact periodicOriginalSelectedProjectedGqCharge_allSheetLabels_le_evidence
      q hnonescape hne hepsilon
  · exact hJ.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (by simpa [selectedIsolatedLikelihoodConstant] using
        (originalSelectedIsolatedLabelUnion_likelihood_rankTwo
          hnonescape hne hepsilon))) C)

#print axioms originalSelected_mixedProjectedGq_and_isolatedLikelihood_le
#print axioms originalSelected_physicalLikelihood_partition_and_isolatedRate
#print axioms originalSelected_allLabelGq_of_isolatedComparison

end
end VPSP.N2PeriodicOriginalSelectedMixedChargeBridge20260927
