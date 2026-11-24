import Research.NoiseSelectedRectification.N2PeriodicOriginalSelectedMixedChargeBridge20260927
import Research.NoiseSelectedRectification.N2PeriodicExplicitIsolatedInverseDensity20260927

/-! The original selected allocation admits an exact sheet/isolated physical
likelihood split. The isolated part also has an exact image-density formula
through a single explicit nonlinear chart; its order-two bound and posterior
rare rate therefore concern the very same original selected region. -/

namespace VPSP.N2PeriodicOriginalSelectedExplicitIsolatedTwoScaleBridge20260927

open Set MeasureTheory
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.N2PeriodicSheetCanonicalIncidenceCharge20260927
open VPSP.N2PeriodicFullCanonicalOwnerIncidenceSplit20260927
open VPSP.N2PeriodicOriginalSelectedLabelPartition20260927
open VPSP.N2PeriodicOriginalSelectedIsolatedLabelCharge20260927
open VPSP.N2PeriodicOriginalSelectedIsolatedPosteriorRate20260927
open VPSP.N2PeriodicExplicitIsolatedOriginalAllocationCOVBridge20260927
open VPSP.N2PeriodicExplicitIsolatedInverseDensity20260927
open VPSP.N2PeriodicExplicitIsolatedCOV20260927
open VPSP.N2PeriodicOriginalSelectedMixedChargeBridge20260927
open VPSP.N2PeriodicOriginalSelectedAllSheetGqSourceCharge20260927
open VPSP.N2PeriodicOriginalSelectedGqSourceMassReverse20260927

noncomputable section

/-- Exact image formula for the isolated part of the *original* selected
likelihood. The explicit chart is used only as a change of variables; it
does not replace the selected physical allocation. -/
theorem originalSelected_isolatedLikelihood_eq_explicitImage
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (epsilon : ℝ) :
    (∫ z in originalSelectedIsolatedLabelUnion hnonescape hne,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
        periodicStandardGaussianPrior) =
      standardGaussianNormalizingConstant 2 *
        ∫ w in isolatedCOVChart '' originalSelectedIsolatedPairSet hnonescape hne,
          isolatedCOVCoordinatePosteriorDensity epsilon w := by
  have hregion := measurableSet_originalSelectedIsolatedLabelUnion hnonescape hne
  rw [periodic_gaussianPrior_setIntegral_eq_pairDensity _ hregion epsilon]
  simpa only [originalSelectedIsolatedPairSet] using
    congrArg (fun x : ℝ => standardGaussianNormalizingConstant 2 * x)
      (originalSelectedIsolatedPairSet_posterior_integral_eq_explicitImage
        hnonescape hne epsilon)

/-- The rank-two selected image contribution has the physical order-two
budget with the exact Gaussian normalizer left visible. -/
theorem originalSelected_isolatedExplicitImage_le_quadratic
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    standardGaussianNormalizingConstant 2 *
      (∫ w in isolatedCOVChart '' originalSelectedIsolatedPairSet hnonescape hne,
        isolatedCOVCoordinatePosteriorDensity epsilon w) ≤
      selectedIsolatedLikelihoodConstant * epsilon ^ 2 := by
  rw [← originalSelected_isolatedLikelihood_eq_explicitImage hnonescape hne epsilon]
  simpa [selectedIsolatedLikelihoodConstant] using
    (originalSelectedIsolatedLabelUnion_likelihood_rankTwo hnonescape hne hepsilon)

/-- All sheet-labelled projected `G_q` charges and the actual original
isolated-label **explicit image likelihood** share a single finite-noise
budget. The image term is a likelihood density, not intrinsic isolated Gq. -/
theorem originalSelected_sheetGq_plus_explicitIsolatedImage_le
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∑' i : originalSelectedSheetIndices hnonescape hne,
      periodicOriginalSelectedProjectedGqCharge q hnonescape hne epsilon i.1) +
      ENNReal.ofReal
        (standardGaussianNormalizingConstant 2 *
          ∫ w in isolatedCOVChart '' originalSelectedIsolatedPairSet hnonescape hne,
            isolatedCOVCoordinatePosteriorDensity epsilon w) ≤
    ENNReal.ofReal ((4 : ℝ) *
      ((1 + (108 : ℝ) ^ q + (54 : ℝ) ^ q + (162 : ℝ) ^ q) *
        Real.exp (1 / 2))) *
      ENNReal.ofReal
        (standardGaussianNormalizingConstant 2 * periodicEvidence epsilon) +
      ENNReal.ofReal (selectedIsolatedLikelihoodConstant * epsilon ^ 2) := by
  rw [← originalSelected_isolatedLikelihood_eq_explicitImage hnonescape hne epsilon]
  exact originalSelected_mixedProjectedGq_and_isolatedLikelihood_le
    q hnonescape hne hepsilon

/-- A genuine two-order physical likelihood estimate on the original
selected region: the sheet-labelled physical part is retained exactly,
and the isolated-labelled image part is bounded at order two. -/
theorem originalSelected_physicalLikelihood_le_sheet_plus_quadratic
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ z in nearLevelCanonicalAllocatedRegion periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          periodicStandardGaussianPrior) ≤
      (∫ z in originalSelectedSheetLabelUnion hnonescape hne,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          periodicStandardGaussianPrior) +
      selectedIsolatedLikelihoodConstant * epsilon ^ 2 := by
  rw [originalSelected_likelihood_eq_sheet_add_isolated hnonescape hne hepsilon]
  exact add_le_add_right
    (by simpa [selectedIsolatedLikelihoodConstant] using
      (originalSelectedIsolatedLabelUnion_likelihood_rankTwo
        hnonescape hne hepsilon)) _

/-- Exact original-selected physical decomposition with an explicit
isolated image term and its full-posterior rare-event bound. The latter is
conditional only on the already explicit canonical nonescape input needed
to define these original selected cells. -/
theorem originalSelected_explicitTwoScale_and_rarePosterior
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hsmall : epsilon ≤ 1 / 2) :
    (∫ z in nearLevelCanonicalAllocatedRegion periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          periodicStandardGaussianPrior) =
      (∫ z in originalSelectedSheetLabelUnion hnonescape hne,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          periodicStandardGaussianPrior) +
      standardGaussianNormalizingConstant 2 *
        (∫ w in isolatedCOVChart '' originalSelectedIsolatedPairSet hnonescape hne,
          isolatedCOVCoordinatePosteriorDensity epsilon w) ∧
    standardGaussianNormalizingConstant 2 *
      (∫ w in isolatedCOVChart '' originalSelectedIsolatedPairSet hnonescape hne,
        isolatedCOVCoordinatePosteriorDensity epsilon w) ≤
      selectedIsolatedLikelihoodConstant * epsilon ^ 2 ∧
    originalSelectedIsolatedPosteriorMass hnonescape hne epsilon ≤
      selectedIsolatedPosteriorRateConstant * epsilon := by
  refine ⟨?_, originalSelected_isolatedExplicitImage_le_quadratic
    hnonescape hne hepsilon,
    originalSelectedIsolatedPosteriorMass_le_linear
      hnonescape hne hepsilon hsmall⟩
  rw [originalSelected_likelihood_eq_sheet_add_isolated hnonescape hne hepsilon,
    originalSelected_isolatedLikelihood_eq_explicitImage hnonescape hne epsilon]

#print axioms originalSelected_isolatedLikelihood_eq_explicitImage
#print axioms originalSelected_isolatedExplicitImage_le_quadratic
#print axioms originalSelected_sheetGq_plus_explicitIsolatedImage_le
#print axioms originalSelected_physicalLikelihood_le_sheet_plus_quadratic
#print axioms originalSelected_explicitTwoScale_and_rarePosterior

end
end VPSP.N2PeriodicOriginalSelectedExplicitIsolatedTwoScaleBridge20260927
