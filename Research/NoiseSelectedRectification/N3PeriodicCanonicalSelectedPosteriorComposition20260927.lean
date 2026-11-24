import Research.NoiseSelectedRectification.N3PeriodicSelectedComplementLimit20260927
import Research.NoiseSelectedRectification.N2PeriodicOriginalSelectedIsolatedPosteriorRate20260927
import Research.NoiseSelectedRectification.N2PeriodicOriginalSelectedLabelPartition20260927

/-! Composition of the original periodic selected allocation under the actual
full-evidence posterior, conditional on canonical near-level nonescape. -/

namespace VPSP.N3PeriodicCanonicalSelectedPosteriorComposition20260927

open Set Filter Topology MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPromotedComplementTail
open VPSP.N2PeriodicExplicitRarePosteriorRate20260927
open VPSP.N2PeriodicExplicitFullEvidenceSecondOrder20260927
open VPSP.N2PeriodicOriginalSelectedIsolatedPosteriorRate20260927
open VPSP.N2PeriodicOriginalSelectedIsolatedLabelCharge20260927
open VPSP.N2PeriodicOriginalSelectedLabelPartition20260927
open VPSP.N3PeriodicSelectedComplementLimit20260927
open VPSP.P1PeriodicMixedCodimensionRescaledSheet

noncomputable section

def originalSelectedSheetPosteriorMass
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (epsilon : ℝ) : ℝ :=
  (explicitGaussianPosterior epsilon
    (originalSelectedSheetLabelUnion hnonescape hne)).toReal

def originalSelectedComplementPosteriorMass
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (epsilon : ℝ) : ℝ :=
  (explicitGaussianPosterior epsilon
    (nearLevelCanonicalAllocatedRegion periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne)ᶜ).toReal

/-- The original sheet labels, isolated labels, and unselected complement
partition the true posterior at every positive noise level. -/
theorem originalSelected_posterior_threeWay_exact
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    originalSelectedSheetPosteriorMass hnonescape hne epsilon +
      originalSelectedIsolatedPosteriorMass hnonescape hne epsilon +
      originalSelectedComplementPosteriorMass hnonescape hne epsilon = 1 := by
  let μ := gaussianDensityPrior periodicNSRSSkeleton
    (standardGaussianNormalizingConstant 2)
  let f := residualGaussianLikelihood periodicNSRSSkeleton epsilon
  let A := nearLevelCanonicalAllocatedRegion periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
  let S := originalSelectedSheetLabelUnion hnonescape hne
  let I := originalSelectedIsolatedLabelUnion hnonescape hne
  let E := explicitFullGaussianEvidence epsilon
  letI : IsProbabilityMeasure μ :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  have hf : Integrable f μ := by
    change Integrable (residualGaussianLikelihood periodicNSRSSkeleton epsilon) μ
    rw [VPSP.P2NSRSPromotedComplementTail.residualGaussianLikelihood_eq_energyGapLikelihood]
    exact VPSP.P1EnergyGapPosteriorTail.integrable_energyGapLikelihood μ
      (measurable_residualEnergy periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility)
      (residualEnergy_nonneg periodicNSRSSkeleton) hepsilon
  have hA : MeasurableSet A := measurableSet_nearLevelCanonicalAllocatedRegion
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
  have hsplit : (∫ z : Plane, f z ∂μ) =
      (∫ z in S, f z ∂μ) + (∫ z in I, f z ∂μ) +
        (∫ z in Aᶜ, f z ∂μ) := by
    have hbase := (integral_add_compl hA hf).symm
    change (∫ z : Plane, f z ∂μ) =
      (∫ z in A, f z ∂μ) + (∫ z in Aᶜ, f z ∂μ) at hbase
    rw [originalSelected_likelihood_eq_sheet_add_isolated hnonescape hne hepsilon]
      at hbase
    exact hbase
  have hE : 0 < E := explicitFullGaussianEvidence_pos epsilon
  have hfull : (∫ z : Plane, f z ∂μ) = E := by
    unfold E explicitFullGaussianEvidence f μ
    rw [VPSP.P2NSRSPromotedComplementTail.residualGaussianLikelihood_eq_energyGapLikelihood]
  have hs := explicitGaussianPosterior_eventMass_eq_ratio hepsilon S
    (measurableSet_originalSelectedSheetLabelUnion hnonescape hne)
  have hi := originalSelectedIsolatedPosteriorMass_eq_fullEvidenceRatio
    hnonescape hne hepsilon
  have hc := explicitGaussianPosterior_eventMass_eq_ratio hepsilon Aᶜ hA.compl
  change originalSelectedSheetPosteriorMass hnonescape hne epsilon =
      (∫ z in S, f z ∂μ) / E at hs
  change originalSelectedIsolatedPosteriorMass hnonescape hne epsilon =
      (∫ z in I, f z ∂μ) / E at hi
  change originalSelectedComplementPosteriorMass hnonescape hne epsilon =
      (∫ z in Aᶜ, f z ∂μ) / E at hc
  rw [hs, hi, hc, ← add_div, ← add_div, ← hsplit, hfull]
  exact div_self hE.ne'

theorem tendsto_originalSelectedIsolatedPosteriorMass_zero
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Tendsto (originalSelectedIsolatedPosteriorMass hnonescape hne)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hnonneg : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ originalSelectedIsolatedPosteriorMass hnonescape hne epsilon :=
    Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg
  have hupper : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      originalSelectedIsolatedPosteriorMass hnonescape hne epsilon ≤
        selectedIsolatedPosteriorRateConstant * epsilon := by
    have hsmall : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        epsilon < 1 / 2 :=
      (show ∀ᶠ epsilon : ℝ in 𝓝 (0 : ℝ), epsilon < 1 / 2 from
        Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)).filter_mono
          nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,
      hsmall] with epsilon hpos hsmallε
    exact originalSelectedIsolatedPosteriorMass_le_linear hnonescape hne
      hpos hsmallε.le
  have hlimit : Tendsto (fun epsilon : ℝ =>
      selectedIsolatedPosteriorRateConstant * epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hid : Tendsto (fun epsilon : ℝ => epsilon)
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hid.const_mul selectedIsolatedPosteriorRateConstant
  exact squeeze_zero' hnonneg hupper hlimit

theorem tendsto_originalSelectedComplementPosteriorMass_zero
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Tendsto (originalSelectedComplementPosteriorMass hnonescape hne)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hsource := tendsto_periodicSelectedComplementPosteriorWeight_zero
    hnonescape hne
  apply hsource.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon hpos
  have hratio := explicitGaussianPosterior_eventMass_eq_ratio hpos
    (nearLevelCanonicalAllocatedRegion periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne)ᶜ
    (measurableSet_nearLevelCanonicalAllocatedRegion periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne).compl
  change originalSelectedComplementPosteriorMass hnonescape hne epsilon = _ at hratio
  rw [hratio]
  unfold VPSP.P1EnergyGapPosteriorTail.energyGapPosteriorRegionWeight
    VPSP.P1EnergyGapPosteriorTail.energyGapEvidence explicitFullGaussianEvidence
  rw [residualGaussianLikelihood_eq_energyGapLikelihood]

/-- Under the explicit nonescape premise, the actual full posterior puts
asymptotically all its mass on the sheet-labelled cells of the original
canonical selected allocation. -/
theorem tendsto_originalSelectedSheetPosteriorMass_one
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Tendsto (originalSelectedSheetPosteriorMass hnonescape hne)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hi := tendsto_originalSelectedIsolatedPosteriorMass_zero hnonescape hne
  have hc := tendsto_originalSelectedComplementPosteriorMass_zero hnonescape hne
  have hlim : Tendsto (fun epsilon : ℝ =>
      1 - originalSelectedIsolatedPosteriorMass hnonescape hne epsilon -
        originalSelectedComplementPosteriorMass hnonescape hne epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 : ℝ) - 0 - 0)) :=
    ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 1)).sub hi).sub hc
  have heq : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      originalSelectedSheetPosteriorMass hnonescape hne epsilon =
        1 - originalSelectedIsolatedPosteriorMass hnonescape hne epsilon -
          originalSelectedComplementPosteriorMass hnonescape hne epsilon := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hpos
    have h := originalSelected_posterior_threeWay_exact hnonescape hne hpos
    linarith
  have htarget : Tendsto (originalSelectedSheetPosteriorMass hnonescape hne)
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 : ℝ) - 0 - 0)) := by
    apply hlim.congr'
    filter_upwards [heq] with epsilon hε
    exact hε.symm
  simpa using htarget

/-- Finite-noise version: only the original selected complement and the
rank-two isolated labels can remove posterior mass from sheet labels. -/
theorem originalSelected_sheetPosterior_defect_le
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hsmall : epsilon ≤ 1 / 2) :
    1 - originalSelectedSheetPosteriorMass hnonescape hne epsilon ≤
      selectedIsolatedPosteriorRateConstant * epsilon +
        originalSelectedComplementPosteriorMass hnonescape hne epsilon := by
  have hpartition := originalSelected_posterior_threeWay_exact
    hnonescape hne hepsilon
  have hiso := originalSelectedIsolatedPosteriorMass_le_linear
    hnonescape hne hepsilon hsmall
  linarith

end
end VPSP.N3PeriodicCanonicalSelectedPosteriorComposition20260927

#print axioms VPSP.N3PeriodicCanonicalSelectedPosteriorComposition20260927.originalSelected_posterior_threeWay_exact
#print axioms VPSP.N3PeriodicCanonicalSelectedPosteriorComposition20260927.tendsto_originalSelectedSheetPosteriorMass_one
#print axioms VPSP.N3PeriodicCanonicalSelectedPosteriorComposition20260927.originalSelected_sheetPosterior_defect_le
