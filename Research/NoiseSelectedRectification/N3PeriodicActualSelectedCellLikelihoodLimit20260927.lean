import Research.NoiseSelectedRectification.N3PeriodicActualSelectedCellRescaledDCT20260927
import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionFullRescaledLaw

/-! Exact restricted physical rescaling and fixed-cell likelihood limit for
each actual periodic canonical selected cell. -/

namespace VPSP.N3PeriodicActualSelectedCellLikelihoodLimit20260927

open Set Filter Topology MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P1PeriodicMixedCodimensionRescaledSheet
open VPSP.P1PeriodicMixedCodimensionFullRescaledLaw
open VPSP.N3PeriodicActualSelectedCellRescaledDCT20260927
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.N2PeriodicSelectedSheetTailGeometry20260927
open VPSP.N2PeriodicSelectedPhysicalTailNSRSTransport20260927
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P1PeriodicMixedCodimensionRescaledSheet

noncomputable section

def periodicSelectedPairCell
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) : Set (ℝ × ℝ) :=
  pairToPlane ⁻¹' nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n

theorem measurableSet_periodicSelectedPairCell
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    MeasurableSet (periodicSelectedPairCell hnonescape hne n) :=
  (measurableSet_nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).preimage
    measurableEmbedding_pairToPlane.measurable

/-- Exact physical sheet COV with the moving indicator of the *same*
original selected cell. -/
theorem periodicSelectedPairCell_sheet_integral_eq_rescaled
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ z in periodicSheetTube ∩ periodicSelectedPairCell hnonescape hne n,
      periodicPosteriorDensity epsilon z ∂volume) =
      epsilon * ∫ p : ℝ × ℝ,
        periodicActualSelectedRescaledIntegrand hnonescape hne n epsilon p ∂volume := by
  classical
  let S := periodicSelectedPairCell hnonescape hne n
  let test : ℝ × ℝ → ℝ := fun p =>
    if pairToPlane (p.1, epsilon * p.2) ∈
      nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
    then 1 else 0
  have hS : MeasurableSet S := measurableSet_periodicSelectedPairCell hnonescape hne n
  have hcov := periodicSheetTube_rescaledObservable_integral_eq_epsilon_mul_rescaled
    hepsilon test
  calc
    (∫ z in periodicSheetTube ∩ S,
      periodicPosteriorDensity epsilon z ∂volume) =
        ∫ z in periodicSheetTube,
          S.indicator (periodicPosteriorDensity epsilon) z ∂volume := by
      rw [setIntegral_indicator hS]
    _ = ∫ z in periodicSheetTube,
          test (z.1, z.2 / epsilon) * periodicPosteriorDensity epsilon z ∂volume := by
      apply setIntegral_congr_fun measurableSet_periodicSheetTube
      intro z hz
      have heq : epsilon * (z.2 / epsilon) = z.2 := by
        field_simp [ne_of_gt hepsilon]
      simp [S, test, periodicSelectedPairCell, Set.indicator, heq]
    _ = epsilon * ∫ p : ℝ × ℝ,
        periodicSheetRescaledObservableDensity test epsilon p ∂volume := hcov
    _ = epsilon * ∫ p : ℝ × ℝ,
        periodicActualSelectedRescaledIntegrand hnonescape hne n epsilon p ∂volume := by
      congr 1
      apply integral_congr_ae
      filter_upwards with p
      by_cases hp : pairToPlane (p.1, epsilon * p.2) ∈
          nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
            periodicNSRSSkeleton_hasCleanStratumCompatibility
            periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
      · simp [test, periodicSheetRescaledObservableDensity,
          periodicActualSelectedRescaledIntegrand, hp]
      · simp [test, periodicSheetRescaledObservableDensity,
          periodicActualSelectedRescaledIntegrand, hp]

/-- The whole actual periodic selected cell has its exact physical
epsilon-normalized likelihood limit. The off-sheet part is controlled by
the independently proved whole-sheet-complement decay. -/
theorem periodicSelectedPairCell_likelihood_div_epsilon_tendsto
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    Tendsto (fun epsilon : ℝ =>
      (∫ z in periodicSelectedPairCell hnonescape hne n,
        periodicPosteriorDensity epsilon z ∂volume) / epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ,
        periodicActualSelectedZeroTraceIntegrand hnonescape hne n p ∂volume)) := by
  let S := periodicSelectedPairCell hnonescape hne n
  have hsheet : Tendsto (fun epsilon : ℝ =>
      (∫ z in periodicSheetTube ∩ S,
        periodicPosteriorDensity epsilon z ∂volume) / epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ,
        periodicActualSelectedZeroTraceIntegrand hnonescape hne n p ∂volume)) := by
    apply (tendsto_integral_periodic_actualSelected_rescaled hnonescape hne n).congr'
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    rw [periodicSelectedPairCell_sheet_integral_eq_rescaled hnonescape hne n hepsilon]
    exact (mul_div_cancel_left₀ _ (ne_of_gt hepsilon)).symm
  have houtside : Tendsto (fun epsilon : ℝ =>
      (∫ z in S \ periodicSheetTube,
        periodicPosteriorDensity epsilon z ∂volume) / epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hupper := periodicSheetTube_compl_mass_div_epsilon_tendsto_zero
    apply squeeze_zero' ?_ ?_ hupper
    · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
      exact div_nonneg (integral_nonneg fun z =>
        periodicPosteriorDensity_nonneg epsilon z) hepsilon.le
    · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
      have hmass :
          (∫ z in S \ periodicSheetTube,
            periodicPosteriorDensity epsilon z ∂volume) ≤
          ∫ z in periodicSheetTubeᶜ,
            periodicPosteriorDensity epsilon z ∂volume := by
        apply setIntegral_mono_set
          (integrable_periodicPosteriorDensity epsilon).integrableOn
        · exact Filter.Eventually.of_forall fun z =>
            periodicPosteriorDensity_nonneg epsilon z
        · exact Filter.Eventually.of_forall fun z hz => hz.2
      exact div_le_div_of_nonneg_right hmass hepsilon.le
  have hsum := hsheet.add houtside
  simpa only [add_zero] using hsum.congr' (by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    have hdecomp :
        (∫ z in S ∩ periodicSheetTube,
          periodicPosteriorDensity epsilon z ∂volume) +
        (∫ z in S \ periodicSheetTube,
          periodicPosteriorDensity epsilon z ∂volume) =
        ∫ z in S, periodicPosteriorDensity epsilon z ∂volume :=
      integral_inter_add_sdiff measurableSet_periodicSheetTube
        (integrable_periodicPosteriorDensity epsilon).integrableOn
    rw [Set.inter_comm] at hdecomp
    rw [← hdecomp, add_div])

/-- Exact finite-noise prior transport for one actual Euclidean canonical
selected cell, including the standard Gaussian normalizer. -/
theorem periodic_actualSelectedCell_priorLikelihood_eq_pairDensity
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (epsilon : ℝ) :
    (∫ x in nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
        gaussianDensityPrior periodicNSRSSkeleton
          (standardGaussianNormalizingConstant 2)) =
      standardGaussianNormalizingConstant 2 *
        ∫ z in periodicSelectedPairCell hnonescape hne n,
          periodicPosteriorDensity epsilon z ∂volume := by
  let C := nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  have hC : MeasurableSet C :=
    measurableSet_nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  let prior := standardGaussianDensityPriorCompatibility periodicNSRSSkeleton
  have hprior := prior.setIntegral_residualGaussianLikelihood_eq_gaussianWeighted_volume
    C hC epsilon
  change (∫ x in C, residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
      gaussianDensityPrior periodicNSRSSkeleton (standardGaussianNormalizingConstant 2)) = _
  rw [hprior]
  have hconstant : prior.normalizingConstant = standardGaussianNormalizingConstant 2 := rfl
  rw [hconstant]
  calc
    (∫ x in C,
      (standardGaussianNormalizingConstant 2 *
        periodicNSRSSkeleton.gaussianWeight x) *
          residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂volume) =
      ∫ x in C,
        standardGaussianNormalizingConstant 2 *
          (periodicNSRSSkeleton.gaussianWeight x *
            residualGaussianLikelihood periodicNSRSSkeleton epsilon x) ∂volume := by
      apply setIntegral_congr_fun hC
      intro x hx
      ring
    _ = standardGaussianNormalizingConstant 2 *
          ∫ x in C, periodicNSRSSkeleton.gaussianWeight x *
            residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂volume := by
      rw [integral_const_mul]
    _ = standardGaussianNormalizingConstant 2 *
          ∫ z in periodicSelectedPairCell hnonescape hne n,
            periodicPosteriorDensity epsilon z ∂volume := by
      rw [periodic_volumeKernel_setIntegral_pairToPlane C hC epsilon]
      rfl

/-- Fixed-cell likelihood limit for each original periodic canonical
selected Euclidean NSR-S cell under the literal Gaussian prior. The charge
is its actual zero-sheet trace against the nonconstant-Gram density. -/
theorem periodic_actualSelectedCell_priorLikelihood_div_epsilon_tendsto
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    Tendsto (fun epsilon : ℝ =>
      (∫ x in nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
          gaussianDensityPrior periodicNSRSSkeleton
            (standardGaussianNormalizingConstant 2)) / epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (standardGaussianNormalizingConstant 2 *
        ∫ p : ℝ × ℝ,
          periodicActualSelectedZeroTraceIntegrand hnonescape hne n p ∂volume)) := by
  have h := (periodicSelectedPairCell_likelihood_div_epsilon_tendsto
    hnonescape hne n).const_mul (standardGaussianNormalizingConstant 2)
  convert h using 1
  ext epsilon
  rw [periodic_actualSelectedCell_priorLikelihood_eq_pairDensity hnonescape hne n epsilon]
  ring

end
end VPSP.N3PeriodicActualSelectedCellLikelihoodLimit20260927

#print axioms VPSP.N3PeriodicActualSelectedCellLikelihoodLimit20260927.periodicSelectedPairCell_sheet_integral_eq_rescaled
#print axioms VPSP.N3PeriodicActualSelectedCellLikelihoodLimit20260927.periodicSelectedPairCell_likelihood_div_epsilon_tendsto
#print axioms VPSP.N3PeriodicActualSelectedCellLikelihoodLimit20260927.periodic_actualSelectedCell_priorLikelihood_eq_pairDensity
#print axioms VPSP.N3PeriodicActualSelectedCellLikelihoodLimit20260927.periodic_actualSelectedCell_priorLikelihood_div_epsilon_tendsto
