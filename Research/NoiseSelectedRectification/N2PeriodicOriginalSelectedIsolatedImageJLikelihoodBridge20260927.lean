import Research.NoiseSelectedRectification.N2PeriodicOriginalSelectedIsolatedUnweightedImageJ20260927

/-! The literal isolated chart image charge and the physical likelihood charge
use the same root multiplier, but different masses of the same owner cell.
At zero noise they agree. At positive noise the likelihood charge is at most
the unweighted charge. A reverse bound requires an explicit lower likelihood
bound on the owner cell; a quadratic likelihood upper bound supplies none. -/

namespace VPSP.N2PeriodicOriginalSelectedIsolatedImageJLikelihoodBridge20260927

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
open VPSP.N2PeriodicOriginalSelectedMixedChargeBridge20260927
open VPSP.N2PeriodicOriginalSelectedIsolatedRootWeightedCharge20260927
open VPSP.N2PeriodicOriginalSelectedIsolatedUnweightedImageJ20260927

noncomputable section

private def ownerCell
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (i : originalSelectedIsolatedIndices hnonescape hne) : Set Plane :=
  nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne i.1

/-- At zero noise the residual likelihood is one, so the two same-cell
charges coincide exactly. -/
theorem imageJ_eq_weighted_at_zero
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (i : originalSelectedIsolatedIndices hnonescape hne) :
    originalSelectedIsolatedRootGqImageJCharge q hnonescape hne i =
      originalSelectedIsolatedRootWeightedCharge q hnonescape hne 0 i := by
  have hmass :
      ENNReal.ofReal
        (∫ z in ownerCell hnonescape hne i,
          residualGaussianLikelihood periodicNSRSSkeleton 0 z ∂
            periodicStandardGaussianPrior) =
        periodicStandardGaussianPrior (ownerCell hnonescape hne i) := by
    letI : IsProbabilityMeasure periodicStandardGaussianPrior :=
      standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
    simp [ownerCell, residualGaussianLikelihood, Measure.real_def]
  unfold originalSelectedIsolatedRootGqImageJCharge
    originalSelectedIsolatedRootWeightedCharge
  simpa only [ownerCell] using
    congrArg (fun x : ENNReal =>
      ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
        periodicNSRSSkeleton_contDiff
        (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne i.1).2) * x)
      hmass.symm

/-- Positive-noise likelihood can only reduce the same-cell charge. -/
theorem weighted_le_imageJ
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (i : originalSelectedIsolatedIndices hnonescape hne)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    originalSelectedIsolatedRootWeightedCharge q hnonescape hne epsilon i ≤
      originalSelectedIsolatedRootGqImageJCharge q hnonescape hne i := by
  let μ : Measure Plane := periodicStandardGaussianPrior
  let C := ownerCell hnonescape hne i
  letI : IsProbabilityMeasure μ :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  have hmass : (∫ z in C,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂μ) ≤
      (μ C).toReal := by
    calc
      (∫ z in C, residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂μ) ≤
          ∫ z in C, (1 : ℝ) ∂μ := by
            apply integral_mono_of_nonneg
            · exact Filter.Eventually.of_forall fun z =>
                (residualGaussianLikelihood_nonneg_le_one
                  periodicNSRSSkeleton hepsilon z).1
            · exact integrable_const (1 : ℝ)
            · exact Filter.Eventually.of_forall fun z =>
                (residualGaussianLikelihood_nonneg_le_one
                  periodicNSRSSkeleton hepsilon z).2
      _ = (μ C).toReal := by simp [Measure.real_def]
  have hfinite : μ C ≠ ∞ := measure_ne_top μ C
  have hENN : ENNReal.ofReal (∫ z in C,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂μ) ≤ μ C := by
    rw [← ENNReal.ofReal_toReal hfinite]
    exact ENNReal.ofReal_le_ofReal hmass
  unfold originalSelectedIsolatedRootWeightedCharge
    originalSelectedIsolatedRootGqImageJCharge
  simpa only [C, μ, ownerCell] using
    (mul_le_mul_right hENN
      (ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
        periodicNSRSSkeleton_contDiff
        (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne i.1).2)))


/-- A reverse comparison requires an explicit lower likelihood-mass
estimate on the same owner cell. The factor `K` accounts for its decay. -/
theorem imageJ_le_mul_weighted_of_cell_mass_le
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (i : originalSelectedIsolatedIndices hnonescape hne)
    (epsilon : ℝ) (K : ENNReal)
    (hmass : periodicStandardGaussianPrior (ownerCell hnonescape hne i) ≤
      K * ENNReal.ofReal
        (∫ z in ownerCell hnonescape hne i,
          residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
            periodicStandardGaussianPrior)) :
    originalSelectedIsolatedRootGqImageJCharge q hnonescape hne i ≤
      K * originalSelectedIsolatedRootWeightedCharge q hnonescape hne epsilon i := by
  unfold originalSelectedIsolatedRootGqImageJCharge
    originalSelectedIsolatedRootWeightedCharge
  let g : ENNReal := ENNReal.ofReal
    (closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
      periodicNSRSSkeleton_contDiff
      (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne i.1).2)
  change g * periodicStandardGaussianPrior (ownerCell hnonescape hne i) ≤
    K * (g * ENNReal.ofReal
      (∫ z in ownerCell hnonescape hne i,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          periodicStandardGaussianPrior))
  calc
    _ ≤ g * (K * ENNReal.ofReal
        (∫ z in ownerCell hnonescape hne i,
          residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
            periodicStandardGaussianPrior)) := mul_le_mul_right hmass g
    _ = _ := by ac_rfl

end
end VPSP.N2PeriodicOriginalSelectedIsolatedImageJLikelihoodBridge20260927

#print axioms VPSP.N2PeriodicOriginalSelectedIsolatedImageJLikelihoodBridge20260927.imageJ_eq_weighted_at_zero
#print axioms VPSP.N2PeriodicOriginalSelectedIsolatedImageJLikelihoodBridge20260927.weighted_le_imageJ

#print axioms VPSP.N2PeriodicOriginalSelectedIsolatedImageJLikelihoodBridge20260927.imageJ_le_mul_weighted_of_cell_mass_le
