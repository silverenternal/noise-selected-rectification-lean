import Research.NoiseSelectedRectification.N2MassConservationFiniteHeadTail20260927
import Research.NoiseSelectedRectification.N3PeriodicSelectedCoefficientAssembly20260927

/-! A shorter periodic finite-head route from exact coefficient conservation.
It does not use the separately proved selected-tail estimate. -/

namespace VPSP.N3PeriodicMassConservationHead20260927

open Filter Topology MeasureTheory
open scoped BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P1PeriodicMixedCodimensionRescaledSheet
open VPSP.N2PeriodicSelectedPhysicalTailNSRSTransport20260927
open VPSP.N3PeriodicActualSelectedCellLikelihoodLimit20260927
open VPSP.N3PeriodicSelectedCoefficientAssembly20260927
open VPSP.N2MassConservationFiniteHeadTail20260927

noncomputable section

/-- One initial head of the *actual original selected cells* approximates
the full Gaussian-prior evidence at the normal scale. The proof only uses
full-evidence convergence, fixed-cell convergence, and exact coefficient
conservation; no selected-tail estimate enters this declaration. -/
theorem exists_eventual_periodic_fullEvidence_finiteSelectedHead_error_lt
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      dist
        ((∫ x : Plane,
            residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
              gaussianDensityPrior periodicNSRSSkeleton
                (standardGaussianNormalizingConstant 2)) / epsilon)
        (∑ n ∈ Finset.range N,
          (∫ x in nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
              periodicNSRSSkeleton_hasCleanStratumCompatibility
              periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
            residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
              gaussianDensityPrior periodicNSRSSkeleton
                (standardGaussianNormalizingConstant 2)) / epsilon) < δ := by
  let μ := gaussianDensityPrior periodicNSRSSkeleton
    (standardGaussianNormalizingConstant 2)
  let cell : ℕ → ℝ → ℝ := fun n epsilon =>
    (∫ x in nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂μ) / epsilon
  let full : ℝ → ℝ := fun epsilon =>
    (∫ x : Plane, residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂μ) /
      epsilon
  let charge := periodicSelectedPriorLimitCharge hnonescape hne
  let L := standardGaussianNormalizingConstant 2 *
    ∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume
  have hfull : Tendsto full (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    convert periodic_full_gaussianPrior_evidence_div_epsilon_tendsto using 1
    ext epsilon
    ring
  have hcell : ∀ n, Tendsto (cell n) (𝓝[>] (0 : ℝ)) (𝓝 (charge n)) := by
    intro n
    dsimp only [cell, charge, periodicSelectedPriorLimitCharge,
      periodicSelectedPairLimitCharge]
    exact periodic_actualSelectedCell_priorLikelihood_div_epsilon_tendsto
      hnonescape hne n
  have hcharge : HasSum charge L :=
    hasSum_periodicSelectedPriorLimitCharge_fullEvidence hnonescape hne
  simpa only [full, cell, μ] using
    (exists_eventual_finiteHead_dist_lt_of_mass_conservation
      (𝓝[>] (0 : ℝ)) cell full charge L hfull hcell hcharge hδ)

end
end VPSP.N3PeriodicMassConservationHead20260927

#print axioms VPSP.N3PeriodicMassConservationHead20260927.exists_eventual_periodic_fullEvidence_finiteSelectedHead_error_lt
