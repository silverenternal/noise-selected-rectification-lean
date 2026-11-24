import Research.NoiseSelectedRectification.N3PeriodicAlternativeAtlasCountableCOV20260927
import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionGaussianTail
import Research.NoiseSelectedRectification.N2PeriodicExplicitIsolatedInverseDensity20260927

/-! Source-side Gaussian-prior posterior accounting for the replacement atlas.
The exact physical prior and finite-noise likelihood are integrated in the
original pair coordinates. The sheet/root decomposition is countable and
disjoint. This makes no assertion about the original canonical allocation or
about an inverse-density formula in output coordinates. -/

namespace VPSP.N3PeriodicAlternativeAtlasGaussianPrior20260927

open Set MeasureTheory
open VPSP.N3PeriodicAlternativeAtlasCountableCOV20260927
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.N2PeriodicEquivariantAlternativeAtlas20260927
open VPSP.N2PeriodicExplicitIsolatedCOV20260927
open VPSP.N2PeriodicExplicitIsolatedInverseDensity20260927
open VPSP.N1PeriodicExplicitNonlinearSheetCOV20260927
open VPSP.N1PeriodicExplicitNonlinearSheetInverseDensity20260927
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSPositiveWitnessOwnership

noncomputable section

/-- The root-cell evidences form a genuinely summable family; this is stronger
than merely writing down a `tsum`. -/
theorem hasSum_alternativeRootEvidence
    {r : ℝ} (hr : r ≤ 1 / 4) (epsilon : ℝ) :
    HasSum (fun n : ℤ =>
      ∫ p in rootPairCell r n, periodicPosteriorDensity epsilon p ∂volume)
      (∫ p in ⋃ n : ℤ, rootPairCell r n,
        periodicPosteriorDensity epsilon p ∂volume) := by
  exact MeasureTheory.hasSum_integral_iUnion
    (fun n => (rootPairCell_isOpen r n).measurableSet)
    (rootPairCell_pairwise_disjoint hr)
    (integrable_periodicPosteriorDensity epsilon).integrableOn

theorem summable_alternativeRootEvidence
    {r : ℝ} (hr : r ≤ 1 / 4) (epsilon : ℝ) :
    Summable (fun n : ℤ =>
      ∫ p in rootPairCell r n, periodicPosteriorDensity epsilon p ∂volume) :=
  (hasSum_alternativeRootEvidence hr epsilon).summable

/-- Exact Gaussian-prior evidence in the replacement physical source atlas.
All three terms use the real `periodicPosteriorDensity`, which contains both
the Gaussian prior in `(s,h)` and the likelihood of the true periodic map. -/
theorem alternativeAtlas_gaussianPrior_evidence_decomposition
    {r : ℝ} (hr : r ≤ 1 / 4) (epsilon : ℝ) :
    ∫ p in pairAtlas r, periodicPosteriorDensity epsilon p ∂volume =
      (∫ p in sheetPairCell, periodicPosteriorDensity epsilon p ∂volume) +
        ∑' n : ℤ, ∫ p in rootPairCell r n,
          periodicPosteriorDensity epsilon p ∂volume := by
  exact pairAtlas_integral_decomposition hr
    (periodicPosteriorDensity epsilon)
    (integrable_periodicPosteriorDensity epsilon).integrableOn

/-- The same identity after normalization by the actual full evidence. -/
theorem alternativeAtlas_posteriorWeight_decomposition
    {r : ℝ} (hr : r ≤ 1 / 4) (epsilon : ℝ) :
    ∫ p in pairAtlas r, periodicPosteriorWeight epsilon p ∂volume =
      (∫ p in sheetPairCell, periodicPosteriorWeight epsilon p ∂volume) +
        ∑' n : ℤ, ∫ p in rootPairCell r n,
          periodicPosteriorWeight epsilon p ∂volume := by
  exact pairAtlas_integral_decomposition hr
    (periodicPosteriorWeight epsilon)
    (integrable_periodicPosteriorWeight epsilon).integrableOn

theorem hasSum_alternativeRootPosteriorMass
    {r : ℝ} (hr : r ≤ 1 / 4) (epsilon : ℝ) :
    HasSum (fun n : ℤ =>
      ∫ p in rootPairCell r n, periodicPosteriorWeight epsilon p ∂volume)
      (∫ p in ⋃ n : ℤ, rootPairCell r n,
        periodicPosteriorWeight epsilon p ∂volume) := by
  exact MeasureTheory.hasSum_integral_iUnion
    (fun n => (rootPairCell_isOpen r n).measurableSet)
    (rootPairCell_pairwise_disjoint hr)
    (integrable_periodicPosteriorWeight epsilon).integrableOn

/-- The replacement root cell has an exact inverse-density formula in the
`(physical tangent, actual second residual)` chart. The density includes the
true Gaussian prior and the full periodic likelihood. This chart is distinct
from the complete two-component physical forward map. -/
theorem alternativeRootCell_gaussianPrior_coordinate_COV
    {r : ℝ} (hr : r ≤ 1 / 4) (n : ℤ) (epsilon : ℝ) :
    (∫ w in isolatedCOVChart '' rootPairCell r n,
      isolatedCOVCoordinatePosteriorDensity epsilon w ∂volume) =
      ∫ p in rootPairCell r n,
        periodicPosteriorDensity epsilon p ∂volume := by
  have hsub : rootPairCell r n ⊆ isolatedCOVSource := by
    intro p hp
    have hbox := alternativeRootSource_subset_explicitIsolatedTube hr n hp
    change planeToPair (pairToPlane p) ∈ periodicIsolatedTube n at hbox
    rw [planeToPair_pairToPlane] at hbox
    exact hbox.2
  have hcov := isolatedCOV_integralOn_image_eq_explicit
    (rootPairCell r n) (rootPairCell_isOpen r n).measurableSet hsub
    (isolatedCOVCoordinatePosteriorDensity epsilon)
  rw [hcov]
  apply setIntegral_congr_fun (rootPairCell_isOpen r n).measurableSet
  intro p hp
  exact isolatedCOVCoordinatePosterior_pullback epsilon (hsub hp)

/-- Countably many real Gaussian-prior root-image integrals reassemble to
the physical source mass, with the inverse Jacobian handled on each cell. -/
theorem alternativeRootImages_gaussianPrior_countable_COV
    {r : ℝ} (hr : r ≤ 1 / 4) (epsilon : ℝ) :
    (∑' n : ℤ, ∫ w in isolatedCOVChart '' rootPairCell r n,
      isolatedCOVCoordinatePosteriorDensity epsilon w ∂volume) =
      ∫ p in ⋃ n : ℤ, rootPairCell r n,
        periodicPosteriorDensity epsilon p ∂volume := by
  have h := (hasSum_alternativeRootEvidence hr epsilon).tsum_eq
  rw [← h]
  congr 1
  funext n
  exact alternativeRootCell_gaussianPrior_coordinate_COV hr n epsilon

theorem alternativeSheet_gaussianPrior_coordinate_COV (epsilon : ℝ) :
    (∫ w in nonlinearSheetChart '' sheetPairCell,
      nonlinearSheetCoordinatePosteriorDensity epsilon w ∂volume) =
      ∫ p in sheetPairCell,
        periodicPosteriorDensity epsilon p ∂volume := by
  have hcov := nonlinearSheetChart_integralOn_image_eq_explicit
    sheetPairCell sheetPairCell_isOpen.measurableSet Set.Subset.rfl
    (nonlinearSheetCoordinatePosteriorDensity epsilon)
  rw [hcov]
  apply setIntegral_congr_fun sheetPairCell_isOpen.measurableSet
  intro p hp
  exact nonlinearSheetCoordinatePosterior_pullback epsilon hp

/-- A branchwise coordinate-image posterior identity for the replacement
atlas. The sheet and roots carry their own valid normal/tangent charts, so
the sum is tagged by construction rather than interpreted as one unlabelled
output-image integral. -/
theorem alternativeAtlas_gaussianPrior_tagged_coordinate_COV
    {r : ℝ} (hr : r ≤ 1 / 4) (epsilon : ℝ) :
    (∫ w in nonlinearSheetChart '' sheetPairCell,
      nonlinearSheetCoordinatePosteriorDensity epsilon w ∂volume) +
      (∑' n : ℤ, ∫ w in isolatedCOVChart '' rootPairCell r n,
        isolatedCOVCoordinatePosteriorDensity epsilon w ∂volume) =
      ∫ p in pairAtlas r, periodicPosteriorDensity epsilon p ∂volume := by
  rw [alternativeSheet_gaussianPrior_coordinate_COV epsilon,
    alternativeRootImages_gaussianPrior_countable_COV hr epsilon]
  rw [pairAtlas_integral_decomposition hr
    (periodicPosteriorDensity epsilon)
    (integrable_periodicPosteriorDensity epsilon).integrableOn,
    (hasSum_alternativeRootEvidence hr epsilon).tsum_eq]

#print axioms alternativeAtlas_gaussianPrior_evidence_decomposition
#print axioms alternativeAtlas_posteriorWeight_decomposition
#print axioms hasSum_alternativeRootEvidence
#print axioms hasSum_alternativeRootPosteriorMass
#print axioms alternativeAtlas_gaussianPrior_tagged_coordinate_COV

end
end VPSP.N3PeriodicAlternativeAtlasGaussianPrior20260927
