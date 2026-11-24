import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionGaussianTail
import Research.NoiseSelectedRectification.P2NSRSPeriodicSheetHausdorffBudget

/-!
# Periodic physical-tail and intrinsic-budget boundary

The periodic witness has both a literal summable physical isolated-tube tail
and a finite live NSR-S intrinsic budget. This module records their checked
coexistence without identifying their coefficients: the former is produced by
explicit translation COV and a Gaussian-prior envelope, whereas the latter is
the closed-grid Hausdorff `G_q` budget.
-/

namespace VPSP.P2NSRSPeriodicPhysicalChargeBoundary

open MeasureTheory Set
open scoped BigOperators
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P2NSRSIntrinsicGqBudget
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicBudgetReduction
open VPSP.P2NSRSPeriodicSheetHausdorffBudget

noncomputable section

/-- A fully physical positive-instance tail: the actual countable union of
periodic isolated boxes has an `epsilon^2` mass estimate with the derived,
summable branch-position Gaussian coefficient. The same periodic NSR-S
skeleton simultaneously has the live closed-grid intrinsic budget. No
coefficient identification is asserted here. -/
theorem periodic_isolatedPhysicalTail_and_intrinsicBudget (q : ℕ) :
    Summable periodicIsolatedGaussianBudget ∧
    (∀ epsilon : ℝ, 0 < epsilon →
      (∫ x in (⋃ i : ℕ, periodicIsolatedTube (periodicIsolatedIndex i)),
        periodicPosteriorDensity epsilon x ∂volume) ≤
        (Real.exp (1 / 32 : ℝ) * ∑' i : ℕ, periodicIsolatedGaussianBudget i) *
          (4 * Real.pi * epsilon ^ 2)) ∧
    HasClosedGridIntrinsicGqBudget q periodicNSRSSkeleton
      periodicNSRSSkeleton_contDiff periodicStratumDim := by
  refine ⟨summable_periodicIsolatedGaussianBudget, ?_,
    periodic_hasClosedGridIntrinsicGqBudget q⟩
  intro epsilon hepsilon
  exact periodicPosteriorDensity_iUnion_isolatedTubes_mass_le hepsilon

end
end VPSP.P2NSRSPeriodicPhysicalChargeBoundary

#print axioms VPSP.P2NSRSPeriodicPhysicalChargeBoundary.periodic_isolatedPhysicalTail_and_intrinsicBudget
