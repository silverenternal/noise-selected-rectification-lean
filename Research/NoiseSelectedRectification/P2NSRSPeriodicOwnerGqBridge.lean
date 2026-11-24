import Research.NoiseSelectedRectification.P2NSRSPeriodicIsolatedExplicitOwnerTail
import Research.NoiseSelectedRectification.P2NSRSPeriodicRootEnvelope

/-!
# Periodic isolated-owner to live-`G_q` comparison

The physical isolated-owner tail and the intrinsic root budget use different
Gaussian exponents.  This file records their actual common comparison: the
live root `G_q` value is controlled by the physical owner coefficient.  It
does not reverse that comparison: the owner coefficient has the slower
`exp (-n^2 / 4)` decay, so it cannot uniformly be recovered from this
`exp (-n^2 / 2)` root envelope.
-/

namespace VPSP.P2NSRSPeriodicOwnerGqBridge

open scoped ENNReal
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P2NSRSClosedGridTaylor
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicBudgetReduction
open VPSP.P2NSRSPeriodicRootEnvelope

noncomputable section

/-- The actual physical Gaussian coefficient assigned to an isolated owner
dominates the integer Gaussian occurring in the live root `G_q` envelope.
The loss is exactly the weaker physical exponent `1/4` versus `1/2`. -/
theorem periodic_integerGaussian_le_explicitOwnerGaussianBudget (i : ℕ) :
    Real.exp (-((periodicIsolatedIndex i : ℝ) ^ 2) / 2) ≤
      periodicIsolatedGaussianBudget i := by
  unfold periodicIsolatedGaussianBudget
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (periodicIsolatedIndex i : ℝ)]

/-- The closed-grid intrinsic root charge is pointwise dominated by the
physical isolated-owner Gaussian coefficient, up to the explicit prefactor
coming from the live normal-Gram, Cramer, Taylor, and usable-radius fields.
This compares the genuine `periodicIsolatedIntrinsicGqValue`, not a profile
proxy. -/
theorem periodic_liveGq_le_explicitOwnerGaussianCoefficient (q : ℕ) (i : ℕ) :
    periodicIsolatedIntrinsicGqValue q (periodicIsolatedIndex i) ≤
      ENNReal.ofReal ((1 + (924 : ℝ) ^ q + (462 : ℝ) ^ q + (3234 : ℝ) ^ q) /
        Real.pi) * ENNReal.ofReal (periodicIsolatedGaussianBudget i) := by
  let C : ℝ := (1 + (924 : ℝ) ^ q + (462 : ℝ) ^ q + (3234 : ℝ) ^ q) / Real.pi
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hgaussian := periodic_integerGaussian_le_explicitOwnerGaussianBudget i
  have hscaled : C * Real.exp (-((periodicIsolatedIndex i : ℝ) ^ 2) / 2) ≤
      C * periodicIsolatedGaussianBudget i :=
    mul_le_mul_of_nonneg_left hgaussian hC
  change ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
    periodicNSRSSkeleton_contDiff
      (pairToPlane (periodicIsolatedPoint (periodicIsolatedIndex i)))) ≤ _
  calc
    ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
        periodicNSRSSkeleton_contDiff
          (pairToPlane (periodicIsolatedPoint (periodicIsolatedIndex i)))) ≤
        ENNReal.ofReal (C * Real.exp (-((periodicIsolatedIndex i : ℝ) ^ 2) / 2)) := by
      apply ENNReal.ofReal_le_ofReal
      simpa [C] using periodicIsolated_closedGridIntrinsicGq_le_gaussianEnvelope q
        (periodicIsolatedIndex i)
    _ ≤ ENNReal.ofReal (C * periodicIsolatedGaussianBudget i) :=
      ENNReal.ofReal_le_ofReal hscaled
    _ = ENNReal.ofReal C * ENNReal.ofReal (periodicIsolatedGaussianBudget i) := by
      rw [ENNReal.ofReal_mul hC]
    _ = _ := by rfl

end

end VPSP.P2NSRSPeriodicOwnerGqBridge

#print axioms
  VPSP.P2NSRSPeriodicOwnerGqBridge.periodic_integerGaussian_le_explicitOwnerGaussianBudget
#print axioms
  VPSP.P2NSRSPeriodicOwnerGqBridge.periodic_liveGq_le_explicitOwnerGaussianCoefficient
