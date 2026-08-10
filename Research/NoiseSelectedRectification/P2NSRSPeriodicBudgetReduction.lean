import Research.NoiseSelectedRectification.P2NSRSIntrinsicGqBudget
import Research.NoiseSelectedRectification.P2NSRSWitnessC2Entry

/-!
# Exact periodic NSR-S budget reduction

The periodic mixed-codimension witness is the positive-instance gate for the
promoted NSR-S complexity.  This file does not pretend that the gate is closed:
the live closed-grid/Cramer integrand still needs explicit sheet and root
estimates.  It does prove the exact reduction that those estimates must close.

In particular, an isolated literal stratum is measured with project-normalized
zero-dimensional Hausdorff measure, not with an informal ``one point has
unit mass'' convention.  Hence its intrinsic mass is exactly the live `G_q`
value at that point.  Combining this identity with the sum-type fibre labels
shows that the full budget follows from precisely two finite quantities: the
sheet mass and the one actual integer-root series.  No chart enumeration,
auxiliary summable envelope, or posterior hypothesis is introduced.
-/

namespace VPSP.P2NSRSPeriodicBudgetReduction

open MeasureTheory Set
open scoped ENNReal BigOperators
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSClosedGridTaylor
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSIntrinsicGqBudget
open VPSP.P2NSRSPositiveWitnessOwnership

noncomputable section

/-- The intrinsic dimensions of the literal periodic fibre pieces: one for
the noncompact sheet and zero for each isolated point.  Compatibility with
the derivative rank is an N1 matter; this definition only fixes the measure
used by the N2 positive-instance calculation. -/
def periodicStratumDim : Sum Unit ℤ → ℕ
  | Sum.inl _ => 1
  | Sum.inr _ => 0

/-- The `C²` witness used by the promoted closed-grid route, stated with the
literal skeleton forward map so later budget formulae do not rely on
definitional reduction at call sites. -/
theorem periodicNSRSSkeleton_contDiff : ContDiff ℝ 2 periodicNSRSSkeleton.forward := by
  simpa [periodicNSRSSkeleton] using contDiff_periodicPlaneForward

/-- The actual promoted integrand evaluated at the `n`-th literal isolated
branch.  Naming it prevents the root-series gate from being replaced by the
older profile-level Gaussian coefficient. -/
def periodicIsolatedIntrinsicGqValue (q : ℕ) (n : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
    periodicNSRSSkeleton_contDiff (pairToPlane (periodicIsolatedPoint n)))

/-- Exact zero-dimensional Hausdorff evaluation of an isolated literal
stratum.  This is the bridge from the NSR-S budget definition to the true
integer-root series; it is not an external coarea assertion. -/
theorem periodic_isolated_stratumMass_eq_liveValue (q : ℕ) (n : ℤ) :
    closedGridIntrinsicGqStratumMass q periodicNSRSSkeleton
      periodicNSRSSkeleton_contDiff periodicStratumDim (Sum.inr n) =
      periodicIsolatedIntrinsicGqValue q n := by
  unfold closedGridIntrinsicGqStratumMass periodicStratumDim
    periodicIsolatedIntrinsicGqValue
  change ∫⁻ x in {pairToPlane (periodicIsolatedPoint n)}, _
      ∂ Measure.euclideanHausdorffMeasure 0 = _
  rw [Measure.euclideanHausdorffMeasure_zero, Measure.restrict_singleton]
  rw [Measure.hausdorffMeasure_zero_singleton]
  simp

/-- The literal sheet contribution of the same promoted complexity. -/
def periodicSheetIntrinsicGqMass (q : ℕ) : ℝ≥0∞ :=
  closedGridIntrinsicGqStratumMass q periodicNSRSSkeleton
    periodicNSRSSkeleton_contDiff periodicStratumDim (Sum.inl ())

/-- The complete periodic NSR-S budget is reduced to two concrete analytic
gates: one noncompact sheet Hausdorff integral and one exact integer-root
series.  Crucially, the root term is the live closed-grid/Cramer integrand,
not a legacy profile proxy. -/
theorem periodic_hasClosedGridIntrinsicGqBudget_of_sheet_and_roots
    (q : ℕ) (hsheet : periodicSheetIntrinsicGqMass q ≠ ∞)
    (hroots : (∑' n : ℤ, periodicIsolatedIntrinsicGqValue q n) ≠ ∞) :
    HasClosedGridIntrinsicGqBudget q periodicNSRSSkeleton
      periodicNSRSSkeleton_contDiff periodicStratumDim := by
  unfold HasClosedGridIntrinsicGqBudget
  let mass : Sum Unit ℤ → ℝ≥0∞ := fun alpha =>
    closedGridIntrinsicGqStratumMass q periodicNSRSSkeleton
      periodicNSRSSkeleton_contDiff periodicStratumDim alpha
  have hsum : HasSum mass
      ((∑' u : Unit, mass (Sum.inl u)) + ∑' n : ℤ, mass (Sum.inr n)) :=
    (ENNReal.summable.hasSum (f := fun u : Unit => mass (Sum.inl u))).sum
      (ENNReal.summable.hasSum (f := fun n : ℤ => mass (Sum.inr n)))
  rw [hsum.tsum_eq]
  apply ENNReal.add_ne_top.mpr
  constructor
  · simpa [mass, periodicSheetIntrinsicGqMass] using hsheet
  · have hrewrite : (∑' n : ℤ, mass (Sum.inr n)) =
        ∑' n : ℤ, periodicIsolatedIntrinsicGqValue q n := by
      apply tsum_congr
      intro n
      exact periodic_isolated_stratumMass_eq_liveValue q n
    rw [hrewrite]
    exact hroots

end

end VPSP.P2NSRSPeriodicBudgetReduction

#print axioms
  VPSP.P2NSRSPeriodicBudgetReduction.periodic_isolated_stratumMass_eq_liveValue
#print axioms
  VPSP.P2NSRSPeriodicBudgetReduction.periodic_hasClosedGridIntrinsicGqBudget_of_sheet_and_roots
