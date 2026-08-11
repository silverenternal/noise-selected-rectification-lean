import Research.NoiseSelectedRectification.P2NSRSIntrinsicGqBudget

/-!
# Per-stratum mass facts for the intrinsic NSR-S budget

This is the allocation-free measure layer between the literal geometric budget
and the countable-tail/physical-head consequences.  Its role is deliberately
small: it establishes only the finite mass and summable literal sequence that
are algebraic consequences of the one `G_q` integral.
-/

namespace VPSP.P2NSRSIntrinsicGqBudget

open MeasureTheory Set
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSClosedGridTaylor

noncomputable section

/-- The one global budget makes each literal stratum `G_q` measure finite.
This is derived from its actual integral, so later compact truncation does
not introduce a hidden finite-measure or tail hypothesis. -/
theorem isFiniteMeasure_closedGridIntrinsicGqStratumMeasure
    {d m : ℕ} {ι : Type*} [Countable ι]
    {q : ℕ} {data : NSRSFibreSkeleton d m ι} {hC2 : ContDiff ℝ 2 data.forward}
    {stratumDim : ι → ℕ}
    (hbudget : HasClosedGridIntrinsicGqBudget q data hC2 stratumDim) (alpha : ι) :
    IsFiniteMeasure (closedGridIntrinsicGqStratumMeasure q data hC2 stratumDim alpha) := by
  apply MeasureTheory.isFiniteMeasure_withDensity
  exact closedGridIntrinsicGqStratumMass_ne_top hbudget alpha

/-- The finite budget produces an honest summable real mass sequence.  A
later nonlinear coarea proof must map actual physical-cell contributions into
this sequence; it may not replace it by a second envelope. -/
theorem summable_closedGridIntrinsicGqStratumMass_toNNReal
    {d m : ℕ} {ι : Type*} [Countable ι]
    {q : ℕ} {data : NSRSFibreSkeleton d m ι} {hC2 : ContDiff ℝ 2 data.forward}
    {stratumDim : ι → ℕ}
    (hbudget : HasClosedGridIntrinsicGqBudget q data hC2 stratumDim) :
    Summable (fun alpha : ι =>
      (closedGridIntrinsicGqStratumMass q data hC2 stratumDim alpha).toNNReal) := by
  exact ENNReal.summable_toNNReal_of_tsum_ne_top hbudget

/-- The promoted pointwise field used by the budget is Borel.  This named
bridge prevents later integral arguments from replacing it by an unrelated
measurable majorant. -/
theorem measurable_closedGridIntrinsicGqBudgetIntegrand
    {d m : ℕ} {ι : Type*} [Countable ι]
    (q : ℕ) (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward) :
    Measurable (fun x =>
      ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hC2 x)) :=
  (measurable_closedGridDerivedIntrinsicGqIntegrand q data hC2).ennreal_ofReal

end

end VPSP.P2NSRSIntrinsicGqBudget

#print axioms VPSP.P2NSRSIntrinsicGqBudget.isFiniteMeasure_closedGridIntrinsicGqStratumMeasure
#print axioms VPSP.P2NSRSIntrinsicGqBudget.summable_closedGridIntrinsicGqStratumMass_toNNReal
#print axioms VPSP.P2NSRSIntrinsicGqBudget.measurable_closedGridIntrinsicGqBudgetIntegrand
