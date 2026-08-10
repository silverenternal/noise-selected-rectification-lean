import Research.NoiseSelectedRectification.P2NSRSClosedGridTaylor

/-!
# Intrinsic closed-grid `G_q` budgets for NSR-S

The NSR-S global hypothesis is one geometric quantity, not a list of chart
weights.  This file records its exact finite-dimensional form before a
nonlinear area/coarea theorem transfers it to the canonical physical cells.

The measure on `stratum alpha` is the project-normalized Hausdorff measure in
the declared intrinsic dimension.  The condition below is deliberately a
property of the literal residual, its literal fibre decomposition, and the
closed-grid fields derived from `F`.  It is *not* stored in
`NSRSFibreSkeleton`, does not enumerate charts, and does not contain a
`Summable` or posterior-tail premise.  Since `C²` regularity alone does not
force Gaussian weighted inverse-Jacobian integrability on a noncompact fibre,
this condition must remain visible until a positive geometry class proves it.

The following theorem is the exact bookkeeping atom required after coarea:
finiteness of this one Hausdorff budget gives a summable real sequence of
literal stratum masses.  Any later allocation must derive its own cell bound
from these masses; it may not add a second envelope.
-/

namespace VPSP.P2NSRSIntrinsicGqBudget

open MeasureTheory Set
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSClosedGridTaylor

noncomputable section

/-- The exact contribution of one literal stratum to the promoted NSR-S
complexity.  `stratumDim` is intentionally an argument: compatibility of the
literal stratum dimension with the derivative kernel is an N1 theorem, not a
field silently added to the fibre skeleton. -/
def closedGridIntrinsicGqStratumMass
    {d m : ℕ} {ι : Type*} [Countable ι]
    (q : ℕ) (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (stratumDim : ι → ℕ) (alpha : ι) : ℝ≥0∞ :=
  ∫⁻ x in data.stratum alpha,
    ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hC2 x)
      ∂ Measure.euclideanHausdorffMeasure (stratumDim alpha)

/-- The single NSR-S global complexity condition.  Written as a `tsum`, it is
literally the countable sum of Hausdorff stratum integrals appearing in the
human proof.  No countable chart allocation, `Summable` majorant, or posterior
law is part of this predicate. -/
def HasClosedGridIntrinsicGqBudget
    {d m : ℕ} {ι : Type*} [Countable ι]
    (q : ℕ) (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (stratumDim : ι → ℕ) : Prop :=
  (∑' alpha : ι, closedGridIntrinsicGqStratumMass q data hC2 stratumDim alpha) ≠ ∞

/-- A finite global budget makes every literal stratum contribution finite.
This is a derived fact, not a separate finiteness assumption for each chart. -/
theorem closedGridIntrinsicGqStratumMass_ne_top
    {d m : ℕ} {ι : Type*} [Countable ι]
    {q : ℕ} {data : NSRSFibreSkeleton d m ι} {hC2 : ContDiff ℝ 2 data.forward}
    {stratumDim : ι → ℕ}
    (hbudget : HasClosedGridIntrinsicGqBudget q data hC2 stratumDim) (alpha : ι) :
    closedGridIntrinsicGqStratumMass q data hC2 stratumDim alpha ≠ ∞ := by
  exact ENNReal.ne_top_of_tsum_ne_top hbudget alpha

/-- The finite budget produces an honest summable real mass sequence.  This
is the only summability fact exposed by this node; a later nonlinear coarea
proof must map actual physical-cell contributions into this sequence. -/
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

#print axioms VPSP.P2NSRSIntrinsicGqBudget.closedGridIntrinsicGqStratumMass_ne_top
#print axioms VPSP.P2NSRSIntrinsicGqBudget.summable_closedGridIntrinsicGqStratumMass_toNNReal
#print axioms VPSP.P2NSRSIntrinsicGqBudget.measurable_closedGridIntrinsicGqBudgetIntegrand
