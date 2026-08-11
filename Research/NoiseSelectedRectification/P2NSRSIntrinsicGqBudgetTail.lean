import Research.NoiseSelectedRectification.P2NSRSIntrinsicGqBudgetMass

/-!
# Finite-head consequences of the intrinsic NSR-S budget

This module is intentionally allocation-free.  It converts the already
prepared finite mass and summability facts into a finite literal-stratum head
and its genuine countable complement tail.  The physical compact-head
refinement is kept in `P2NSRSIntrinsicGqBudgetHead`.
-/

namespace VPSP.P2NSRSIntrinsicGqBudget

open MeasureTheory Set
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSClosedGridTaylor

noncomputable section

/-- The stronger countable-complement form of the finite-head consequence.
The tail is the literal `tsum` over all stratum labels outside the head, not a
bound on a test finite remainder. -/
theorem exists_finset_closedGridIntrinsicGqStratumMass_tsum_compl_lt
    {d m : ℕ} {ι : Type*} [Countable ι]
    {q : ℕ} {data : NSRSFibreSkeleton d m ι} {hC2 : ContDiff ℝ 2 data.forward}
    {stratumDim : ι → ℕ}
    (hbudget : HasClosedGridIntrinsicGqBudget q data hC2 stratumDim)
    (eta : ℝ≥0∞) (heta : 0 < eta) :
    ∃ head : Finset ι,
      (∑' alpha : {alpha // alpha ∉ head},
        closedGridIntrinsicGqStratumMass q data hC2 stratumDim alpha) < eta := by
  exact ((tendsto_order.1 (ENNReal.tendsto_tsum_compl_atTop_zero hbudget)).2 _ heta).exists

end

end VPSP.P2NSRSIntrinsicGqBudget

#print axioms VPSP.P2NSRSIntrinsicGqBudget.exists_finset_closedGridIntrinsicGqStratumMass_tsum_compl_lt
