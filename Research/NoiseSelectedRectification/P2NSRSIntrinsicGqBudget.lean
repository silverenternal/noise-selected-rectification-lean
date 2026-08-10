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

/-- Reindex a literal fibre decomposition without changing its forward map or
target.  This is a geometric relabelling, not a new atlas construction. -/
def reindexedSkeleton
    {d m : ℕ} {ι κ : Type*} [Countable ι] [Countable κ]
    (data : NSRSFibreSkeleton d m ι) (e : κ ≃ ι) : NSRSFibreSkeleton d m κ where
  forward := data.forward
  target := data.target
  stratum := fun beta => data.stratum (e beta)
  stratum_measurable := fun beta => data.stratum_measurable (e beta)
  strata_pairwise_disjoint := by
    intro alpha beta hab
    exact data.strata_pairwise_disjoint (fun h => hab (e.injective h))
  fibre_eq_iUnion := by
    rw [data.fibre_eq_iUnion]
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨alpha, hx⟩
      obtain ⟨beta, rfl⟩ := e.surjective alpha
      exact ⟨beta, hx⟩
    · rintro ⟨beta, hx⟩
      exact ⟨e beta, hx⟩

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

/-- Every stratum mass is invariant under a literal bijective relabelling.
The equality is definitional after reducing the reindexed forward map, but it
is named here because it prevents a later proof from smuggling a chosen
enumeration into the claimed intrinsic quantity. -/
theorem closedGridIntrinsicGqStratumMass_reindex
    {d m : ℕ} {ι κ : Type*} [Countable ι] [Countable κ]
    (q : ℕ) (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (stratumDim : ι → ℕ) (e : κ ≃ ι) (beta : κ) :
    closedGridIntrinsicGqStratumMass q (reindexedSkeleton data e) hC2
      (fun beta => stratumDim (e beta)) beta =
      closedGridIntrinsicGqStratumMass q data hC2 stratumDim (e beta) := by
  rfl

/-- The one Hausdorff `G_q` budget is invariant under any bijective
relabelling of the literal strata.  Consequently it depends on the geometric
decomposition, not on an arbitrary countable code for its branches. -/
theorem hasClosedGridIntrinsicGqBudget_reindex_iff
    {d m : ℕ} {ι κ : Type*} [Countable ι] [Countable κ]
    (q : ℕ) (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (stratumDim : ι → ℕ) (e : κ ≃ ι) :
    HasClosedGridIntrinsicGqBudget q (reindexedSkeleton data e) hC2
      (fun beta => stratumDim (e beta)) ↔
      HasClosedGridIntrinsicGqBudget q data hC2 stratumDim := by
  unfold HasClosedGridIntrinsicGqBudget
  rw [show (fun beta : κ =>
      closedGridIntrinsicGqStratumMass q (reindexedSkeleton data e) hC2
        (fun beta => stratumDim (e beta)) beta) =
      fun beta => closedGridIntrinsicGqStratumMass q data hC2 stratumDim (e beta) by
        funext beta
        exact closedGridIntrinsicGqStratumMass_reindex q data hC2 stratumDim e beta]
  rw [e.tsum_eq]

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

/-- The single intrinsic budget supplies finite literal-stratum heads with an
arbitrarily small tail.  This is the exact finite-head consequence of the
budget: it controls every finite set disjoint from the selected head, without
choosing a chart cover or assigning a second summable cell weight.

It is deliberately stated at the literal stratum-mass level.  Passing this
estimate to the near-level physical allocation still requires the N1
Hausdorff/coarea bridge that bounds physical cell contributions by these
intrinsic masses. -/
set_option maxHeartbeats 800000 in
theorem exists_finset_closedGridIntrinsicGqStratumMass_tail_lt
    {d m : ℕ} {ι : Type*} [Countable ι]
    {q : ℕ} {data : NSRSFibreSkeleton d m ι} {hC2 : ContDiff ℝ 2 data.forward}
    {stratumDim : ι → ℕ}
    (hbudget : HasClosedGridIntrinsicGqBudget q data hC2 stratumDim)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ head : Finset ι, ∀ tail : Finset ι, Disjoint tail head →
      ↑(∑ alpha ∈ tail,
        (closedGridIntrinsicGqStratumMass q data hC2 stratumDim alpha).toNNReal) < eta := by
  classical
  let mass : ι → NNReal := fun alpha =>
    (closedGridIntrinsicGqStratumMass q data hC2 stratumDim alpha).toNNReal
  have hsum : Summable mass := by
    simpa only [mass] using
      (summable_closedGridIntrinsicGqStratumMass_toNNReal hbudget)
  obtain ⟨head, htail⟩ := (summable_iff_vanishing_norm.mp hsum) eta heta
  refine ⟨head, ?_⟩
  intro tail hdisjoint
  change ‖∑ alpha ∈ tail, mass alpha‖ < eta
  exact htail tail hdisjoint

/-- The stronger countable-complement form of the finite-head consequence.
The tail here is the literal `tsum` over all stratum labels outside the head,
not merely a bound on a test finite remainder.  It is the correct N2 input
once a future coarea theorem has transferred physical cell masses into the
same intrinsic stratum-mass sequence. -/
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
#print axioms VPSP.P2NSRSIntrinsicGqBudget.exists_finset_closedGridIntrinsicGqStratumMass_tail_lt
#print axioms VPSP.P2NSRSIntrinsicGqBudget.exists_finset_closedGridIntrinsicGqStratumMass_tsum_compl_lt
#print axioms VPSP.P2NSRSIntrinsicGqBudget.measurable_closedGridIntrinsicGqBudgetIntegrand
#print axioms VPSP.P2NSRSIntrinsicGqBudget.hasClosedGridIntrinsicGqBudget_reindex_iff
