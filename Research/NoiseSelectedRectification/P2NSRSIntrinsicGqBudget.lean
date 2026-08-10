import Research.NoiseSelectedRectification.P2NSRSClosedGridTaylor
import Research.NoiseSelectedRectification.P2NSRSNearLevelPhysicalAllocation
import Mathlib.MeasureTheory.Measure.Tight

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

/-- The literal finite measure whose total mass is one stratum contribution
to the single intrinsic `G_q` budget.  It is introduced only to use the
ordinary tightness theorem on Euclidean space; it carries no chart index,
allocation, or additional envelope. -/
def closedGridIntrinsicGqStratumMeasure
    {d m : ℕ} {ι : Type*} [Countable ι]
    (q : ℕ) (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (stratumDim : ι → ℕ) (alpha : ι) : Measure (NSRSAmbient d) :=
  (Measure.euclideanHausdorffMeasure (stratumDim alpha)).restrict (data.stratum alpha) |>.withDensity
    (fun x => ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hC2 x))

/-- The measure just defined has exactly the literal stratum mass as total
mass.  This closes the measure-theoretic typing bridge before compact
truncation; it is a definitional `withDensity` calculation, not a new
integrability premise. -/
theorem closedGridIntrinsicGqStratumMeasure_univ
    {d m : ℕ} {ι : Type*} [Countable ι]
    (q : ℕ) (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (stratumDim : ι → ℕ) (alpha : ι) :
    closedGridIntrinsicGqStratumMeasure q data hC2 stratumDim alpha Set.univ =
      closedGridIntrinsicGqStratumMass q data hC2 stratumDim alpha := by
  unfold closedGridIntrinsicGqStratumMeasure closedGridIntrinsicGqStratumMass
  rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rfl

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

/-- The one global budget makes each literal stratum `G_q` measure finite.
This is derived from its actual integral, so compact truncation below does
not introduce a hidden finite-measure or tail hypothesis. -/
theorem isFiniteMeasure_closedGridIntrinsicGqStratumMeasure
    {d m : ℕ} {ι : Type*} [Countable ι]
    {q : ℕ} {data : NSRSFibreSkeleton d m ι} {hC2 : ContDiff ℝ 2 data.forward}
    {stratumDim : ι → ℕ}
    (hbudget : HasClosedGridIntrinsicGqBudget q data hC2 stratumDim) (alpha : ι) :
    IsFiniteMeasure (closedGridIntrinsicGqStratumMeasure q data hC2 stratumDim alpha) := by
  apply MeasureTheory.isFiniteMeasure_withDensity
  rw [← closedGridIntrinsicGqStratumMeasure_univ q data hC2 stratumDim alpha]
  exact closedGridIntrinsicGqStratumMass_ne_top hbudget alpha

/-- Every literal stratum contribution of the one intrinsic budget admits an
*inner* compact truncation with arbitrarily small remaining `G_q` mass.

The subset conclusion is essential: ordinary tightness would only produce a
compact ambient set, which need not lie in a merely measurable stratum and
therefore cannot be sent to the zero-fibre source-cover theorem.  Here finite
Euclidean Radon inner regularity is applied directly to the original literal
stratum.  No compactness claim is made for the disjoint Borel allocation
cells themselves. -/
theorem exists_compact_subset_stratum_closedGridIntrinsicGqMeasure_sdiff_lt
    {d m : ℕ} {ι : Type*} [Countable ι]
    {q : ℕ} {data : NSRSFibreSkeleton d m ι} {hC2 : ContDiff ℝ 2 data.forward}
    {stratumDim : ι → ℕ}
    (hbudget : HasClosedGridIntrinsicGqBudget q data hC2 stratumDim)
    (alpha : ι) (eta : ℝ≥0∞) (heta : 0 < eta) :
    ∃ K : Set (NSRSAmbient d), K ⊆ data.stratum alpha ∧ IsCompact K ∧
      closedGridIntrinsicGqStratumMeasure q data hC2 stratumDim alpha
        (data.stratum alpha \ K) < eta := by
  letI : IsFiniteMeasure (closedGridIntrinsicGqStratumMeasure q data hC2 stratumDim alpha) :=
    isFiniteMeasure_closedGridIntrinsicGqStratumMeasure hbudget alpha
  exact (data.stratum_measurable alpha).exists_isCompact_sdiff_lt
    (measure_ne_top _ _) heta.ne'

/-- Each literal stratum is contained in the exact zero fibre.  This follows
from the declared fibre decomposition and is recorded separately so the N2
compact-head construction never has to recover it from an allocated Borel
cell. -/
theorem stratum_subset_zeroFibre
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (alpha : ι) :
    data.stratum alpha ⊆ data.zeroFibre := by
  rw [data.zeroFibre_eq_iUnion]
  exact Set.subset_iUnion (fun beta => data.stratum beta) alpha

/-- A finite intrinsic-budget stratum has a compact core lying in the literal
stratum, with arbitrarily small leftover budget mass; that core is covered by
finitely many pre-existing canonical open sources.  This is the exact N2
compact-head bridge.  It does not claim that the countable disjoint Borel
allocation is open, nor does it add a chartwise summable sequence. -/
theorem exists_compact_stratum_core_and_finset_canonical_source_head
    {d m : ℕ} {ι : Type*} [Countable ι]
    {q : ℕ} {data : NSRSFibreSkeleton d m ι} {hC2 : ContDiff ℝ 2 data.forward}
    {stratumDim : ι → ℕ}
    (hbudget : HasClosedGridIntrinsicGqBudget q data hC2 stratumDim)
    (hclean : VPSP.P2NSRSCleanStratumCompatibility.HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (alpha : ι) (eta : ℝ≥0∞) (heta : 0 < eta) :
    ∃ (K : Set (NSRSAmbient d))
      (head : Finset (VPSP.P2NSRSNearLevelPhysicalAllocation.CanonicalSourceIndex data)),
      K ⊆ data.stratum alpha ∧ IsCompact K ∧
      closedGridIntrinsicGqStratumMeasure q data hC2 stratumDim alpha
        (data.stratum alpha \ K) < eta ∧
      K ⊆ VPSP.P2NSRSNearLevelPhysicalAllocation.canonicalSourceHeadRegion data hclean howner head := by
  obtain ⟨K, hKstratum, hKcompact, hKtail⟩ :=
    exists_compact_subset_stratum_closedGridIntrinsicGqMeasure_sdiff_lt
      hbudget alpha eta heta
  obtain ⟨head, hKhead⟩ :=
    VPSP.P2NSRSNearLevelPhysicalAllocation.exists_finset_canonicalSourceOfIndex_cover_compact_zeroFibre
      data hclean howner K hKcompact
      (hKstratum.trans (stratum_subset_zeroFibre data alpha))
  exact ⟨K, head, hKstratum, hKcompact, hKtail, hKhead⟩

/-- A prescribed finite literal-stratum head admits one finite canonical
open-source head covering compact `G_q` cores of all of its strata.  The
common head is the finite union of the existing per-stratum heads, while the
tail charge remains the original one-budget stratum remainder.  This is a
finite aggregation only; it does not enumerate or alter the countable
near-level Borel allocation. -/
theorem exists_finite_stratum_cores_and_common_canonical_source_head
    {d m : ℕ} {ι : Type*} [Countable ι]
    {q : ℕ} {data : NSRSFibreSkeleton d m ι} {hC2 : ContDiff ℝ 2 data.forward}
    {stratumDim : ι → ℕ}
    (hbudget : HasClosedGridIntrinsicGqBudget q data hC2 stratumDim)
    (hclean : VPSP.P2NSRSCleanStratumCompatibility.HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (stratumHead : Finset ι) (eta : ℝ≥0∞) (heta : 0 < eta) :
    ∃ (K : ι → Set (NSRSAmbient d))
      (sourceHead : Finset (VPSP.P2NSRSNearLevelPhysicalAllocation.CanonicalSourceIndex data)),
      ∀ alpha ∈ stratumHead,
        K alpha ⊆ data.stratum alpha ∧ IsCompact (K alpha) ∧
        closedGridIntrinsicGqStratumMeasure q data hC2 stratumDim alpha
          (data.stratum alpha \ K alpha) < eta ∧
        K alpha ⊆ VPSP.P2NSRSNearLevelPhysicalAllocation.canonicalSourceHeadRegion
          data hclean howner sourceHead := by
  classical
  choose K localHead hKstratum hKcompact hKtail hKsource using
    fun alpha => exists_compact_stratum_core_and_finset_canonical_source_head
      hbudget hclean howner alpha eta heta
  refine ⟨K, stratumHead.biUnion localHead, ?_⟩
  intro alpha halpha
  refine ⟨hKstratum alpha, hKcompact alpha, hKtail alpha, ?_⟩
  exact (hKsource alpha).trans
    (VPSP.P2NSRSNearLevelPhysicalAllocation.canonicalSourceHeadRegion_mono
      data hclean howner (fun i hi => Finset.mem_biUnion.2 ⟨alpha, halpha, hi⟩))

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

/-- One intrinsic budget simultaneously selects the only finite literal
stratum head and the finite canonical physical-source head needed for its
compact cores.  The two tails are intentionally kept separate in the
conclusion: the first is the true countable complement of the selected
strata, while the second is the within-stratum compact-core remainder.  A
later nonlinear area estimate must charge both to this same `G_q` measure;
this theorem neither introduces a chartwise summable sequence nor claims
that a disjoint Borel allocation is compact. -/
theorem exists_budget_selected_finite_stratum_cores_and_source_head
    {d m : ℕ} {ι : Type*} [Countable ι]
    {q : ℕ} {data : NSRSFibreSkeleton d m ι} {hC2 : ContDiff ℝ 2 data.forward}
    {stratumDim : ι → ℕ}
    (hbudget : HasClosedGridIntrinsicGqBudget q data hC2 stratumDim)
    (hclean : VPSP.P2NSRSCleanStratumCompatibility.HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (eta : ℝ≥0∞) (heta : 0 < eta) :
    ∃ (stratumHead : Finset ι) (K : ι → Set (NSRSAmbient d))
      (sourceHead : Finset (VPSP.P2NSRSNearLevelPhysicalAllocation.CanonicalSourceIndex data)),
      (∑' alpha : {alpha // alpha ∉ stratumHead},
        closedGridIntrinsicGqStratumMass q data hC2 stratumDim alpha) < eta ∧
      ∀ alpha ∈ stratumHead,
        K alpha ⊆ data.stratum alpha ∧ IsCompact (K alpha) ∧
        closedGridIntrinsicGqStratumMeasure q data hC2 stratumDim alpha
          (data.stratum alpha \ K alpha) < eta ∧
        K alpha ⊆ VPSP.P2NSRSNearLevelPhysicalAllocation.canonicalSourceHeadRegion
          data hclean howner sourceHead := by
  obtain ⟨stratumHead, hstratumTail⟩ :=
    exists_finset_closedGridIntrinsicGqStratumMass_tsum_compl_lt hbudget eta heta
  obtain ⟨K, sourceHead, hcores⟩ :=
    exists_finite_stratum_cores_and_common_canonical_source_head
      hbudget hclean howner stratumHead eta heta
  exact ⟨stratumHead, K, sourceHead, hstratumTail, hcores⟩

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
#print axioms VPSP.P2NSRSIntrinsicGqBudget.exists_budget_selected_finite_stratum_cores_and_source_head
#print axioms VPSP.P2NSRSIntrinsicGqBudget.exists_compact_stratum_core_and_finset_canonical_source_head
#print axioms VPSP.P2NSRSIntrinsicGqBudget.measurable_closedGridIntrinsicGqBudgetIntegrand
#print axioms VPSP.P2NSRSIntrinsicGqBudget.hasClosedGridIntrinsicGqBudget_reindex_iff
