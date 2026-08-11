import Research.NoiseSelectedRectification.P2NSRSIntrinsicGqBudgetTail
import Research.NoiseSelectedRectification.P2NSRSNearLevelPhysicalAllocation
import Mathlib.MeasureTheory.Measure.Tight

/-!
# Compact physical heads derived from the intrinsic NSR-S budget

This node deliberately depends on both the intrinsic `G_q` budget and the
canonical physical allocation.  It contains only the finite compact-head
consequences, so the budget definition and countable tail theorem remain
independent of allocation internals.  No theorem here supplies a second
summable envelope: every tail is still measured by the one literal stratum
budget defined upstream.
-/

namespace VPSP.P2NSRSIntrinsicGqBudget

open MeasureTheory Set
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSClosedGridTaylor

noncomputable section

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

end

end VPSP.P2NSRSIntrinsicGqBudget

#print axioms VPSP.P2NSRSIntrinsicGqBudget.isFiniteMeasure_closedGridIntrinsicGqStratumMeasure
#print axioms VPSP.P2NSRSIntrinsicGqBudget.exists_compact_subset_stratum_closedGridIntrinsicGqMeasure_sdiff_lt
#print axioms VPSP.P2NSRSIntrinsicGqBudget.exists_compact_stratum_core_and_finset_canonical_source_head
#print axioms VPSP.P2NSRSIntrinsicGqBudget.exists_finite_stratum_cores_and_common_canonical_source_head
#print axioms VPSP.P2NSRSIntrinsicGqBudget.exists_budget_selected_finite_stratum_cores_and_source_head
