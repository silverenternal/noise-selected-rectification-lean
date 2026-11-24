import Research.NoiseSelectedRectification.P2NSRSCanonicalSliceCharge
import Research.NoiseSelectedRectification.P2NSRSIntrinsicGqBudget

/-!
# Tail transfer from the literal canonical slice charge

The canonical physical cells are already measurable and disjoint, and their
literal zero-slice charges are summable.  This module records the exact final
bookkeeping consequence of a yet-to-be-proved local coarea estimate.  It does
not assert that estimate: the caller must bound each *ambient allocated cell*
by the charge of its own allocated zero slice.
-/

namespace VPSP.P2NSRSCanonicalSliceTailTransfer

open Filter Topology MeasureTheory Set
open scoped BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSCanonicalSliceCharge
open VPSP.P2NSRSIntrinsicGqBudget

noncomputable section

/-- If a local geometric argument charges each actual canonical allocated
cell to its own literal `G_q` slice charge, then the resulting physical tail
is uniformly small.  The only analytic premise is `hlocal_charge`; all
summability is derived from the existing one intrinsic budget. -/
theorem uniformTail_of_local_canonicalSliceCharge_bound
    {d m : ℕ} {ι Parameter : Type*} [Countable ι]
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (stratumDim : ι → ℕ)
    (hbudget : HasClosedGridIntrinsicGqBudget q data hclean.1 stratumDim)
    (contribution : Parameter → ℕ → ℝ) (constant : ℝ)
    (hconstant_nonneg : 0 ≤ constant)
    (hcontribution_nonneg : ∀ parameter n, 0 ≤ contribution parameter n)
    (hlocal_charge : ∀ parameter n, contribution parameter n ≤ constant *
      (sliceCharge q data hclean howner hnonescape hne stratumDim n).toNNReal)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ parameter, ∑' n : ℕ, contribution parameter (n + N) < eta := by
  let charge : ℕ → ℝ := fun n =>
    (sliceCharge q data hclean howner hnonescape hne stratumDim n).toNNReal
  have hcharge : Summable charge := by
    apply NNReal.summable_coe.mpr
    simpa only [charge] using
      summable_sliceCharge_toNNReal q data hclean howner hnonescape hne stratumDim hbudget
  have htail : Tendsto (fun N : ℕ => ∑' n : ℕ, charge (n + N)) atTop (𝓝 0) := by
    have htail_eq : ∀ N : ℕ, (∑' n : ℕ, charge (n + N)) =
        (∑' n : ℕ, charge n) - ∑ n ∈ Finset.range N, charge n := by
      intro N
      linarith [hcharge.sum_add_tsum_nat_add N]
    have hlimit : Tendsto (fun N : ℕ =>
        (∑' n : ℕ, charge n) - ∑ n ∈ Finset.range N, charge n) atTop (𝓝 0) := by
      have hconstant : Tendsto (fun _N : ℕ => ∑' n : ℕ, charge n) atTop
          (𝓝 (∑' n : ℕ, charge n)) := tendsto_const_nhds
      simpa using hconstant.sub hcharge.tendsto_sum_tsum_nat
    rw [show (fun N : ℕ => ∑' n : ℕ, charge (n + N)) = fun N : ℕ =>
        (∑' n : ℕ, charge n) - ∑ n ∈ Finset.range N, charge n by
          funext N
          exact htail_eq N]
    exact hlimit
  have hscaled_tail : Tendsto (fun N : ℕ =>
      constant * ∑' n : ℕ, charge (n + N)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul htail
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.mp hscaled_tail) eta heta)
  refine ⟨N, fun parameter => ?_⟩
  have hcharge_tail : Summable (fun n : ℕ => charge (n + N)) :=
    (summable_nat_add_iff N).2 hcharge
  have hscaled_charge_tail : Summable (fun n : ℕ => constant * charge (n + N)) :=
    hcharge_tail.mul_left constant
  have hcontribution_tail : Summable (fun n : ℕ => contribution parameter (n + N)) :=
    hscaled_charge_tail.of_nonneg_of_le
      (fun n => hcontribution_nonneg parameter (n + N))
      (fun n => hlocal_charge parameter (n + N))
  have hcharge_nonneg : 0 ≤ ∑' n : ℕ, charge (n + N) :=
    tsum_nonneg fun n => NNReal.zero_le_coe
  have hscaled_nonneg : 0 ≤ constant * ∑' n : ℕ, charge (n + N) :=
    mul_nonneg hconstant_nonneg hcharge_nonneg
  calc
    ∑' n : ℕ, contribution parameter (n + N) ≤
        ∑' n : ℕ, constant * charge (n + N) :=
      hcontribution_tail.tsum_le_tsum
        (fun n => hlocal_charge parameter (n + N)) hscaled_charge_tail
    _ = constant * ∑' n : ℕ, charge (n + N) := hcharge_tail.tsum_mul_left constant
    _ < eta := by
      have hNzero : |constant * ∑' n : ℕ, charge (n + N)| < eta := by
        simpa only [dist_zero_right, Real.norm_eq_abs] using hN N le_rfl
      rwa [abs_of_nonneg hscaled_nonneg] at hNzero

end
end VPSP.P2NSRSCanonicalSliceTailTransfer

#print axioms VPSP.P2NSRSCanonicalSliceTailTransfer.uniformTail_of_local_canonicalSliceCharge_bound
