import Research.NoiseSelectedRectification.N2FiniteFiberCardMiddleware20260926

/-!
# Disjoint-cell owner-fibre measure budget

A physical allocation may be disjoint while its owner labels repeat.  The
correct conclusion is therefore a fibrewise *measure* budget, rather than
injectivity.  This file proves that disjointness plus containment in an owner
region charges the entire repeated-label fibre to that region.  It is useful
for density-weighted masses after choosing the corresponding measure; no
finite-cardinality or label-injectivity hypothesis is smuggled in.
-/

namespace VPSP.N2DisjointOwnerFiberMeasureBudget20260926

open Set MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

/-- The total measure of all cells carrying one owner label is bounded by the
measure of that owner's region.  Repeated labels are allowed. -/
theorem tsum_measure_fiber_le_owner_region
    {α ι : Type*} [MeasurableSpace α] [Countable ι]
    (μ : Measure α)
    (cell : ℕ → Set α)
    (label : ℕ → ι)
    (ownerRegion : ι → Set α)
    (hmeas : ∀ n, MeasurableSet (cell n))
    (hdisj : Pairwise (Function.onFun Disjoint cell))
    (hsub : ∀ n, cell n ⊆ ownerRegion (label n)) :
    ∀ a, (∑' b : (label ⁻¹' ({a} : Set ι)), μ (cell b)) ≤ μ (ownerRegion a) := by
  intro a
  let fibre : Set ℕ := label ⁻¹' ({a} : Set ι)
  let c : fibre → Set α := fun b => cell (b : ℕ)
  have hc_meas : ∀ b : fibre, MeasurableSet (c b) := by
    intro b
    exact hmeas (b : ℕ)
  have hc_disj : Pairwise (Function.onFun Disjoint c) := by
    intro i j hij
    exact hdisj (by
      intro heq
      apply hij
      apply Subtype.ext
      exact heq)
  have hsum : (∑' b : fibre, μ (c b)) ≤ μ (⋃ b : fibre, c b) := by
    exact tsum_meas_le_meas_iUnion_of_disjoint μ hc_meas hc_disj
  have hunion : (⋃ b : fibre, c b) ⊆ ownerRegion a := by
    intro x hx
    rcases Set.mem_iUnion.1 hx with ⟨b, hxb⟩
    have hb : label (b : ℕ) = a := by
      have hb' := b.property
      change label (b : ℕ) ∈ ({a} : Set ι) at hb'
      simpa only [mem_singleton_iff] using hb'
    have hreg := hsub (b : ℕ) (by simpa [c] using hxb)
    simpa [hb] using hreg
  exact hsum.trans (measure_mono hunion)

end
end VPSP.N2DisjointOwnerFiberMeasureBudget20260926

#print axioms VPSP.N2DisjointOwnerFiberMeasureBudget20260926.tsum_measure_fiber_le_owner_region
