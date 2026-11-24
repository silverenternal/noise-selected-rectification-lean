import Research.NoiseSelectedRectification.P2FinitePhysicalRectangleAggregation

/-!
# Compact-core and countable-tail aggregation

A finite physical compact-core estimate becomes a global estimate only after a
separate physical tail has been made measurable, disjoint from the core, and
controlled by one summable budget.  This file records that analytic assembly.
Its uniform eventual tail premise is intentional: countably many unrelated
eventual local estimates cannot be intersected for free.
-/

namespace VPSP.P2CompactCoreCountableTailAggregation

open Filter MeasureTheory Set Topology
open scoped BigOperators

noncomputable section

/-- A finite compact-core bound and a countable, physically disjoint tail
assemble into one eventual bound.  The tail estimates must hold at one common
eventual time for all indices; this is the precise uniformity missing from a
mere collection of local asymptotic bounds. -/
theorem eventually_integralOn_compactCore_union_countableTail_le
    {X E : Type*} [MeasurableSpace X]
    {mu : Measure X} (l : Filter E)
    (f : E -> X -> ℝ) (hfintegrable : ∀ e, Integrable (f e) mu)
    (hnonneg : ∀ e x, 0 ≤ f e x) (K : Set X) (tail : ℕ -> Set X)
    (htail_measurable : ∀ i, MeasurableSet (tail i))
    (htail_disjoint : Pairwise (Function.onFun Disjoint tail))
    (hcore_tail_disjoint : Disjoint K (⋃ i, tail i))
    (coreBound : ℝ) (tailBound : ℕ -> ℝ)
    (hcore : ∀ᶠ e in l, ∫ x in K, f e x ∂mu ≤ coreBound)
    (htailBound_summable : Summable tailBound)
    (htail : ∀ᶠ e in l, ∀ i, ∫ x in tail i, f e x ∂mu ≤ tailBound i) :
    ∀ᶠ e in l, ∫ x in K ∪ ⋃ i, tail i, f e x ∂mu ≤
      coreBound + ∑' i, tailBound i := by
  filter_upwards [hcore, htail] with e hecore hetail
  have htail_integrable : IntegrableOn (f e) (⋃ i, tail i) mu :=
    (hfintegrable e).integrableOn
  have htail_mass_nonneg : ∀ i, 0 ≤ ∫ x in tail i, f e x ∂mu := by
    intro i
    exact integral_nonneg fun x => hnonneg e x
  have htail_mass_summable : Summable (fun i => ∫ x in tail i, f e x ∂mu) :=
    htailBound_summable.of_nonneg_of_le htail_mass_nonneg hetail
  rw [setIntegral_union hcore_tail_disjoint (MeasurableSet.iUnion htail_measurable)
    (hfintegrable e).integrableOn htail_integrable]
  rw [integral_iUnion htail_measurable htail_disjoint htail_integrable]
  exact add_le_add hecore (htail_mass_summable.tsum_le_tsum hetail htailBound_summable)

/-- The actual mass of a disjoint countable tail tends to zero along the
natural finite exhaustion when every piece is bounded by a summable,
nonnegative budget.  This theorem requires bounds for the physical pieces,
not merely for their zero-fibre traces. -/
theorem tendsto_integralOn_countableTail_zero_of_summable_budget
    {X : Type*} [MeasurableSpace X] {mu : Measure X}
    (f : X -> ℝ) (hfintegrable : Integrable f mu)
    (hnonneg : ∀ x, 0 ≤ f x) (tail : ℕ -> Set X)
    (htail_measurable : ∀ i, MeasurableSet (tail i))
    (htail_disjoint : Pairwise (Function.onFun Disjoint tail))
    (tailBound : ℕ -> ℝ)
    (htailBound_summable : Summable tailBound)
    (htail : ∀ i, ∫ x in tail i, f x ∂mu ≤ tailBound i) :
    Tendsto (fun N : ℕ => ∫ x in ⋃ i, tail (i + N), f x ∂mu) atTop (𝓝 0) := by
  let mass : ℕ -> ℝ := fun i => ∫ x in tail i, f x ∂mu
  have hmass_nonneg : ∀ i, 0 ≤ mass i := by
    intro i
    exact integral_nonneg fun x => hnonneg x
  have hmass_le : ∀ i, mass i ≤ tailBound i := by
    intro i
    exact htail i
  have hmass_summable : Summable mass :=
    htailBound_summable.of_nonneg_of_le hmass_nonneg hmass_le
  have hmass_tail_zero : Tendsto (fun N : ℕ => ∑' i, mass (i + N)) atTop (𝓝 0) := by
    have htail_eq : ∀ N : ℕ, (∑' i : ℕ, mass (i + N)) =
        (∑' i : ℕ, mass i) - ∑ i ∈ Finset.range N, mass i := by
      intro N
      linarith [hmass_summable.sum_add_tsum_nat_add N]
    have hlimit : Tendsto (fun N : ℕ =>
        (∑' i : ℕ, mass i) - ∑ i ∈ Finset.range N, mass i) atTop (𝓝 0) := by
      have hconstant : Tendsto (fun _ : ℕ => ∑' i : ℕ, mass i) atTop
          (𝓝 (∑' i : ℕ, mass i)) := tendsto_const_nhds
      simpa using hconstant.sub hmass_summable.tendsto_sum_tsum_nat
    rw [show (fun N : ℕ => ∑' i : ℕ, mass (i + N)) = fun N : ℕ =>
        (∑' i : ℕ, mass i) - ∑ i ∈ Finset.range N, mass i by
      funext N
      exact htail_eq N]
    exact hlimit
  have htail_reassembly : ∀ N : ℕ,
      (∫ x in ⋃ i, tail (i + N), f x ∂mu) = ∑' i, mass (i + N) := by
    intro N
    have hshift_disjoint : Pairwise (Function.onFun Disjoint fun i => tail (i + N)) := by
      intro i j hij
      apply htail_disjoint
      intro heq
      exact hij (Nat.add_right_cancel heq)
    have hshift_integrable : IntegrableOn f (⋃ i, tail (i + N)) mu :=
      hfintegrable.integrableOn
    rw [integral_iUnion (fun i => htail_measurable (i + N)) hshift_disjoint
      hshift_integrable]
  rw [show (fun N : ℕ => ∫ x in ⋃ i, tail (i + N), f x ∂mu) =
      fun N : ℕ => ∑' i, mass (i + N) by
    funext N
    exact htail_reassembly N]
  exact hmass_tail_zero

end

end VPSP.P2CompactCoreCountableTailAggregation

#print axioms VPSP.P2CompactCoreCountableTailAggregation.eventually_integralOn_compactCore_union_countableTail_le
#print axioms VPSP.P2CompactCoreCountableTailAggregation.tendsto_integralOn_countableTail_zero_of_summable_budget
