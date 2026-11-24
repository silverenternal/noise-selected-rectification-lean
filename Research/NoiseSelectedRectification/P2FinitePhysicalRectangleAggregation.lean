import Research.NoiseSelectedRectification.P2ActualPhysicalRectangleCoreCover

/-!
# Finite aggregation of local physical rectangles

The local physical rectangle theorem provides a valid mass-to-literal-slice
bound one rectangle at a time.  A finite family can be made simultaneous and
aggregated over its union.  This file deliberately permits repeated local
charges: it is a compact-core tool and does not construct the missing
single-use measurable redistribution of an allocated ambient head.
-/

namespace VPSP.P2FinitePhysicalRectangleAggregation

open Filter MeasureTheory Set

noncomputable section

/-- A finite union of measurable sets has at most the sum of its nonnegative
integrals.  Overlap is deliberately counted more than once on the right. -/
theorem integralOn_biUnion_finset_le_sum
    {X I : Type*} [MeasurableSpace X] [DecidableEq I]
    {mu : Measure X} (f : X → ℝ) (hf : Integrable f mu)
    (hnonneg : ∀ x, 0 ≤ f x) (R : I → Set X)
    (hR : ∀ i, MeasurableSet (R i)) (s : Finset I) :
    ∫ x in ⋃ i ∈ (s : Set I), R i, f x ∂mu ≤
      ∑ i ∈ s, ∫ x in R i, f x ∂mu := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.coe_insert, Set.biUnion_insert]
      have hUmeas : MeasurableSet (⋃ i ∈ (s : Set I), R i) := by
        apply MeasurableSet.biUnion
        exact s.countable_toSet
        intro i hi
        exact hR i
      let U : Set X := ⋃ i ∈ (s : Set I), R i
      have hsplit : R a ∪ U = R a ∪ (U \ R a) := by
        ext x
        simp
      change (∫ x in R a ∪ U, f x ∂mu) ≤ _
      rw [hsplit]
      rw [setIntegral_union disjoint_sdiff_self_right (hUmeas.diff (hR a))
        hf.integrableOn hf.integrableOn]
      have hmono : ∫ x in U \ R a, f x ∂mu ≤ ∫ x in U, f x ∂mu := by
        apply setIntegral_mono_set hf.integrableOn
        · exact ae_of_all (mu.restrict U) fun x => hnonneg x
        · exact Filter.Eventually.of_forall fun x hx => hx.1
      rw [Finset.sum_insert ha]
      linarith [ih, hmono]

/-- Finitely many eventual local bounds hold simultaneously and bound the
mass of their union.  The result is usable for a compact physical core but
does not identify overlapping local charges, so it cannot close G1-2/G2-2. -/
theorem eventually_integralOn_biUnion_finset_le_sum
    {X I E : Type*} [MeasurableSpace X] [DecidableEq I]
    {mu : Measure X} (l : Filter E) [CountableInterFilter l]
    (f : E → X → ℝ) (hfintegrable : ∀ e, Integrable (f e) mu)
    (hnonneg : ∀ e x, 0 ≤ f e x) (R : I → Set X)
    (hR : ∀ i, MeasurableSet (R i)) (s : Finset I) (bound : I → ℝ)
    (hlocal : ∀ i ∈ s, ∀ᶠ e in l,
      ∫ x in R i, f e x ∂mu ≤ bound i) :
    ∀ᶠ e in l, ∫ x in ⋃ i ∈ (s : Set I), R i, f e x ∂mu ≤
      ∑ i ∈ s, bound i := by
  have hall : ∀ᶠ e in l, ∀ i ∈ s,
      ∫ x in R i, f e x ∂mu ≤ bound i :=
    eventually_finset_ball.mpr hlocal
  filter_upwards [hall] with e he
  exact (integralOn_biUnion_finset_le_sum (f e) (hfintegrable e)
    (hnonneg e) R hR s).trans
      (Finset.sum_le_sum fun i hi => he i hi)

/-- A compact literal-stratum core inherits the finite physical-rectangle
bound whenever those rectangles cover it.  The right side is the literal sum
of the local bounds: overlapping rectangles, and hence repeated slice
charges, are deliberately retained.  No allocation compatibility is used. -/
theorem eventually_integralOn_compact_core_le_sum
    {X I E : Type*} [MeasurableSpace X] [DecidableEq I]
    {mu : Measure X} (l : Filter E) [CountableInterFilter l]
    (f : E → X → ℝ) (hfintegrable : ∀ e, Integrable (f e) mu)
    (hnonneg : ∀ e x, 0 ≤ f e x) (K : Set X) (R : I → Set X)
    (hR : ∀ i, MeasurableSet (R i)) (s : Finset I) (bound : I → ℝ)
    (hcover : K ⊆ ⋃ i ∈ (s : Set I), R i)
    (hlocal : ∀ i ∈ s, ∀ᶠ e in l,
      ∫ x in R i, f e x ∂mu ≤ bound i) :
    ∀ᶠ e in l, ∫ x in K, f e x ∂mu ≤ ∑ i ∈ s, bound i := by
  filter_upwards [eventually_integralOn_biUnion_finset_le_sum l f hfintegrable
    hnonneg R hR s bound hlocal] with e he
  apply (setIntegral_mono_set (hfintegrable e).integrableOn
    (ae_of_all (mu.restrict (⋃ i ∈ (s : Set I), R i)) fun x => hnonneg e x)
    (Filter.Eventually.of_forall fun x hx => hcover hx)).trans
  exact he

end
end VPSP.P2FinitePhysicalRectangleAggregation

#print axioms VPSP.P2FinitePhysicalRectangleAggregation.integralOn_biUnion_finset_le_sum
#print axioms VPSP.P2FinitePhysicalRectangleAggregation.eventually_integralOn_biUnion_finset_le_sum
#print axioms VPSP.P2FinitePhysicalRectangleAggregation.eventually_integralOn_compact_core_le_sum
