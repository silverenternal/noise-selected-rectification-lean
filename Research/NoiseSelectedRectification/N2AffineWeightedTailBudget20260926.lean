import Research.NoiseSelectedRectification.N2FiniteCompactHeadUniformTail20260926

/-!
# Bounded weighted compact-head tail budget

This atom records a useful consequence of the physical `Spec`: any uniformly
bounded nonnegative weight on the cell index preserves the finite-head tail
property of the common majorant.  It is purely a countable-envelope statement;
no physical image or coarea transport is inferred.
-/
namespace VPSP.N2AffineWeightedTailBudget20260926

open Set MeasureTheory
open scoped ENNReal BigOperators
open VPSP.P2NSRSPhysicalMajorant

noncomputable section

theorem exists_finset_bounded_weighted_allocatedMass_tail_lt
    {X ι : Type*} [MeasurableSpace X] [Countable ι]
    {μ : Measure X} {S : Set X} {g : ℝ → X → ℝ≥0∞}
    {ownerMass : ι → ℝ≥0∞} {profileScale : ℝ → ℝ≥0∞}
    (P : Spec μ S g ownerMass profileScale)
    (weight : ι → ℝ≥0∞) (C δ : ℝ≥0∞)
    (hweight : ∀ i, weight i ≤ C) (hC : C ≠ ∞) (hδ : 0 < δ) :
    ∃ head : Finset ι,
      (∑' i : {i // i ∉ head}, weight (i : ι) * allocatedMass P (i : ι)) < δ := by
  have halloc : (∑' i, allocatedMass P i) ≠ ∞ :=
    allocatedMass_tsum_ne_top P
  have hweighted_le : (∑' i, weight i * allocatedMass P i) ≤
      C * (∑' i, allocatedMass P i) := by
    calc
      (∑' i, weight i * allocatedMass P i) ≤
          ∑' i, C * allocatedMass P i :=
        ENNReal.tsum_le_tsum (fun i => mul_le_mul_right' (hweight i) _)
      _ = C * (∑' i, allocatedMass P i) := ENNReal.tsum_mul_left
  have hweighted : (∑' i, weight i * allocatedMass P i) ≠ ∞ := by
    apply ne_top_of_le_ne_top
    · exact ENNReal.mul_ne_top hC halloc
    · exact hweighted_le
  have htendsto := ENNReal.tendsto_tsum_compl_atTop_zero hweighted
  obtain ⟨head, hhead⟩ :=
    (tendsto_order.1 htendsto).2 δ hδ |>.exists
  refine ⟨head, ?_⟩
  exact hhead

theorem exists_finset_uniform_bounded_weighted_restricted_tail_lt
    {X ι A : Type*} [MeasurableSpace X] [Countable ι]
    {μ : Measure X} {S : Set X} {g : ℝ → X → ℝ≥0∞}
    {ownerMass : ι → ℝ≥0∞} {profileScale : ℝ → ℝ≥0∞}
    (P : Spec μ S g ownerMass profileScale)
    (weight : ι → ℝ≥0∞) (C δ : ℝ≥0∞)
    (hweight : ∀ i, weight i ≤ C) (hC : C ≠ ∞) (hδ : 0 < δ)
    (f : A → ι → ℝ≥0∞)
    (hbound : ∀ a i, f a i ≤ allocatedMass P i) :
    ∃ head : Finset ι, ∀ a,
      (∑' i : {i // i ∉ head}, weight (i : ι) * f a (i : ι)) < δ := by
  obtain ⟨head, hhead⟩ :=
    exists_finset_bounded_weighted_allocatedMass_tail_lt P weight C δ
      hweight hC hδ
  refine ⟨head, fun a => ?_⟩
  apply lt_of_le_of_lt ?_ (hhead)
  apply ENNReal.tsum_le_tsum
  intro i
  exact mul_le_mul_left' (hbound a (i : ι)) _

end
end VPSP.N2AffineWeightedTailBudget20260926

#print axioms VPSP.N2AffineWeightedTailBudget20260926.exists_finset_bounded_weighted_allocatedMass_tail_lt
