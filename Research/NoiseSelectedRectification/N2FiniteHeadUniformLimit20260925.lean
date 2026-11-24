import Mathlib

/-!
# Finite-head uniformization of cell limits

The allocation head is finite, so pointwise cell limits can be made uniform
over the selected head at any fixed tolerance.  This is only a quantifier
reordering lemma; it does not provide the missing cellwise limits.
-/
namespace VPSP.N2FiniteHeadUniformLimit20260925

open Filter Topology Set Metric

noncomputable section

theorem eventually_forall_finset_dist_lt
    {ι γ β : Type*} [PseudoMetricSpace β]
    {l : Filter γ} {f : ι → γ → β} {limit : ι → β}
    (head : Finset ι)
    (hlim : ∀ i ∈ head, Tendsto (f i) l (𝓝 (limit i)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in l, ∀ i ∈ head, dist (f i x) (limit i) < δ := by
  classical
  induction head using Finset.induction_on with
  | empty =>
      filter_upwards with x i hi
      simp at hi
  | @insert a s ha ih =>
      have haevent : ∀ᶠ x in l, dist (f a x) (limit a) < δ := by
        exact (hlim a (Finset.mem_insert_self a s)).eventually
          (Metric.ball_mem_nhds (limit a) hδ)
      have hsevent : ∀ᶠ x in l, ∀ i ∈ s, dist (f i x) (limit i) < δ := by
        apply ih
        intro i hi
        exact hlim i (Finset.mem_insert_of_mem hi)
      filter_upwards [haevent, hsevent] with x hxa hxs i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hxa
      · exact hxs i hi

end
end VPSP.N2FiniteHeadUniformLimit20260925

#print axioms VPSP.N2FiniteHeadUniformLimit20260925.eventually_forall_finset_dist_lt
