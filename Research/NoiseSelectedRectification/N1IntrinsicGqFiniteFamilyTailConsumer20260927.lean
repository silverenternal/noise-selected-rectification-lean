import Research.NoiseSelectedRectification.P1GqIntrinsicCellTail

/-!
# N1 intrinsic `G_q` finite-family tail consumer

This module packages the common intrinsic-field tail theorem for a finite family
of bounded-observable contributions.  The only physical input is the displayed
cellwise comparison to the restricted `G_q` mass; no physical transport,
coarea, or posterior identification is inferred.
-/
namespace VPSP.N1IntrinsicGqFiniteFamilyTailConsumer20260927

open MeasureTheory Set
open scoped BigOperators
open VPSP.P1GqIntrinsicCellTail

noncomputable section

variable {X : Type*} [MeasurableSpace X]
variable {K : Type*} [Fintype K]

/-- A finite family of nonnegative local contributions has one common intrinsic
`G_q` tail whenever its aggregate is bounded by the same restricted-field
mass.  The aggregate is the consumer needed for finite numerator reassembly.
The comparison premise is explicit and is the sole geometric/physical input.
-/
theorem exists_uniform_finite_family_intrinsicGq_tail
    (mu : Measure X) (gq : X → ℝ) (cell : ℕ → Set X)
    (hcell_measurable : ∀ i, MeasurableSet (cell i))
    (hcell_disjoint : Pairwise (Function.onFun Disjoint cell))
    (hgq_integrable : Integrable gq mu)
    (hgq_nonneg : ∀ᵐ x ∂mu, 0 ≤ gq x)
    (contribution : K → ℕ → ℝ) (constant : ℝ)
    (hconstant_nonneg : 0 ≤ constant)
    (hcontribution_nonneg : ∀ k i, 0 ≤ contribution k i)
    (haggregate_le : ∀ i,
      (∑ k : K, contribution k i) ≤
        constant * intrinsicGqCellMass mu gq cell i)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ k : K,
      ∑' i : ℕ, contribution k (i + N) < eta := by
  let aggregate : ℕ → ℝ := fun i => ∑ k : K, contribution k i
  have haggregate_nonneg : ∀ i, 0 ≤ aggregate i := by
    intro i
    exact Finset.sum_nonneg (fun k hk => hcontribution_nonneg k i)
  have htail : ∃ N : ℕ, ∀ (_u : Unit),
      ∑' i : ℕ, aggregate (i + N) < eta := by
    simpa only [aggregate] using
      (uniformTail_of_intrinsicGqCellMass_bound
        (mu := mu) (gq := gq) (cell := cell)
        hcell_measurable hcell_disjoint hgq_integrable hgq_nonneg
        (fun _u i => aggregate i) constant hconstant_nonneg
        (fun _u i => haggregate_nonneg i)
        (fun _u i => haggregate_le i) heta)
  obtain ⟨N, hN⟩ := htail
  refine ⟨N, fun k => ?_⟩
  have hmass : Summable (fun i : ℕ =>
      constant * intrinsicGqCellMass mu gq cell (i + N)) := by
    have hm := (summable_intrinsicGqCellMass mu gq cell
      hcell_measurable hcell_disjoint hgq_integrable)
    exact (summable_nat_add_iff N).2 (hm.mul_left constant)
  have hagg : Summable (fun i : ℕ => aggregate (i + N)) :=
    hmass.of_nonneg_of_le
      (fun i => haggregate_nonneg (i + N))
      (fun i => haggregate_le (i + N))
  have hk : Summable (fun i : ℕ => contribution k (i + N)) :=
    hagg.of_nonneg_of_le
      (fun i => hcontribution_nonneg k (i + N))
      (fun i => Finset.single_le_sum (fun j hj => hcontribution_nonneg j (i + N))
        (Finset.mem_univ k))
  calc
    ∑' i : ℕ, contribution k (i + N) ≤
        ∑' i : ℕ, aggregate (i + N) :=
      hk.tsum_le_tsum (fun i => Finset.single_le_sum
        (fun j hj => hcontribution_nonneg j (i + N)) (Finset.mem_univ k)) hagg
    _ < eta := hN ()

end
end VPSP.N1IntrinsicGqFiniteFamilyTailConsumer20260927

#print axioms VPSP.N1IntrinsicGqFiniteFamilyTailConsumer20260927.exists_uniform_finite_family_intrinsicGq_tail
