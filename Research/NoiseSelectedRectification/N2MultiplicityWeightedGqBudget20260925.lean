import Research.NoiseSelectedRectification.N2CountableGqBudget20260925

namespace VPSP.N2MultiplicityWeightedGqBudget20260925

open Set MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

/--
A countable slice family can be charged without an injective owner label when each
child carries an explicit nonnegative weight.  The weight mass over every owner
fibre is bounded by `ownerWeight`; this is the precise multiplicity correction.
-/
theorem tsum_le_owner_budget_of_fiber_weight
    {ι : Type*} [Countable ι]
    (label : ℕ → ι)
    (sliceMass childWeight : ℕ → ℝ≥0∞)
    (ownerMass ownerWeight : ι → ℝ≥0∞)
    (hbound : ∀ n, sliceMass n ≤ childWeight n * ownerMass (label n))
    (hfibre : ∀ alpha,
      (∑' b : (label ⁻¹' ({alpha} : Set ι)), childWeight b) ≤ ownerWeight alpha) :
    (∑' n, sliceMass n) ≤ ∑' alpha, ownerWeight alpha * ownerMass alpha := by
  calc
    (∑' n, sliceMass n) ≤ ∑' n, childWeight n * ownerMass (label n) :=
      ENNReal.tsum_le_tsum hbound
    _ = ∑' alpha, ∑' b : (label ⁻¹' ({alpha} : Set ι)),
        childWeight b * ownerMass (label b) :=
      (ENNReal.tsum_fiberwise
        (fun n => childWeight n * ownerMass (label n)) label).symm
    _ = ∑' alpha, ∑' b : (label ⁻¹' ({alpha} : Set ι)),
        childWeight b * ownerMass alpha := by
      apply tsum_congr
      intro alpha
      apply tsum_congr
      intro b
      have hb : label (b : ℕ) = alpha := by
        have hbmem := b.property
        change label (b : ℕ) ∈ ({alpha} : Set ι) at hbmem
        simpa only [mem_singleton_iff] using hbmem
      rw [hb]
    _ = ∑' alpha, ((∑' b : (label ⁻¹' ({alpha} : Set ι)), childWeight b)
        * ownerMass alpha) := by
      apply tsum_congr
      intro alpha
      rw [ENNReal.tsum_mul_right]
    _ ≤ ∑' alpha, ownerWeight alpha * ownerMass alpha := by
      apply ENNReal.tsum_le_tsum
      intro alpha
      exact mul_le_mul_left (hfibre alpha) _

/-- Constant finite-incidence specialization.  The fibre cardinality is kept
as an explicit ENNReal bound, so this theorem does not infer multiplicity from
disjointness of the physical cells. -/
theorem tsum_le_constant_owner_budget_of_fiber_card
    {ι : Type*} [Countable ι]
    (label : ℕ → ι)
    (sliceMass : ℕ → ℝ≥0∞)
    (ownerMass : ι → ℝ≥0∞)
    (C : ℝ≥0∞)
    (hbound : ∀ n, sliceMass n ≤ ownerMass (label n))
    (hfibre : ∀ alpha,
      (∑' _b : (label ⁻¹' ({alpha} : Set ι)), (1 : ℝ≥0∞)) ≤ C) :
    (∑' n, sliceMass n) ≤ C * (∑' alpha, ownerMass alpha) := by
  have h := tsum_le_owner_budget_of_fiber_weight label sliceMass
    (fun _ => 1) ownerMass (fun _ => C)
    (fun n => by simpa using hbound n) hfibre
  simpa only [one_mul, ENNReal.tsum_mul_left] using h

end
end VPSP.N2MultiplicityWeightedGqBudget20260925

#print axioms VPSP.N2MultiplicityWeightedGqBudget20260925.tsum_le_owner_budget_of_fiber_weight
#print axioms VPSP.N2MultiplicityWeightedGqBudget20260925.tsum_le_constant_owner_budget_of_fiber_card
