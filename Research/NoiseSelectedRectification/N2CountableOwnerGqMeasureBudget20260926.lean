import Research.NoiseSelectedRectification.N2DisjointOwnerFiberGqMeasureBridge20260926

namespace VPSP.N2CountableOwnerGqMeasureBudget20260926

open Set MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

/-! Aggregation over owner fibres.  The only input is a fibrewise budget;
repeated labels are allowed, and no cardinality or injectivity is inferred. -/
theorem tsum_le_owner_budget_of_fiberwise_bound
    {ι : Type*} [Countable ι]
    (label : ℕ → ι) (sliceMass : ℕ → ℝ≥0∞)
    (ownerMass : ι → ℝ≥0∞)
    (hfibre : ∀ alpha,
      (∑' b : (label ⁻¹' ({alpha} : Set ι)), sliceMass b) ≤ ownerMass alpha) :
    (∑' n, sliceMass n) ≤ ∑' alpha, ownerMass alpha := by
  calc
    (∑' n, sliceMass n) =
        ∑' alpha, ∑' b : (label ⁻¹' ({alpha} : Set ι)), sliceMass b := by
      exact (ENNReal.tsum_fiberwise sliceMass label).symm
    _ ≤ ∑' alpha, ownerMass alpha :=
      ENNReal.tsum_le_tsum hfibre

end
end VPSP.N2CountableOwnerGqMeasureBudget20260926

#print axioms VPSP.N2CountableOwnerGqMeasureBudget20260926.tsum_le_owner_budget_of_fiberwise_bound
