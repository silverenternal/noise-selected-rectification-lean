import Research.NoiseSelectedRectification.N2MultiplicityWeightedGqBudget20260925

namespace VPSP.N2FiniteFiberCardMiddleware20260926

open Set MeasureTheory
open scoped BigOperators ENNReal
open VPSP.N2MultiplicityWeightedGqBudget20260925

noncomputable section

/--
A finite-to-one owner label supplies the exact multiplicity middleware needed by
`tsum_le_constant_owner_budget_of_fiber_card`: each owner fibre is finite and its
(cardinal) incidence is bounded by the common constant `C`.  This theorem is
purely combinatorial; no geometric disjointness is used to infer finiteness.
-/
theorem tsum_le_constant_owner_budget_of_finite_fiber_card
    {ι : Type*} [Countable ι]
    (label : ℕ → ι)
    (sliceMass : ℕ → ℝ≥0∞)
    (ownerMass : ι → ℝ≥0∞)
    (C : ℝ≥0∞)
    (hbound : ∀ n, sliceMass n ≤ ownerMass (label n))
    (hfiber : ∀ alpha, Finite (label ⁻¹' ({alpha} : Set ι)))
    (hcard : ∀ alpha,
      (ENat.card (label ⁻¹' ({alpha} : Set ι))) ≤ C) :
    (∑' n, sliceMass n) ≤ C * (∑' alpha, ownerMass alpha) := by
  apply tsum_le_constant_owner_budget_of_fiber_card label sliceMass ownerMass C hbound
  intro alpha
  letI : Finite (label ⁻¹' ({alpha} : Set ι)) := hfiber alpha
  rw [ENNReal.tsum_const]
  simpa using hcard alpha

end
end VPSP.N2FiniteFiberCardMiddleware20260926

#print axioms VPSP.N2FiniteFiberCardMiddleware20260926.tsum_le_constant_owner_budget_of_finite_fiber_card
#check VPSP.N2FiniteFiberCardMiddleware20260926.tsum_le_constant_owner_budget_of_finite_fiber_card
