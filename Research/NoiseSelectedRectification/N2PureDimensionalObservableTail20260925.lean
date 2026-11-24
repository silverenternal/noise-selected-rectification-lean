import Research.NoiseSelectedRectification.N1PureDimensionalFiniteHeadTail20260925

/-!
# Observable tail transport on the same finite head

This is the scalar/BL bookkeeping layer following the uniform finite-noise
head.  It does not identify an ambient physical numerator with the certified
cell mass; that identification remains an explicit local analytic premise.
-/
namespace VPSP.N2PureDimensionalObservableTail20260925

open scoped ENNReal BigOperators

noncomputable section

theorem tsum_compl_observable_le_mul_of_cell_bound
    (observable mass : ℕ → ℝ≥0∞) (constant : ℝ≥0∞)
    (hbound : ∀ i, observable i ≤ constant * mass i)
    (head : Finset ℕ) :
    (∑' i : {i // i ∉ head}, observable i) ≤
      constant * (∑' i : {i // i ∉ head}, mass i) := by
  have hpoint : ∀ i : {i // i ∉ head}, observable i ≤ constant * mass i := by
    intro i
    exact hbound i
  have hsum := ENNReal.tsum_le_tsum hpoint
  calc
    (∑' i : {i // i ∉ head}, observable i) ≤
        ∑' i : {i // i ∉ head}, constant * mass i := hsum
    _ = constant * (∑' i : {i // i ∉ head}, mass i) := by
      rw [ENNReal.tsum_mul_left]
    _ ≤ constant * (∑' i : {i // i ∉ head}, mass i) := le_rfl

theorem tsum_compl_observable_lt_mul_of_cell_bound
    (observable mass : ℕ → ℝ≥0∞) (constant eta : ℝ≥0∞)
    (hconstant : 0 < constant) (hconstant_top : constant ≠ ∞)
    (hbound : ∀ i, observable i ≤ constant * mass i)
    (head : Finset ℕ) (hmass :
      (∑' i : {i // i ∉ head}, mass i) < eta) :
    (∑' i : {i // i ∉ head}, observable i) < constant * eta := by
  have hsum := tsum_compl_observable_le_mul_of_cell_bound
    observable mass constant hbound head
  exact lt_of_le_of_lt hsum (by
    exact ENNReal.mul_lt_mul_right (a := constant)
      (b := ∑' i : {i // i ∉ head}, mass i) (c := eta)
      hconstant.ne' hconstant_top hmass)

end
end VPSP.N2PureDimensionalObservableTail20260925

#print axioms VPSP.N2PureDimensionalObservableTail20260925.tsum_compl_observable_le_mul_of_cell_bound
#print axioms VPSP.N2PureDimensionalObservableTail20260925.tsum_compl_observable_lt_mul_of_cell_bound
