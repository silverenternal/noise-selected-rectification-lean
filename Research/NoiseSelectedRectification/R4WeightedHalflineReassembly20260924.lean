import Mathlib
import Research.NoiseSelectedRectification.R4BranchAdaptedAlgebraicKernelPrelude20260924

/-!
# Exact reassembly of the R4 weighted halfline integrals

The closed left halfline and the strict right halfline are complementary.
Consequently this file uses `Iic a` and `Ioi a`, rather than two closed
halflines: the midpoint belongs to exactly one carrier and no singleton
correction is required.
-/

namespace VPSP.R4WeightedHalflineReassembly20260924

noncomputable section

open MeasureTheory Set
open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924
open VPSP.R4BranchAdaptedCanonicalGeometryAtom

/-- The closed left and strict right halflines are exactly complementary. -/
theorem Iic_union_Ioi_eq_univ (a : ℝ) : Iic a ∪ Ioi a = Set.univ := by
  ext x
  simp only [mem_union, mem_Iic, mem_Ioi, mem_univ, iff_true]
  by_cases hxa : x ≤ a
  · exact Or.inl hxa
  · exact Or.inr (lt_of_not_ge hxa)

/-- They are disjoint, so their common endpoint cannot be counted twice. -/
theorem disjoint_Iic_Ioi (a : ℝ) : Disjoint (Iic a) (Ioi a) := by
  rw [Set.disjoint_left]
  intro x hleft hright
  exact (not_lt_of_ge (show x ≤ a from hleft)) (show a < x from hright)

/-- An integrable real function reassembles from a closed left and strict
right halfline without an endpoint correction. -/
theorem integral_eq_integral_Iic_add_integral_Ioi
    {f : ℝ → ℝ} (a : ℝ) (hf : Integrable f volume) :
    (∫ y : ℝ, f y) = (∫ y in Iic a, f y) + (∫ y in Ioi a, f y) := by
  have hpartition : (Iic a)ᶜ = Ioi a := compl_Iic
  have hsplit := integral_add_compl (f := f) (μ := volume) (s := Iic a)
    measurableSet_Iic hf
  rw [hpartition] at hsplit
  exact hsplit.symm

/-- Applied to the literal R4 weighted kernel.  The explicit integrability
certificate is retained as a hypothesis, so this identity may only be used in
a range where that kernel has actually been proved integrable. -/
theorem integral_nearestContact_rpow_mul_h_eq_Iic_add_Ioi
    {m n : ℕ} {α L : ℝ}
    (hintegrable : Integrable
      (fun y : ℝ => twoContactDistance L y ^ α * h m n L y) volume) :
    (∫ y : ℝ, twoContactDistance L y ^ α * h m n L y) =
      (∫ y in Iic (L / 2), twoContactDistance L y ^ α * h m n L y) +
      (∫ y in Ioi (L / 2), twoContactDistance L y ^ α * h m n L y) := by
  exact integral_eq_integral_Iic_add_integral_Ioi (L / 2) hintegrable

#print axioms Iic_union_Ioi_eq_univ
#print axioms disjoint_Iic_Ioi
#print axioms integral_eq_integral_Iic_add_integral_Ioi
#print axioms integral_nearestContact_rpow_mul_h_eq_Iic_add_Ioi

end

end VPSP.R4WeightedHalflineReassembly20260924
