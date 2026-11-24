import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Dirac

/-!
# G2-1 countable-assembly disjointness obstruction

The countable physical-base aggregation theorem uses `measure_iUnion`, hence
pairwise disjoint allocated physical bases.  Measurability and a countable
cover alone do not suffice: a repeated cell is counted once on the left and
infinitely many times on the right.  This tiny Dirac model isolates exactly
that missing hypothesis.  It is a logical obstruction to the unrestricted
global area/coarea bridge, not an NSR-S instance.
-/

namespace VPSP.G2_1CountableAssemblyDisjointnessCountermodel20260919

open MeasureTheory Set
open scoped ENNReal

noncomputable section

def repeatedCell : ℕ → Set ℝ := fun _ => ({0} : Set ℝ)

theorem repeatedCell_measurable (i : ℕ) : MeasurableSet (repeatedCell i) := by
  simp [repeatedCell]

theorem repeatedCell_union : (⋃ i : ℕ, repeatedCell i) = ({0} : Set ℝ) := by
  ext x
  constructor
  · intro hx
    rcases Set.mem_iUnion.1 hx with ⟨i, hi⟩
    simpa [repeatedCell] using hi
  · intro hx
    have h0 : x ∈ repeatedCell 0 := by simpa [repeatedCell] using hx
    exact Set.mem_iUnion.2 ⟨0, h0⟩

theorem repeatedCell_not_pairwiseDisjoint :
    ¬ Pairwise (Function.onFun Disjoint repeatedCell) := by
  intro h
  have h01 : Disjoint (repeatedCell 0) (repeatedCell 1) := h (by norm_num)
  have hz : (0 : ℝ) ∈ repeatedCell 0 := by simp [repeatedCell]
  have hz' : (0 : ℝ) ∈ repeatedCell 1 := by simp [repeatedCell]
  exact (Set.disjoint_left.1 h01 hz) hz'

theorem repeatedCell_dirac_union_measure :
    Measure.dirac (0 : ℝ) (⋃ i : ℕ, repeatedCell i) = 1 := by
  rw [repeatedCell_union]
  simp

theorem repeatedCell_dirac_tsum_measure :
    (∑' i : ℕ, Measure.dirac (0 : ℝ) (repeatedCell i)) = ∞ := by
  simp [repeatedCell]

theorem repeatedCell_countable_additivity_fails_without_disjointness :
    Measure.dirac (0 : ℝ) (⋃ i : ℕ, repeatedCell i) ≠
      ∑' i : ℕ, Measure.dirac (0 : ℝ) (repeatedCell i) := by
  rw [repeatedCell_dirac_union_measure, repeatedCell_dirac_tsum_measure]
  norm_num

end
end VPSP.G2_1CountableAssemblyDisjointnessCountermodel20260919

#print axioms VPSP.G2_1CountableAssemblyDisjointnessCountermodel20260919.repeatedCell_countable_additivity_fails_without_disjointness
