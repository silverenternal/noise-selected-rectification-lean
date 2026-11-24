import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Finite least-index allocation obstruction

Least-index disjointification of open physical chart sources preserves their
union, Borelness, and disjointness.  It does not preserve normal saturation.
This two-rectangle calculation is a kernel-checked finite witness for that
boundary.  It is intentionally independent of NSR-S data: it falsifies a
purported set-theoretic consequence of the disjointification operation itself.
-/

namespace VPSP.P2FiniteLeastIndexAllocationObstruction

open MeasureTheory Set

noncomputable section

/-- The first open source in the finite least-index example. -/
def U0 : Set (ℝ × ℝ) := Ioo (-2) 2 ×ˢ Ioo (-1) 1

/-- The second open source, with a larger normal window and a smaller base. -/
def U1 : Set (ℝ × ℝ) := Ioo (-1) 1 ×ˢ Ioo (-3) 3

/-- The second cell after allocating the overlap to the first source. -/
def D1 : Set (ℝ × ℝ) := U1 \ U0

/-- The literal zero fibre in these product coordinates. -/
def zeroFibre : Set (ℝ × ℝ) := univ ×ˢ ({0} : Set ℝ)

/-- `D1` has no point on its own literal zero slice. -/
theorem D1_inter_zeroFibre_eq_empty : D1 ∩ zeroFibre = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  intro z hz
  rcases hz with ⟨hzD, hz0⟩
  rcases hzD with ⟨hzU1, hznotU0⟩
  have hzsecond : z.2 = 0 := by simpa [zeroFibre] using hz0.2
  apply hznotU0
  constructor
  · change -2 < z.1 ∧ z.1 < 2
    exact ⟨by linarith [hzU1.1.1], by linarith [hzU1.1.2]⟩
  · change -1 < z.2 ∧ z.2 < 1
    rw [hzsecond]
    norm_num

/-- A nonempty open physical rectangle remains in `D1`; it lies above the
zero fibre and has therefore been detached from the second cell's own trace. -/
theorem upper_rectangle_subset_D1 :
    Ioo (-1) 1 ×ˢ Ioo 1 2 ⊆ D1 := by
  intro z hz
  refine ⟨?_, ?_⟩
  · exact ⟨hz.1, ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  · intro hzU0
    linarith [hz.2.1, hzU0.2.2]

/-- The surviving open rectangle has strictly positive planar volume. -/
theorem volume_upper_rectangle_pos :
    0 < volume (Ioo (-1) 1 ×ˢ Ioo 1 2 : Set (ℝ × ℝ)) := by
  rw [Measure.volume_eq_prod]
  simp only [Measure.prod_prod, Real.volume_Ioo]
  norm_num

/-- Consequently the allocated second cell has strictly positive physical
volume while its literal zero slice is empty. -/
theorem volume_D1_pos : 0 < volume D1 := by
  exact lt_of_lt_of_le volume_upper_rectangle_pos
    (measure_mono upper_rectangle_subset_D1)

end

end VPSP.P2FiniteLeastIndexAllocationObstruction

#print axioms VPSP.P2FiniteLeastIndexAllocationObstruction.D1_inter_zeroFibre_eq_empty
#print axioms VPSP.P2FiniteLeastIndexAllocationObstruction.upper_rectangle_subset_D1
#print axioms VPSP.P2FiniteLeastIndexAllocationObstruction.volume_upper_rectangle_pos
#print axioms VPSP.P2FiniteLeastIndexAllocationObstruction.volume_D1_pos
