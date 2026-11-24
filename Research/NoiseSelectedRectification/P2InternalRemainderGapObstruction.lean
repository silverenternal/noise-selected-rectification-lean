import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Research.NoiseSelectedRectification.P2NearLevelGapCounterexample

/-!
# Internal allocated-remainder gap obstruction

An open first source can own the entire zero fibre while its normal width is
fixed only locally.  Allocating the universal second source after it leaves a
positive-volume internal cell with an empty own trace.  The existing escaping
low-energy channel lies in that cell, so allocation and near-level membership
alone cannot give it either a uniform residual gap or Lebesgue-a.e. nullity.

This is a set-theoretic model coupled to a smooth residual; it is not claimed
to instantiate every NSR-S hypothesis.
-/

namespace VPSP.P2InternalRemainderGapObstruction

open MeasureTheory Set
open VPSP.P2NearLevelGapCounterexample

noncomputable section

/-- First open source: a fixed local normal tube around the zero fibre. -/
def U0 : Set (ℝ × ℝ) := gapOnlyHalfNormalStrip

/-- Second open source, covering the ambient product space. -/
def U1 : Set (ℝ × ℝ) := univ

/-- The second least-index cell is the internal off-tube remainder. -/
def D1 : Set (ℝ × ℝ) := U1 \ U0

theorem D1_eq_compl_strip : D1 = (gapOnlyHalfNormalStrip)ᶜ := by
  ext p
  simp [D1, U1, U0]

/-- Every allocated second-cell point is outside the first source's tube. -/
theorem mem_D1_iff_not_mem_strip (p : ℝ × ℝ) :
    p ∈ D1 ↔ p ∉ gapOnlyHalfNormalStrip := by
  simp [D1, U1, U0]

/-- The second cell has no literal zero-fibre point of its own. -/
theorem D1_inter_gapOnlyZeroFibre_eq_empty : D1 ∩ gapOnlyZeroFibre = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  intro p hp
  have hpzero : p.2 = 0 := hp.2
  have hpD : p ∈ D1 := hp.1
  have hpnot : p ∉ gapOnlyHalfNormalStrip := (mem_D1_iff_not_mem_strip p).mp hpD
  apply hpnot
  simp [gapOnlyHalfNormalStrip, hpzero]

/-- A positive-volume rectangle is retained by the internal second cell. -/
theorem upper_rectangle_subset_D1 :
    Ioo (0 : ℝ) 1 ×ˢ Ioo (1 : ℝ) 2 ⊆ D1 := by
  intro p hp
  apply (mem_D1_iff_not_mem_strip p).mpr
  simp only [gapOnlyHalfNormalStrip, mem_setOf_eq]
  have hy : (1 : ℝ) ≤ |p.2| := by
    rw [abs_of_nonneg (by linarith [hp.2.1])]
    linarith [hp.2.1]
  linarith

theorem volume_D1_pos : 0 < volume D1 := by
  have hrect : 0 < volume (Ioo (0 : ℝ) 1 ×ˢ Ioo (1 : ℝ) 2 : Set (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    simp only [Measure.prod_prod, Real.volume_Ioo]
    norm_num
  exact lt_of_lt_of_le hrect (measure_mono upper_rectangle_subset_D1)

/-- The existing smooth low-energy escape channel is entirely internal to the
second allocated cell. -/
theorem escapingSequence_mem_D1 (n : ℕ) : gapOnlyEscapingSequence n ∈ D1 :=
  (mem_D1_iff_not_mem_strip _).mpr
    (gapOnlyEscapingSequence_not_mem_gapOnlyHalfNormalStrip n)

/-- No uniform positive residual gap follows on the internal cell. -/
theorem no_positive_residual_gap_on_D1 :
    ¬ ∃ delta : ℝ, 0 < delta ∧ ∀ p : ℝ × ℝ,
      p ∈ D1 → delta ≤ |gapOnlyForward p| := by
  rintro ⟨delta, hdelta, hgap⟩
  obtain ⟨n, hnoutside, hnsmall⟩ :=
    exists_gapOnly_near_level_outside_halfNormalStrip hdelta
  have hnD : gapOnlyEscapingSequence n ∈ D1 :=
    (mem_D1_iff_not_mem_strip _).mpr hnoutside
  exact (not_lt_of_ge (hgap _ hnD)) hnsmall

end
end VPSP.P2InternalRemainderGapObstruction

#print axioms VPSP.P2InternalRemainderGapObstruction.D1_inter_gapOnlyZeroFibre_eq_empty
#print axioms VPSP.P2InternalRemainderGapObstruction.volume_D1_pos
#print axioms VPSP.P2InternalRemainderGapObstruction.escapingSequence_mem_D1
#print axioms VPSP.P2InternalRemainderGapObstruction.no_positive_residual_gap_on_D1
