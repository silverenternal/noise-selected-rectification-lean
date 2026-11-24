import Mathlib
import Research.NoiseSelectedRectification.R4CompactPointwiseDomination20260924
import Research.NoiseSelectedRectification.R4CompactSeparationEnvelopeIntegrability20260924

/-!
# Compact-separation domination by the three-piece R4 envelope

For `0 ≤ L ≤ 2`, this module combines the three pointwise compact-cylinder
estimates with the explicit envelope.  Its only analytic consequence is the
Lebesgue integrability of that literal weighted kernel.
-/

namespace VPSP.R4CompactEnvelopeDomination20260924

noncomputable section

open MeasureTheory Set
open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924
open VPSP.R4CompactPointwiseDomination20260924
open VPSP.R4CompactSeparationEnvelopeIntegrability20260924

/-- On the compact separation cylinder, the three-piece envelope dominates
the literal weighted R4 kernel pointwise. -/
theorem abs_rpow_mul_h_le_compactEnvelope {m n : ℕ} {α L y : ℝ} (hα : 0 ≤ α)
    (hL0 : 0 ≤ L) (hL2 : L ≤ 2) :
    |y| ^ α * h m n L y ≤ compactEnvelope m n α y := by
  by_cases hleft : y < -1
  · have htail := abs_rpow_mul_h_le_left_compact_tail (m := m) (n := n)
      (α := α) hL0 hleft
    have hnotright : ¬ 3 < y := by linarith
    simpa [compactEnvelope, compactMiddleEnvelope, compactLeftEnvelope,
      compactRightEnvelope, hleft, show ¬ y ∈ Icc (-1 : ℝ) 3 by
        simp only [mem_Icc, not_and_or]
        exact Or.inl (not_le.mpr hleft), hnotright] using htail
  · by_cases hmiddle : y ∈ Icc (-1 : ℝ) 3
    · have hmid := abs_rpow_mul_h_le_three_rpow_on_compact (m := m) (n := n)
        (α := α) hα hL0 hL2 hmiddle
      have hnleft : ¬ y ∈ Iio (-1 : ℝ) := by
        exact not_lt.mpr hmiddle.1
      have hnright : ¬ y ∈ Ioi (3 : ℝ) := by
        exact not_lt.mpr hmiddle.2
      simpa [compactEnvelope, compactMiddleEnvelope, compactLeftEnvelope,
        compactRightEnvelope, hmiddle, hnleft, hnright] using hmid
    · have hright : 3 < y := by
        by_contra hnotright
        apply hmiddle
        exact ⟨le_of_not_gt hleft, le_of_not_gt hnotright⟩
      have htail := abs_rpow_mul_h_le_right_compact_tail (m := m) (n := n)
        (α := α) hL2 hright
      have htail' : |y| ^ α * h m n L y ≤
          |y| ^ α * Real.exp (-(y ^ (2 * (m + n)) /
            (2 * 3 ^ (2 * n)))) := by
        simpa only [neg_div] using htail
      have hnleft : ¬ y < -1 := by linarith
      simpa [compactEnvelope, compactMiddleEnvelope, compactLeftEnvelope,
        compactRightEnvelope, hmiddle, hnleft, hright] using htail'

/-- The compact-cylinder weighted kernel is integrable, by domination by the
already integrable explicit envelope. -/
theorem integrable_abs_rpow_mul_h_of_compact_separation {m n : ℕ} {α L : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hα : 0 ≤ α) (hL0 : 0 ≤ L) (hL2 : L ≤ 2) :
    Integrable (fun y : ℝ => |y| ^ α * h m n L y) volume := by
  apply Integrable.mono' (integrable_compactEnvelope hm hn hα)
  · apply Continuous.aestronglyMeasurable
    unfold h
    fun_prop
  · filter_upwards [] with y
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · exact abs_rpow_mul_h_le_compactEnvelope hα hL0 hL2
    · exact mul_nonneg (Real.rpow_nonneg (abs_nonneg y) α) (h_nonneg m n L y)

#print axioms abs_rpow_mul_h_le_compactEnvelope
#print axioms integrable_abs_rpow_mul_h_of_compact_separation

end

end VPSP.R4CompactEnvelopeDomination20260924
