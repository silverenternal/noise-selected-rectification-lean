import Mathlib
import Research.NoiseSelectedRectification.R4BranchAdaptedLeftRootNeighborhoodAtom20260924
import Research.NoiseSelectedRectification.R4BranchAdaptedRightRootNeighborhoodAtom20260924

/-!
# Disjoint shrinking root windows for the R4 algebraic kernel

When both contact orders are positive, the two order-adapted closed windows
around `0` and `L` are geometrically disjoint at separation `L ≥ 2`.  The
literal radius budget is proved first: each radius is strictly below one, so
their sum is strictly below `L`.  This file contains only this set geometry;
it supplies no integral, kernel-mass, normalizer, or `H` bound.
-/

namespace VPSP.R4BranchAdaptedRootWindowsDisjointAtom20260924

noncomputable section

open Set
open VPSP.R4BranchAdaptedLeftRootNeighborhoodAtom20260924
open VPSP.R4BranchAdaptedRightRootNeighborhoodAtom20260924

/-- With positive left and right contact orders, the left shrinking radius is
strictly less than one at separation at least two. -/
theorem leftRootRadius_lt_one {m n : ℕ} {L : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hL : 2 ≤ L) :
    leftRootRadius m n L < 1 := by
  unfold leftRootRadius
  apply Real.rpow_lt_one_of_one_lt_of_neg
  · linarith
  · have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    apply div_neg_of_neg_of_pos
    · linarith
    · exact hm'

/-- With positive left and right contact orders, the right shrinking radius is
strictly less than one at separation at least two. -/
theorem rightRootRadius_lt_one {m n : ℕ} {L : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hL : 2 ≤ L) :
    rightRootRadius m n L < 1 := by
  unfold rightRootRadius
  apply Real.rpow_lt_one_of_one_lt_of_neg
  · linarith
  · have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    apply div_neg_of_neg_of_pos
    · linarith
    · exact hn'

/-- The exact radius budget for the two closed root windows.  Strictness is
needed because a weak budget alone would allow their endpoints to meet. -/
theorem rootRadius_sum_lt_separation {m n : ℕ} {L : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hL : 2 ≤ L) :
    leftRootRadius m n L + rightRootRadius m n L < L := by
  have hleft : leftRootRadius m n L < 1 := leftRootRadius_lt_one hm hn hL
  have hright : rightRootRadius m n L < 1 := rightRootRadius_lt_one hm hn hL
  have hsum : leftRootRadius m n L + rightRootRadius m n L < 1 + 1 :=
    add_lt_add hleft hright
  linarith

/-- The requested weak radius budget, retained as a convenient consequence of
the strict closed-window separation. -/
theorem rootRadius_sum_le_separation {m n : ℕ} {L : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hL : 2 ≤ L) :
    leftRootRadius m n L + rightRootRadius m n L ≤ L :=
  (rootRadius_sum_lt_separation hm hn hL).le

/-- The right endpoint of the left window lies strictly before the left
endpoint of the right window. -/
theorem leftRootWindow_right_lt_rightRootWindow_left {m n : ℕ} {L : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hL : 2 ≤ L) :
    leftRootRadius m n L < L - rightRootRadius m n L := by
  have hsum : leftRootRadius m n L + rightRootRadius m n L < L :=
    rootRadius_sum_lt_separation hm hn hL
  linarith

/-- The two explicit closed R4 root windows are disjoint at `L ≥ 2` when both
contact orders are positive. -/
theorem disjoint_leftRootWindow_rightRootWindow {m n : ℕ} {L : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hL : 2 ≤ L) :
    Disjoint (leftRootWindow m n L) (rightRootWindow m n L) := by
  apply Set.disjoint_left.2
  intro y hyLeft hyRight
  have hyLeftUpper : y ≤ leftRootRadius m n L := hyLeft.2
  have hyRightLower : L - rightRootRadius m n L ≤ y := hyRight.1
  have hgap : leftRootRadius m n L < L - rightRootRadius m n L :=
    leftRootWindow_right_lt_rightRootWindow_left hm hn hL
  linarith

#print axioms leftRootRadius_lt_one
#print axioms rightRootRadius_lt_one
#print axioms rootRadius_sum_lt_separation
#print axioms rootRadius_sum_le_separation
#print axioms leftRootWindow_right_lt_rightRootWindow_left
#print axioms disjoint_leftRootWindow_rightRootWindow

end
end VPSP.R4BranchAdaptedRootWindowsDisjointAtom20260924
