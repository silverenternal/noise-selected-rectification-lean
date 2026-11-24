import Mathlib
import Research.NoiseSelectedRectification.R4BranchAdaptedAlgebraicKernelPrelude20260924
import Research.NoiseSelectedRectification.R4BranchAdaptedLeftHalflineMajorantAtom20260924

/-!
# R4 branch-adapted right-halfline majorant atom

Reflection about the two contacts transports the left midpoint majorant to
the right midpoint halfline.  The transport exchanges the contact orders:
the right-root displacement carries order `n`, while the frozen left contact
carries order `m`.  This is pointwise only: it states no change of variables,
restricted integral, normalizer bound, or display-(13) conclusion.
-/

namespace VPSP.R4BranchAdaptedRightHalflineMajorantAtom20260924

noncomputable section

open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924
open VPSP.R4BranchAdaptedLeftHalflineMajorantAtom20260924

/-- Reflecting through the midpoint exchanges the two contact orders.  The
second step is the R4 simultaneous sign reflection at the translated pair. -/
theorem h_midpoint_reflect_swap (m n : ℕ) (L y : ℝ) :
    h m n L y = h n m L (L - y) := by
  calc
    h m n L y = h n m (-L) (y - L) := by
      unfold h
      congr 1
      have hy : (y - L - -L : ℝ) ^ (2 * m) = y ^ (2 * m) := by ring
      rw [hy]
      ring
    _ = h n m L (L - y) := by
      simpa only [neg_sub] using
        h_reflect n m L (L - y)

/-- On the right midpoint halfline, the literal kernel is bounded by the
second-contact exponential with the left contact frozen at `L / 2`. -/
theorem h_le_right_halfline_majorant {m n : ℕ} {L y : ℝ} (hL : 0 < L)
    (hy : L / 2 ≤ y) :
    h m n L y ≤ Real.exp (-((y - L) ^ (2 * n) * (L / 2) ^ (2 * m)) / 2) := by
  have hleft : L - y ≤ L / 2 := by linarith
  have hmajorant := h_le_left_halfline_majorant (m := n) (n := m)
    (L := L) (y := L - y) hL hleft
  have heven : Even (2 * n) := ⟨n, by omega⟩
  calc
    h m n L y = h n m L (L - y) := h_midpoint_reflect_swap m n L y
    _ ≤ Real.exp (-((L - y) ^ (2 * n) * (L / 2) ^ (2 * m)) / 2) := hmajorant
    _ = Real.exp (-((y - L) ^ (2 * n) * (L / 2) ^ (2 * m)) / 2) := by
      rw [show (L - y : ℝ) = -(y - L) by ring, heven.neg_pow]

#print axioms h_midpoint_reflect_swap
#print axioms h_le_right_halfline_majorant

end

end VPSP.R4BranchAdaptedRightHalflineMajorantAtom20260924
