import Mathlib
import Research.NoiseSelectedRectification.R4BranchAdaptedCanonicalGeometryAtom
import Research.NoiseSelectedRectification.R4BranchAdaptedRightHalflineMajorantAtom20260924

/-!
# R4 branch-adapted right-halfline weighted majorant atom

This is the pointwise weighted counterpart of the right-halfline kernel
majorant for display (13).  On the right midpoint halfline the literal
nearest-contact distance is the displacement from the right contact.  The
kernel majorant keeps the corresponding order `n` on that displacement and
the swapped, frozen order `m` at the left contact.

It deliberately contains no integral, integrability, moment, normalizer, or
display-(13) conclusion.
-/

namespace VPSP.R4BranchAdaptedRightHalflineWeightedMajorantAtom20260924

noncomputable section

open VPSP.R4BranchAdaptedCanonicalGeometryAtom
open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924
open VPSP.R4BranchAdaptedRightHalflineMajorantAtom20260924

/-- On the right midpoint halfline, the right contact realizes the literal
nearest-contact distance.  The midpoint tie has the same distance at both
contacts, so the weak halfline is retained. -/
theorem twoContactDistance_eq_abs_sub_on_right {L y : ℝ} (hL : 0 < L)
    (hy : L / 2 ≤ y) : twoContactDistance L y = |y - L| := by
  unfold twoContactDistance
  apply min_eq_right
  have hs : (y - L) ^ 2 ≤ y ^ 2 := by
    nlinarith
  have habs : |y - L| ≤ |y| := by
    exact (sq_le_sq₀ (abs_nonneg (y - L)) (abs_nonneg y)).mp (by simpa [sq_abs] using hs)
  exact habs

/-- On the right midpoint halfline, the display-(13) nearest-distance weight
times the literal kernel is pointwise bounded by the right-root weighted
majorant.  `α` is a real exponent, matching the manuscript's Hölder range;
no use of its range is needed for this pointwise inequality. -/
theorem weighted_h_le_right_halfline_majorant {m n : ℕ} {α L y : ℝ}
    (hL : 0 < L) (hy : L / 2 ≤ y) :
    twoContactDistance L y ^ α * h m n L y ≤
      |y - L| ^ α *
        Real.exp (-((y - L) ^ (2 * n) * (L / 2) ^ (2 * m)) / 2) := by
  rw [twoContactDistance_eq_abs_sub_on_right hL hy]
  exact mul_le_mul_of_nonneg_left (h_le_right_halfline_majorant hL hy)
    (Real.rpow_nonneg (abs_nonneg (y - L)) α)

#print axioms twoContactDistance_eq_abs_sub_on_right
#print axioms weighted_h_le_right_halfline_majorant

end

end VPSP.R4BranchAdaptedRightHalflineWeightedMajorantAtom20260924
