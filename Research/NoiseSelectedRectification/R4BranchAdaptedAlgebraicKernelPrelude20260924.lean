import Mathlib
import Research.NoiseSelectedRectification.R4BranchAdaptedCanonicalGeometryAtom

/-!
# R4 branch-adapted algebraic-kernel prelude

This is the pointwise producer shared by the manuscript's contact-relative
moment display (13).  It deliberately stops before Lebesgue integrability,
root-neighbourhood lower bounds, or a uniform relative-moment estimate.
-/

namespace VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924

noncomputable section

/-- The literal rescaled two-contact kernel used in the R4 manuscript. -/
def h (m n : ℕ) (l y : ℝ) : ℝ :=
  Real.exp (-(y ^ (2 * m) * (y - l) ^ (2 * n)) / 2)

/-- The literal kernel is nonnegative. -/
theorem h_nonneg (m n : ℕ) (l y : ℝ) : 0 ≤ h m n l y := by
  exact Real.exp_nonneg _

/-- Simultaneously reflecting the coordinate and separation preserves the
literal kernel.  This is the pointwise part of the reduction to `l ≥ 0`. -/
theorem h_reflect (m n : ℕ) (l y : ℝ) : h m n (-l) (-y) = h m n l y := by
  unfold h
  congr 1
  have hy : (-y : ℝ) ^ (2 * m) = y ^ (2 * m) := by
    rw [Even.neg_pow ⟨m, by omega⟩]
  have hyl : (-y - -l : ℝ) ^ (2 * n) = (y - l) ^ (2 * n) := by
    rw [show (-y - -l : ℝ) = -(y - l) by ring]
    rw [Even.neg_pow ⟨n, by omega⟩]
  rw [hy, hyl]

/-- The selected physical contact has the exact distance used by the
branch-adapted Hölder comparison. -/
theorem scaled_nearestContact_distance {δ l y : ℝ} (hδ : 0 ≤ δ) :
    |δ * y - δ * R4BranchAdaptedCanonicalGeometryAtom.nearestContact l y| =
      δ * R4BranchAdaptedCanonicalGeometryAtom.twoContactDistance l y := by
  exact R4BranchAdaptedCanonicalGeometryAtom.abs_scaled_sub_scaled_nearestContact hδ

#print axioms h_nonneg
#print axioms h_reflect
#print axioms scaled_nearestContact_distance

end

end VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924
