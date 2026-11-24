import Mathlib
import Research.NoiseSelectedRectification.R4BranchAdaptedAlgebraicKernelPrelude20260924
import Research.NoiseSelectedRectification.R4CoalescingVoronoiHalfspaceAtom20260919

/-!
# R4 branch-adapted left-halfline majorant atom

For a positive separation `L`, the left Voronoi halfline is exactly the
zero-contact branch.  On that halfline the other contact is at least `L / 2`
away, which gives the literal algebraic kernel its order-sensitive exponential
majorant.  This is pointwise only: no substitution, restricted integral,
normalizer lower bound, or display-(13) conclusion is asserted here.
-/

namespace VPSP.R4BranchAdaptedLeftHalflineMajorantAtom20260924

noncomputable section

open VPSP.R4BranchAdaptedCanonicalGeometryAtom
open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924
open VPSP.R4CoalescingVoronoiHalfspaceAtom

/-- On the left midpoint halfline, the zero contact realizes the nearest
distance. -/
theorem twoContactDistance_eq_abs_on_left {L y : ℝ} (hL : 0 < L)
    (hy : y ≤ L / 2) : twoContactDistance L y = |y| := by
  unfold twoContactDistance
  exact min_eq_left ((left_branch_iff_halfspace hL).mpr hy)

/-- On the left midpoint halfline, the distance to the other contact is at
least half the separation. -/
theorem half_separation_le_abs_sub_on_left {L y : ℝ} (_hL : 0 < L)
    (hy : y ≤ L / 2) : L / 2 ≤ |y - L| := by
  have habs : -(y - L) ≤ |y - L| := neg_le_abs (y - L)
  linarith

/-- The even power at the remote contact retains the exact half-separation
lower bound. -/
theorem half_separation_even_pow_le_remote_even_pow {n : ℕ} {L y : ℝ}
    (hL : 0 < L) (hy : y ≤ L / 2) :
    (L / 2) ^ (2 * n) ≤ (y - L) ^ (2 * n) := by
  have hhalf : 0 ≤ L / 2 := by linarith
  have habs := half_separation_le_abs_sub_on_left hL hy
  have hpow : (L / 2) ^ (2 * n) ≤ |y - L| ^ (2 * n) :=
    pow_le_pow_left₀ hhalf habs _
  have heven : Even (2 * n) := ⟨n, by omega⟩
  calc
    (L / 2) ^ (2 * n) ≤ |y - L| ^ (2 * n) := hpow
    _ = |(y - L) ^ (2 * n)| := (abs_pow (y - L) (2 * n)).symm
    _ = (y - L) ^ (2 * n) := abs_of_nonneg (heven.pow_nonneg (y - L))

/-- On the left midpoint halfline, the literal kernel is bounded by the
zero-contact exponential with the remote contact frozen at `L / 2`. -/
theorem h_le_left_halfline_majorant {m n : ℕ} {L y : ℝ} (hL : 0 < L)
    (hy : y ≤ L / 2) :
    h m n L y ≤ Real.exp (-(y ^ (2 * m) * (L / 2) ^ (2 * n)) / 2) := by
  apply Real.exp_le_exp.mpr
  have hremote := half_separation_even_pow_le_remote_even_pow (n := n) hL hy
  have heven : Even (2 * m) := ⟨m, by omega⟩
  have hzero : 0 ≤ y ^ (2 * m) := heven.pow_nonneg y
  nlinarith [mul_le_mul_of_nonneg_left hremote hzero]

#print axioms twoContactDistance_eq_abs_on_left
#print axioms half_separation_le_abs_sub_on_left
#print axioms half_separation_even_pow_le_remote_even_pow
#print axioms h_le_left_halfline_majorant

end

end VPSP.R4BranchAdaptedLeftHalflineMajorantAtom20260924
