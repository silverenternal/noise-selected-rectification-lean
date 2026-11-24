import Mathlib
import Research.NoiseSelectedRectification.R4BranchAdaptedLeftHalflineMajorantAtom20260924
import Research.NoiseSelectedRectification.R4BranchAdaptedLeftTransformedMajorantAtom20260924

/-!
# Weighted left-halfline majorant for R4 display (13)

This atom adds precisely the nearest-contact weight required by display (13).
It remains pointwise: there is no integral, moment, change of variables, or
normalizer conclusion.
-/

namespace VPSP.R4BranchAdaptedLeftWeightedHalflineMajorantAtom20260924

noncomputable section

open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924
open VPSP.R4BranchAdaptedCanonicalGeometryAtom
open VPSP.R4BranchAdaptedLeftHalflineMajorantAtom20260924
open VPSP.R4BranchAdaptedLeftHalflineTransportAtom20260924
open VPSP.R4BranchAdaptedLeftTransformedMajorantAtom20260924

/-- The fixed weighted profile after the left-contact scaling. -/
def leftWeightedTransformedProfile (m n : ℕ) (α u : ℝ) : ℝ :=
  |u| ^ α * leftTransformedMajorant m n u

/-- On the left midpoint halfline, multiplying by the nonnegative nearest
contact weight preserves the frozen-remote-contact majorant. -/
theorem nearestContact_rpow_mul_h_le_leftWeightedMajorant
    {m n : ℕ} {α L y : ℝ} (hL : 0 < L) (hy : y ≤ L / 2) :
    twoContactDistance L y ^ α * h m n L y ≤
      |y| ^ α * Real.exp (-(y ^ (2 * m) * (L / 2) ^ (2 * n)) / 2) := by
  rw [twoContactDistance_eq_abs_on_left hL hy]
  exact mul_le_mul_of_nonneg_left (h_le_left_halfline_majorant hL hy)
    (Real.rpow_nonneg (abs_nonneg y) α)

/-- Under `u = L^(n/m)y`, the complete weighted left majorant has the fixed
profile after multiplication by the exact scale factor `s^α`. -/
theorem scaled_nearestContact_rpow_mul_h_le_leftWeightedTransformedProfile
    {m n : ℕ} {α L u : ℝ} (hL : 0 < L) (hm : 0 < m)
    (hu : u ≤ leftPowerScale L m n * (L / 2)) :
    leftPowerScale L m n ^ α *
        (twoContactDistance L ((leftPowerScale L m n)⁻¹ * u) ^ α *
          h m n L ((leftPowerScale L m n)⁻¹ * u)) ≤
      leftWeightedTransformedProfile m n α u := by
  let s := leftPowerScale L m n
  have hs : 0 < s := leftPowerScale_pos hL
  have hy : s⁻¹ * u ≤ L / 2 := by
    exact (inv_mul_mem_Iic_iff hs).mpr hu
  have hmajorant :=
    nearestContact_rpow_mul_h_le_leftWeightedMajorant (m := m) (n := n)
      (α := α) hL hy
  have hdistance : twoContactDistance L (s⁻¹ * u) ^ α = s⁻¹ ^ α * |u| ^ α := by
    rw [twoContactDistance_eq_abs_on_left hL hy, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hs.le),
      Real.mul_rpow (inv_nonneg.mpr hs.le) (abs_nonneg u)]
  have hscale : s ^ α * s⁻¹ ^ α = 1 := by
    rw [← Real.mul_rpow hs.le (inv_nonneg.mpr hs.le), mul_inv_cancel₀ (ne_of_gt hs),
      Real.one_rpow]
  have hweight : s ^ α * |s⁻¹ * u| ^ α = |u| ^ α := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hs.le),
      Real.mul_rpow (inv_nonneg.mpr hs.le) (abs_nonneg u), ← mul_assoc, hscale,
      one_mul]
  have hprofile :
      Real.exp
          (-((s⁻¹ * u) ^ (2 * m) * (L / 2) ^ (2 * n)) / 2) =
        leftTransformedMajorant m n u := by
    simpa only [s] using left_majorant_scaled_eq_transformed (m := m) (n := n) hL hm
  unfold leftWeightedTransformedProfile
  calc
    s ^ α * (twoContactDistance L (s⁻¹ * u) ^ α * h m n L (s⁻¹ * u)) ≤
        s ^ α * (|s⁻¹ * u| ^ α *
          Real.exp (-((s⁻¹ * u) ^ (2 * m) * (L / 2) ^ (2 * n)) / 2)) := by
      apply mul_le_mul_of_nonneg_left
      · exact hmajorant
      · exact Real.rpow_nonneg hs.le α
    _ = |u| ^ α *
        Real.exp (-((s⁻¹ * u) ^ (2 * m) * (L / 2) ^ (2 * n)) / 2) := by
      rw [← mul_assoc, hweight]
    _ = |u| ^ α * leftTransformedMajorant m n u := by rw [hprofile]

#print axioms nearestContact_rpow_mul_h_le_leftWeightedMajorant
#print axioms scaled_nearestContact_rpow_mul_h_le_leftWeightedTransformedProfile

end

end VPSP.R4BranchAdaptedLeftWeightedHalflineMajorantAtom20260924
