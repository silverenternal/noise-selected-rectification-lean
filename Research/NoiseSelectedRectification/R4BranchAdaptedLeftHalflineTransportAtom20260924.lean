import Mathlib
import Research.NoiseSelectedRectification.R4BranchAdaptedLeftHalflineMajorantAtom20260924

/-!
# Lebesgue transport for the R4 left-halfline scaling

This atom records the actual one-dimensional Lebesgue change of variables
needed after the left-halfline pointwise majorant.  If `s > 0`, the map
`u ↦ s⁻¹ * u` sends `Iic (s * a)` exactly onto `Iic a`, and its Jacobian is
`s⁻¹`.  The final declaration specializes the scale to
`s = L ^ (n / m)`, proving the algebraic identity which cancels the remote
contact power in the left majorant.  No contact-moment estimate or
display-(13) wrapper is asserted here.
-/

namespace VPSP.R4BranchAdaptedLeftHalflineTransportAtom20260924

noncomputable section

open MeasureTheory Set

/-- A positive scalar dilation carries the endpoint of a left halfline in the
expected direction. -/
theorem inv_mul_mem_Iic_iff {s a u : ℝ} (hs : 0 < s) :
    s⁻¹ * u ∈ Iic a ↔ u ∈ Iic (s * a) := by
  rw [mem_Iic, mem_Iic]
  exact inv_mul_le_iff₀ hs

/-- The indicator of a left-halfline integral transforms pointwise under a
positive dilation. -/
theorem indicator_comp_inv_mul_eq_indicator {f : ℝ → ℝ} {s a : ℝ} (hs : 0 < s) :
    (fun u : ℝ => (Iic a).indicator f (s⁻¹ * u)) =
      (Iic (s * a)).indicator (fun u : ℝ => f (s⁻¹ * u)) := by
  funext u
  by_cases hu : u ∈ Iic (s * a)
  · have hsu : s⁻¹ * u ∈ Iic a := (inv_mul_mem_Iic_iff hs).mpr hu
    simp [hu, hsu]
  · have hsu : s⁻¹ * u ∉ Iic a := fun h => hu ((inv_mul_mem_Iic_iff hs).mp h)
    simp [hu, hsu]

/-- Exact Lebesgue transport on a left halfline.  The equality uses the
unconditional Haar-integral substitution theorem, so it does not conceal an
integrability premise. -/
theorem integral_Iic_comp_inv_mul {f : ℝ → ℝ} {s a : ℝ} (hs : 0 < s) :
    (∫ y in Iic a, f y) = s⁻¹ * ∫ u in Iic (s * a), f (s⁻¹ * u) := by
  let g : ℝ → ℝ := (Iic a).indicator f
  have hcov := Measure.integral_comp_mul_left g s⁻¹
  have hsinv : |(s⁻¹)⁻¹| = s := by
    rw [inv_inv, abs_of_pos hs]
  rw [hsinv, smul_eq_mul] at hcov
  have hrewritten : (∫ u : ℝ, g (s⁻¹ * u)) =
      ∫ u in Iic (s * a), f (s⁻¹ * u) := by
    rw [indicator_comp_inv_mul_eq_indicator hs]
    rw [integral_indicator measurableSet_Iic]
  rw [hrewritten] at hcov
  rw [← integral_indicator measurableSet_Iic]
  change (∫ y : ℝ, g y) = _
  calc
    (∫ y : ℝ, g y) = s⁻¹ * (s * ∫ y : ℝ, g y) := by
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hs), one_mul]
    _ = s⁻¹ * ∫ u in Iic (s * a), f (s⁻¹ * u) := by rw [← hcov]

/-- The power scale dictated by the left R4 contact orders. -/
def leftPowerScale (L : ℝ) (m n : ℕ) : ℝ := L ^ ((n : ℝ) / (m : ℝ))

/-- At positive contact order, the left power scale is positive. -/
theorem leftPowerScale_pos {L : ℝ} {m n : ℕ} (hL : 0 < L) :
    0 < leftPowerScale L m n := by
  exact Real.rpow_pos_of_pos hL _

/-- The exact left-halfline substitution at the R4 contact-order scale.  It
is ready to be applied to the left majorant (or to that majorant times the
contact moment); no integrability hypothesis is inserted into this transport
identity. -/
theorem integral_Iic_comp_leftPowerScale {f : ℝ → ℝ} {L : ℝ} (m n : ℕ)
    (hL : 0 < L) :
    (∫ y in Iic (L / 2), f y) =
      (leftPowerScale L m n)⁻¹ *
        ∫ u in Iic (leftPowerScale L m n * (L / 2)),
          f ((leftPowerScale L m n)⁻¹ * u) := by
  exact integral_Iic_comp_inv_mul (leftPowerScale_pos hL)

/-- The `2m`-th power of the left scale is the required `2n`-th power of
the separation. -/
theorem leftPowerScale_pow {L : ℝ} {m n : ℕ} (hL : 0 < L) (hm : 0 < m) :
    leftPowerScale L m n ^ (2 * m) = L ^ (2 * n) := by
  unfold leftPowerScale
  rw [← Real.rpow_natCast]
  rw [← Real.rpow_mul hL.le]
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hm)
  have hexponent : (n : ℝ) / (m : ℝ) * ((2 * m : ℕ) : ℝ) =
      ((2 * n : ℕ) : ℝ) := by
    push_cast
    field_simp [hm0]
  rw [hexponent]
  rw [Real.rpow_natCast]

#print axioms inv_mul_mem_Iic_iff
#print axioms indicator_comp_inv_mul_eq_indicator
#print axioms integral_Iic_comp_inv_mul
#print axioms leftPowerScale_pos
#print axioms integral_Iic_comp_leftPowerScale
#print axioms leftPowerScale_pow

end

end VPSP.R4BranchAdaptedLeftHalflineTransportAtom20260924
