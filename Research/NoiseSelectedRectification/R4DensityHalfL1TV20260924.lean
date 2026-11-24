import Mathlib

/-!
# R4 explicit Lebesgue density half-L1 functional
-/
namespace VPSP.R4DensityHalfL1TV20260924
noncomputable section
open MeasureTheory

/-- Half the Lebesgue `L¹` discrepancy of two real densities. This is a
reference-density functional, not by itself a setwise-TV identification. -/
def r4DensityTV (p q : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ y : ℝ, ‖p y - q y‖

/-- An `L¹` density bound transfers exactly to the half-L1 functional. -/
theorem r4DensityTV_le_half_l1 {p q : ℝ → ℝ} {B : ℝ}
    (h : (∫ y : ℝ, ‖p y - q y‖) ≤ B) :
    r4DensityTV p q ≤ B / 2 := by
  unfold r4DensityTV
  calc
    (1 / 2 : ℝ) * ∫ y : ℝ, ‖p y - q y‖ ≤ (1 / 2 : ℝ) * B :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = B / 2 := by ring

/-- The normalized-density L1 form `2θ/(1-θ)` gives the density half-L1
bound `θ/(1-θ)`. -/
theorem r4DensityTV_le_theta_div_one_sub_theta {p q : ℝ → ℝ} {θ : ℝ}
    (h : (∫ y : ℝ, ‖p y - q y‖) ≤ 2 * θ / (1 - θ)) :
    r4DensityTV p q ≤ θ / (1 - θ) := by
  calc
    r4DensityTV p q ≤ (2 * θ / (1 - θ)) / 2 := r4DensityTV_le_half_l1 h
    _ = θ / (1 - θ) := by ring

#print axioms r4DensityTV_le_half_l1
#print axioms r4DensityTV_le_theta_div_one_sub_theta
end
end VPSP.R4DensityHalfL1TV20260924
