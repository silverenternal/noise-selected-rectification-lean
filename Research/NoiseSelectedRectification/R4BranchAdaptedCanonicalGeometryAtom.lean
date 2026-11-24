import Mathlib

/-!
# Branch-adapted two-contact geometry

This module formalizes the exact pointwise geometry behind the nearest-contact
weight in the scalar R4 branch-adapted canonical law.  It contains no kernel
integrals, Holder estimate, normalization, total-variation bound, asymptotic,
or claim about the manuscript theorem.
-/

namespace VPSP.R4BranchAdaptedCanonicalGeometryAtom

noncomputable section

/-- Distance from `y` to the nearer of the two scaled contacts `0` and `l`. -/
def twoContactDistance (l y : ℝ) : ℝ := min |y| |y - l|

/-- The nearest-contact selector, with the tie assigned to the zero contact. -/
def nearestContact (l y : ℝ) : ℝ :=
  if |y| ≤ |y - l| then 0 else l

/-- The selected scaled contact realizes the literal minimum distance. -/
theorem abs_sub_nearestContact (l y : ℝ) :
    |y - nearestContact l y| = twoContactDistance l y := by
  unfold nearestContact twoContactDistance
  split_ifs with h
  · simp [min_eq_left h]
  · have h' : |y - l| ≤ |y| := le_of_lt (lt_of_not_ge h)
    simp [min_eq_right h']

/-- Simultaneous coordinate and contact scaling preserves the distance up to
its absolute scale factor. -/
theorem twoContactDistance_scale (δ l y : ℝ) :
    twoContactDistance (δ * l) (δ * y) = |δ| * twoContactDistance l y := by
  unfold twoContactDistance
  rw [show δ * y - δ * l = δ * (y - l) by ring]
  rw [abs_mul, abs_mul]
  by_cases h : |y| ≤ |y - l|
  · rw [min_eq_left h]
    exact min_eq_left (mul_le_mul_of_nonneg_left h (abs_nonneg δ))
  · have h' : |y - l| ≤ |y| := le_of_lt (lt_of_not_ge h)
    rw [min_eq_right h']
    exact min_eq_right (mul_le_mul_of_nonneg_left h' (abs_nonneg δ))

/-- With a nonnegative physical scale, the selected physical contact is at
exactly `δ` times the nearest scaled distance. -/
theorem abs_scaled_sub_scaled_nearestContact {δ l y : ℝ} (hδ : 0 ≤ δ) :
    |δ * y - δ * nearestContact l y| = δ * twoContactDistance l y := by
  rw [show δ * y - δ * nearestContact l y = δ * (y - nearestContact l y) by ring]
  rw [abs_mul, abs_of_nonneg hδ, abs_sub_nearestContact]

/-- If `τ = δ l`, the selector's physical value lies in `{0, τ}`. -/
theorem scaled_nearestContact_eq_zero_or_tau {δ l y τ : ℝ} (hτ : τ = δ * l) :
    δ * nearestContact l y = 0 ∨ δ * nearestContact l y = τ := by
  unfold nearestContact
  split_ifs with h
  · exact Or.inl (by ring)
  · right
    rw [hτ]

#print axioms abs_sub_nearestContact
#print axioms twoContactDistance_scale
#print axioms abs_scaled_sub_scaled_nearestContact
#print axioms scaled_nearestContact_eq_zero_or_tau

end

end VPSP.R4BranchAdaptedCanonicalGeometryAtom
