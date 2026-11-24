import Research.NoiseSelectedRectification.GaussianRadialTwist

/-!
# Product-norm versus Euclidean-energy bridge in the planar model

Mathlib equips `ℝ × ℝ` with the product max norm.  The transport energy in the
radial-twist argument is instead the Euclidean square `x²+y²`, represented by
`radiusSquared`.  These norms are equivalent but not identical.  The explicit
inequalities below prevent an `Lp` statement for the product norm from being
silently read as an exact Euclidean-energy identity.
-/

namespace VPSP.PlanarEnergyNormBridge

open VPSP.GaussianRadialTwist

/-- Squared product max norm is bounded by the Euclidean squared radius. -/
theorem productNormSq_le_radiusSquared (z : ℝ × ℝ) :
    ‖z‖ ^ 2 ≤ radiusSquared z := by
  rcases le_total |z.1| |z.2| with hxy | hyx
  · simp only [Prod.norm_def, Real.norm_eq_abs]
    rw [max_eq_right hxy]
    unfold radiusSquared
    nlinarith [sq_nonneg z.1, sq_abs z.2]
  · simp only [Prod.norm_def, Real.norm_eq_abs]
    rw [max_eq_left hyx]
    unfold radiusSquared
    nlinarith [sq_abs z.1, sq_nonneg z.2]

/-- Euclidean squared radius is at most twice the squared product max norm. -/
theorem radiusSquared_le_two_productNormSq (z : ℝ × ℝ) :
    radiusSquared z ≤ 2 * ‖z‖ ^ 2 := by
  have hx : |z.1| ≤ ‖z‖ := by
    simp [Prod.norm_def, Real.norm_eq_abs]
  have hy : |z.2| ≤ ‖z‖ := by
    simp [Prod.norm_def, Real.norm_eq_abs]
  have hnorm : 0 ≤ ‖z‖ := norm_nonneg z
  have hxsq : z.1 ^ 2 ≤ ‖z‖ ^ 2 := by
    nlinarith [sq_abs z.1, abs_nonneg z.1]
  have hysq : z.2 ^ 2 ≤ ‖z‖ ^ 2 := by
    nlinarith [sq_abs z.2, abs_nonneg z.2]
  unfold radiusSquared
  linarith

/-- The two squared energies differ by at most the sharp dimension-two
factor.  This is an equivalence statement, not an isometry claim. -/
theorem planarEnergy_equivalent (z : ℝ × ℝ) :
    ‖z‖ ^ 2 ≤ radiusSquared z ∧ radiusSquared z ≤ 2 * ‖z‖ ^ 2 :=
  ⟨productNormSq_le_radiusSquared z, radiusSquared_le_two_productNormSq z⟩

end VPSP.PlanarEnergyNormBridge

#print axioms VPSP.PlanarEnergyNormBridge.productNormSq_le_radiusSquared
#print axioms VPSP.PlanarEnergyNormBridge.radiusSquared_le_two_productNormSq
#print axioms VPSP.PlanarEnergyNormBridge.planarEnergy_equivalent
