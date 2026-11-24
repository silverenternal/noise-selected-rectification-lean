import Research.NoiseSelectedRectification.GaussianRadialTwistDifferential

/-!
# Quantitative scalar bounds on the radial-twist injective core

These lemmas certify the scalar budget used by `LAW_BASED_CAUSTIC_BRIDGE.md`.
They do not yet turn the budget into an operator-norm estimate for the full
Jacobian or prove global injectivity of the straight interpolation.
-/

namespace VPSP.RadialTwistCoreBounds

open VPSP.GaussianRadialTwistDifferential

noncomputable section

/-- On the core `r ≤ 4 + α / |κ|`, the affine twist angle has magnitude at
most `α`, provided the small-amplitude condition `4|κ| ≤ α` holds. -/
theorem affineProfile_abs_le_on_core
    {κ α r : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hr0 : 0 ≤ r)
    (hr : r ≤ 4 + α / |κ|) :
    |affineProfile κ r| ≤ α := by
  have habsκ : 0 < |κ| := abs_pos.mpr hκ
  have hfour : 4 ≤ α / |κ| := by
    rw [le_div_iff₀ habsκ]
    simpa [mul_comm] using hκsmall
  have hdelta : |r - 4| ≤ α / |κ| := by
    rw [abs_le]
    constructor <;> linarith
  unfold affineProfile
  rw [abs_mul]
  calc
    |κ| * |r - 4| ≤ |κ| * (α / |κ|) :=
      mul_le_mul_of_nonneg_left hdelta (abs_nonneg κ)
    _ = α := by field_simp

/-- The radial derivative coefficient `2|κ|r` is at most `4α` on the same
core. This is the second scalar term entering the Jacobian perturbation. -/
theorem radialDerivativeCoefficient_le_on_core
    {κ α r : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hr : r ≤ 4 + α / |κ|) :
    2 * |κ| * r ≤ 4 * α := by
  have habsκ : 0 < |κ| := abs_pos.mpr hκ
  have hmul : |κ| * r ≤ |κ| * (4 + α / |κ|) :=
    mul_le_mul_of_nonneg_left hr (abs_nonneg κ)
  have hsimplify : |κ| * (4 + α / |κ|) = 4 * |κ| + α := by
    field_simp
  rw [hsimplify] at hmul
  nlinarith

/-- Combined angle-plus-radial scalar perturbation budget. The subsequent
matrix/operator-norm step must account for the trigonometric factors rather
than treating this scalar estimate as an injectivity theorem. -/
theorem combinedCoreBudget
    {κ α r : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hr0 : 0 ≤ r)
    (hr : r ≤ 4 + α / |κ|) :
    |affineProfile κ r| + 2 * |κ| * r ≤ 5 * α := by
  have hangle := affineProfile_abs_le_on_core hκ hκsmall hr0 hr
  have hradial := radialDerivativeCoefficient_le_on_core hκ hκsmall hr
  linarith

end

end VPSP.RadialTwistCoreBounds

#print axioms VPSP.RadialTwistCoreBounds.affineProfile_abs_le_on_core
#print axioms VPSP.RadialTwistCoreBounds.radialDerivativeCoefficient_le_on_core
#print axioms VPSP.RadialTwistCoreBounds.combinedCoreBudget
