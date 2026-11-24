import Research.NoiseSelectedRectification.G2_2FrozenHaarCoupledNormalTube20260923

/-!
# An explicit affine coupled-Gaussian normal envelope

This finite-dimensional affine model supplies a genuine coupled density whose
normal/tangent envelope follows from completing the square.  The normal window
is finite, so its normal factor has a concrete finite volume bound.  It is a
scoped model certificate, not an instantiation of the live nonlinear NSR-S
inverse-COV density.
-/
namespace VPSP.G2_2AffineCoupledNormalEnvelope20260923

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- A two-dimensional coupled Gaussian density in literal normal/tangent
coordinates.  The cross term is present in `(a + t)^2`. -/
def affineCoupledDensity (a t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-((a + t)^2 + t^2)))

/-- The normal factor yielded by square completion. -/
def affineNormalEnvelope (a : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(a^2 / 2)))

/-- The affine model needs no tangent growth factor. -/
def affineBaseWeight (_ : ℝ) : ℝ≥0∞ := 1

/-- The coupled quadratic dominates one half of the normal square. -/
theorem half_normal_square_le_coupled_quadratic (a t : ℝ) :
    a^2 / 2 ≤ (a + t)^2 + t^2 := by
  nlinarith [sq_nonneg (a + 2 * t)]

/-- Square completion gives a product envelope for the genuinely coupled
Gaussian density. -/
theorem affineCoupledDensity_le_product_envelope (a t : ℝ) :
    affineCoupledDensity a t ≤ affineNormalEnvelope a * affineBaseWeight t := by
  unfold affineCoupledDensity affineNormalEnvelope affineBaseWeight
  rw [mul_one]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  linarith [half_normal_square_le_coupled_quadratic a t]

/-- The normal envelope is pointwise bounded by one. -/
theorem affineNormalEnvelope_le_one (a : ℝ) : affineNormalEnvelope a ≤ 1 := by
  unfold affineNormalEnvelope
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg a]

/-- On the literal radius-`R` normal tube, the normal factor has the explicit
finite bound `2R`.  This is the normal-integral input for the generic
frozen-Haar tube bridge. -/
theorem lintegral_affineNormalEnvelope_Icc_le (R : ℝ) (_hR : 0 ≤ R) :
    ∫⁻ a in Icc (-R) R, affineNormalEnvelope a ∂volume ≤ ENNReal.ofReal (2 * R) := by
  calc
    ∫⁻ a in Icc (-R) R, affineNormalEnvelope a ∂volume ≤
        ∫⁻ _a in Icc (-R) R, (1 : ℝ≥0∞) ∂volume := by
      apply setLIntegral_mono measurable_const
      intro a ha
      exact affineNormalEnvelope_le_one a
    _ = volume (Icc (-R) R) := by simp
    _ = ENNReal.ofReal (2 * R) := by
      rw [Real.volume_Icc]
      congr 1
      ring

/-- A concrete normal-tube certificate: the coupled density is controlled by
one product envelope and the normal integral on `[-R,R]` is finite. -/
theorem affine_coupled_normal_tube_certificate (R : ℝ) (hR : 0 ≤ R) :
    (∀ p : ℝ × ℝ, p.1 ∈ Icc (-R) R →
      affineCoupledDensity p.1 p.2 ≤ affineNormalEnvelope p.1 * affineBaseWeight p.2) ∧
    (∫⁻ a in Icc (-R) R, affineNormalEnvelope a ∂volume ≤ ENNReal.ofReal (2 * R)) := by
  constructor
  · intro p hp
    exact affineCoupledDensity_le_product_envelope p.1 p.2
  · exact lintegral_affineNormalEnvelope_Icc_le R hR

end
end VPSP.G2_2AffineCoupledNormalEnvelope20260923

#print axioms VPSP.G2_2AffineCoupledNormalEnvelope20260923.affineCoupledDensity_le_product_envelope
#print axioms VPSP.G2_2AffineCoupledNormalEnvelope20260923.lintegral_affineNormalEnvelope_Icc_le
