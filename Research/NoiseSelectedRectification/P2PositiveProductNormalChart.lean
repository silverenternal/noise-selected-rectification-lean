import Research.NoiseSelectedRectification.P2InverseResidualChartCoV

/-!
# Positive product residuals: a reusable local P2-G1 class

This file isolates the genuinely reusable local calculation behind the affine
and polynomial calibrations.  For a literal residual
`F(s,v) = a(s) v` with positive normal scale `a(s)`, the inverse residual
chart at each fixed sheet coordinate is `w ↦ w / a(s)`.  We derive its
derivative, normal-Gram factor, and inverse-oriented change-of-variables
coefficient from that one residual formula.

This is deliberately a *fibrewise local* theorem.  It does not assert joint
measurability in `s`, a nonlinear normal-bundle construction, or a posterior
limit.  Those remain the general P2-G1/P2-G2 obligations.
-/

namespace VPSP.P2PositiveProductNormalChart

open VPSP.P1RectangularNormalGram
open VPSP.P2InverseResidualChartCoV

noncomputable section

/-- A literal product residual with tangentially varying positive normal scale. -/
def positiveProductForward (scale : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := scale p.1 * p.2

theorem positiveProductForward_zero_fibre (scale : ℝ → ℝ)
    (hscale : ∀ s, 0 < scale s) (p : ℝ × ℝ) :
    positiveProductForward scale p = 0 ↔ p.2 = 0 := by
  unfold positiveProductForward
  constructor
  · intro hp
    exact (mul_eq_zero.mp hp).resolve_left (ne_of_gt (hscale p.1))
  · intro hp
    simp [hp]

/-- The actual normal derivative of `v ↦ a(s)v` at a fixed sheet coordinate. -/
def positiveProductNormalDerivative (scale : ℝ → ℝ) (s : ℝ) : ℝ →L[ℝ] ℝ :=
  scale s • ContinuousLinearMap.id ℝ ℝ

theorem positiveProductNormalDerivative_apply (scale : ℝ → ℝ) (s v : ℝ) :
    positiveProductNormalDerivative scale s v = scale s * v := by
  simp [positiveProductNormalDerivative]

theorem hasFDerivAt_positiveProduct_normalResidual (scale : ℝ → ℝ) (s v : ℝ) :
    HasFDerivAt (fun w : ℝ => scale s * w)
      (positiveProductNormalDerivative scale s) v := by
  change HasFDerivAt ((scale s) • (id : ℝ → ℝ))
    ((scale s) • ContinuousLinearMap.id ℝ ℝ) v
  exact (hasFDerivAt_id (𝕜 := ℝ) v).const_smul (scale s)

theorem positiveProductNormalDerivative_injective (scale : ℝ → ℝ)
    (hscale : ∀ s, 0 < scale s) (s : ℝ) :
    Function.Injective (positiveProductNormalDerivative scale s) := by
  intro u v huv
  apply mul_left_cancel₀ (ne_of_gt (hscale s))
  simpa [positiveProductNormalDerivative] using huv

/-- The inverse derivative and literal inverse residual chart. -/
def positiveProductInverseNormalDerivative (scale : ℝ → ℝ) (s : ℝ) : ℝ →L[ℝ] ℝ :=
  (scale s)⁻¹ • ContinuousLinearMap.id ℝ ℝ

def positiveProductInverseNormalChart (scale : ℝ → ℝ) (s w : ℝ) : ℝ :=
  positiveProductInverseNormalDerivative scale s w

theorem positiveProductInverseNormalChart_apply (scale : ℝ → ℝ) (s w : ℝ) :
    positiveProductInverseNormalChart scale s w = w / scale s := by
  change ((scale s)⁻¹ • (ContinuousLinearMap.id ℝ ℝ)) w = w / scale s
  simp [div_eq_mul_inv, mul_comm]

theorem hasFDerivAt_positiveProduct_inverseNormalChart (scale : ℝ → ℝ) (s w : ℝ) :
    HasFDerivAt (positiveProductInverseNormalChart scale s)
      (positiveProductInverseNormalDerivative scale s) w := by
  exact (positiveProductInverseNormalDerivative scale s).hasFDerivAt

theorem positiveProductInverseNormalChart_injective (scale : ℝ → ℝ)
    (hscale : ∀ s, 0 < scale s) (s : ℝ) :
    Function.Injective (positiveProductInverseNormalChart scale s) := by
  intro u v huv
  apply mul_right_cancel₀ (ne_of_gt (inv_pos.mpr (hscale s)))
  simpa [positiveProductInverseNormalChart_apply, div_eq_mul_inv] using huv

theorem positiveProduct_normalGramFactor (scale : ℝ → ℝ)
    (hscale : ∀ s, 0 < scale s) (s : ℝ) :
    normalGramFactor (positiveProductNormalDerivative scale s) = scale s := by
  change ((scale s) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).normDet = scale s
  rw [LinearMap.normDet_smul, LinearMap.normDet_id, Module.finrank_self]
  simp [Real.norm_eq_abs, abs_of_pos (hscale s)]

theorem positiveProduct_inverseNormal_abs_det (scale : ℝ → ℝ)
    (hscale : ∀ s, 0 < scale s) (s : ℝ) :
    |(positiveProductInverseNormalDerivative scale s).det| =
      1 / normalGramFactor (positiveProductNormalDerivative scale s) := by
  rw [positiveProduct_normalGramFactor scale hscale]
  change |((scale s)⁻¹ • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).det| = 1 / scale s
  rw [LinearMap.det_smul, LinearMap.det_id, Module.finrank_self]
  simp [abs_of_pos (inv_pos.mpr (hscale s))]

/-- The actual inverse-coordinate COV identity for every positive product
residual.  The coefficient is derived from the direct normal derivative. -/
theorem integralOn_positiveProduct_inverseNormalChart
    (scale : ℝ → ℝ) (hscale : ∀ s, 0 < scale s)
    (s : ℝ) (u : Set ℝ) (hu : MeasurableSet u) (g : ℝ → ℝ) :
    ∫ w in positiveProductInverseNormalChart scale s '' u, g w =
      ∫ z in u, (1 / normalGramFactor (positiveProductNormalDerivative scale s)) *
        g (positiveProductInverseNormalChart scale s z) := by
  simpa only using integralOn_inverseResidualChart_image_eq_integralOn_reciprocalNormalGram
    (positiveProductInverseNormalChart scale s)
    (fun _ => positiveProductInverseNormalDerivative scale s)
    (positiveProductNormalDerivative scale s) (fun _ => 1) u hu
    (fun z _ =>
      (hasFDerivAt_positiveProduct_inverseNormalChart scale s z).hasFDerivWithinAt)
    (positiveProductInverseNormalChart_injective scale hscale s).injOn
    (fun z _ => by exact positiveProduct_inverseNormal_abs_det scale hscale s) g

end

end VPSP.P2PositiveProductNormalChart

#print axioms VPSP.P2PositiveProductNormalChart.positiveProductForward_zero_fibre
#print axioms VPSP.P2PositiveProductNormalChart.positiveProduct_inverseNormal_abs_det
#print axioms VPSP.P2PositiveProductNormalChart.integralOn_positiveProduct_inverseNormalChart
