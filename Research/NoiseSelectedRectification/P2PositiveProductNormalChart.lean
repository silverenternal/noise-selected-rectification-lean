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

open MeasureTheory Set
open VPSP.P1RectangularNormalGram
open VPSP.P2InverseResidualChartCoV

noncomputable section

/-- A literal product residual with tangentially varying positive normal scale. -/
def positiveProductForward (scale : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := scale p.1 * p.2

/-- Joint tangential--normal coordinates for a positive product residual.
The first coordinate is left untouched and the second is the literal
residual coordinate.  Unlike the fixed-sheet inverse below, this is a genuine
two-dimensional coordinate map. -/
def positiveProductDirectCoordinate (scale : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, positiveProductForward scale p)

/-- The joint inverse coordinate map.  Positivity of `scale` makes it a
literal global inverse of `positiveProductDirectCoordinate`, rather than a
per-sheet formal quotient. -/
def positiveProductInverseCoordinate (scale : ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1, q.2 / scale q.1)

theorem positiveProductDirectCoordinate_apply (scale : ℝ → ℝ) (s v : ℝ) :
    positiveProductDirectCoordinate scale (s, v) = (s, scale s * v) := by
  rfl

theorem positiveProductInverseCoordinate_apply (scale : ℝ → ℝ) (s w : ℝ) :
    positiveProductInverseCoordinate scale (s, w) = (s, w / scale s) := by
  rfl

theorem positiveProductInverseCoordinate_comp_direct (scale : ℝ → ℝ)
    (hscale : ∀ s, 0 < scale s) (p : ℝ × ℝ) :
    positiveProductInverseCoordinate scale (positiveProductDirectCoordinate scale p) = p := by
  rcases p with ⟨s, v⟩
  simp only [positiveProductDirectCoordinate_apply, positiveProductInverseCoordinate_apply]
  rw [mul_div_cancel_left₀ v (ne_of_gt (hscale s))]

theorem positiveProductDirectCoordinate_comp_inverse (scale : ℝ → ℝ)
    (hscale : ∀ s, 0 < scale s) (q : ℝ × ℝ) :
    positiveProductDirectCoordinate scale (positiveProductInverseCoordinate scale q) = q := by
  rcases q with ⟨s, w⟩
  simp only [positiveProductDirectCoordinate_apply, positiveProductInverseCoordinate_apply]
  rw [mul_div_cancel₀ w (ne_of_gt (hscale s))]

theorem continuous_positiveProductDirectCoordinate (scale : ℝ → ℝ)
    (hscale : Continuous scale) :
    Continuous (positiveProductDirectCoordinate scale) := by
  exact continuous_fst.prodMk ((hscale.comp continuous_fst).mul continuous_snd)

theorem continuous_positiveProductInverseCoordinate (scale : ℝ → ℝ)
    (hscale : Continuous scale) (hpositive : ∀ s, 0 < scale s) :
    Continuous (positiveProductInverseCoordinate scale) := by
  refine continuous_fst.prodMk (continuous_snd.div (hscale.comp continuous_fst) ?_)
  intro p
  exact ne_of_gt (hpositive p.1)

/-- Differentiability of the joint direct coordinate is derived from the
literal scale, not installed as a chart assumption. -/
theorem differentiable_positiveProductDirectCoordinate (scale : ℝ → ℝ)
    (hscale : Differentiable ℝ scale) :
    Differentiable ℝ (positiveProductDirectCoordinate scale) := by
  exact differentiable_fst.prodMk ((hscale.comp differentiable_fst).mul differentiable_snd)

/-- The positive product residual admits a global joint tangential--normal
homeomorphism whenever the normal scale is continuous and positive.  This is
the fully formal product-model calibration for the later nonlinear coarea
bridge; it neither assumes nor asserts a coarea formula for a general NSR-S
residual. -/
def positiveProductCoordinateHomeomorph (scale : ℝ → ℝ)
    (hscale : Continuous scale) (hpositive : ∀ s, 0 < scale s) :
    (ℝ × ℝ) ≃ₜ ℝ × ℝ where
  toFun := positiveProductDirectCoordinate scale
  invFun := positiveProductInverseCoordinate scale
  left_inv := positiveProductInverseCoordinate_comp_direct scale hpositive
  right_inv := positiveProductDirectCoordinate_comp_inverse scale hpositive
  continuous_toFun := continuous_positiveProductDirectCoordinate scale hscale
  continuous_invFun := continuous_positiveProductInverseCoordinate scale hscale hpositive

theorem positiveProductCoordinateHomeomorph_apply (scale : ℝ → ℝ)
    (hscale : Continuous scale) (hpositive : ∀ s, 0 < scale s) (p : ℝ × ℝ) :
    positiveProductCoordinateHomeomorph scale hscale hpositive p =
      positiveProductDirectCoordinate scale p := by
  rfl

theorem positiveProductCoordinateHomeomorph_symm_apply (scale : ℝ → ℝ)
    (hscale : Continuous scale) (hpositive : ∀ s, 0 < scale s) (q : ℝ × ℝ) :
    (positiveProductCoordinateHomeomorph scale hscale hpositive).symm q =
      positiveProductInverseCoordinate scale q := by
  rfl

/-- The global coordinate's normal component is exactly the literal residual,
not an auxiliary projected coordinate. -/
theorem positiveProductDirectCoordinate_snd (scale : ℝ → ℝ) (p : ℝ × ℝ) :
    (positiveProductDirectCoordinate scale p).2 = positiveProductForward scale p := by
  rfl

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

/-- The normal component of the global inverse is precisely the fixed-sheet
inverse normal chart.  This links the existing reciprocal-Gram COV theorem to
the joint coordinate system without a new choice of inverse. -/
theorem positiveProductInverseCoordinate_snd_eq_inverseNormalChart (scale : ℝ → ℝ)
    (q : ℝ × ℝ) :
    (positiveProductInverseCoordinate scale q).2 =
      positiveProductInverseNormalChart scale q.1 q.2 := by
  rw [positiveProductInverseNormalChart_apply]
  rfl

/-- Full joint ambient change of variables for the positive product
calibration.  The derivative is the genuine `fderiv` of the globally defined
tangential--normal coordinate, not a frozen-sheet substitute.  The theorem
intentionally leaves the determinant visible: identifying it with the normal
Gram is the next, separately auditable Jacobian calculation. -/
theorem integralOn_positiveProductDirectCoordinate_image_eq_integralOn_actualDerivative
    (scale : ℝ → ℝ) (hscale : Differentiable ℝ scale)
    (hpositive : ∀ s, 0 < scale s)
    [hvolume : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ))]
    (u : Set (ℝ × ℝ)) (hu : MeasurableSet u) (g : ℝ × ℝ → ℝ) :
    ∫ q in positiveProductDirectCoordinate scale '' u, g q =
      ∫ p in u, |(fderiv ℝ (positiveProductDirectCoordinate scale) p).det| *
        g (positiveProductDirectCoordinate scale p) := by
  apply @VPSP.P1FiniteDimensionalTubeJacobian.integralOn_image_eq_integralOn_abs_det_fderiv_mul
    (ℝ × ℝ) _ _ _ _ _ hvolume (positiveProductDirectCoordinate scale)
    (fderiv ℝ (positiveProductDirectCoordinate scale)) u hu
  · intro p _hp
    exact (differentiable_positiveProductDirectCoordinate scale hscale p).hasFDerivAt.hasFDerivWithinAt
  · exact (positiveProductCoordinateHomeomorph scale hscale.continuous hpositive).injective.injOn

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
#print axioms VPSP.P2PositiveProductNormalChart.positiveProductCoordinateHomeomorph
#print axioms VPSP.P2PositiveProductNormalChart.integralOn_positiveProductDirectCoordinate_image_eq_integralOn_actualDerivative
#print axioms VPSP.P2PositiveProductNormalChart.positiveProduct_inverseNormal_abs_det
#print axioms VPSP.P2PositiveProductNormalChart.integralOn_positiveProduct_inverseNormalChart
