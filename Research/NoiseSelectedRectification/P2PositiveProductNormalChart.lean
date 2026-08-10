import Research.NoiseSelectedRectification.P2InverseResidualChartCoV
import Mathlib.MeasureTheory.Integral.Prod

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

/-- The actual derivative of the joint tangential--normal coordinate.  The
lower-left entry contains the tangential variation of the normal scale; it is
kept visible so that the determinant identity below is not a frozen-fibre
calculation in disguise. -/
def positiveProductDirectCoordinateDerivative (scale : ℝ → ℝ) (scaleDeriv : ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![1, 0; p.2 * scaleDeriv p.1, scale p.1]).toContinuousLinearMap

/-- The displayed matrix is the Frechet derivative whenever `scaleDeriv`
really is the scalar derivative of `scale` at the tangential coordinate. -/
theorem hasFDerivAt_positiveProductDirectCoordinate
    (scale scaleDeriv : ℝ → ℝ) (p : ℝ × ℝ)
    (hscale : HasDerivAt scale (scaleDeriv p.1) p.1) :
    HasFDerivAt (positiveProductDirectCoordinate scale)
      (positiveProductDirectCoordinateDerivative scale scaleDeriv p) p := by
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hscale_lift := hscale.comp_hasFDerivAt p hfst
  have hsecond := hscale_lift.mul hsnd
  unfold positiveProductDirectCoordinate positiveProductForward
    positiveProductDirectCoordinateDerivative
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert HasFDerivAt.prodMk hfst hsecond using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro w
  apply Prod.ext
  · simp
  · simp
    ring

/-- The tangential derivative term cancels from the full square Jacobian.
Thus the ambient chart multiplier is exactly the positive normal Gram factor,
not merely its value on the zero-normal slice. -/
theorem positiveProductDirectCoordinateDerivative_det
    (scale scaleDeriv : ℝ → ℝ) (p : ℝ × ℝ) :
    (positiveProductDirectCoordinateDerivative scale scaleDeriv p).det = scale p.1 := by
  unfold positiveProductDirectCoordinateDerivative
  rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  ring

theorem fderiv_positiveProductDirectCoordinate_det
    (scale scaleDeriv : ℝ → ℝ) (p : ℝ × ℝ)
    (hscale : HasDerivAt scale (scaleDeriv p.1) p.1) :
    (fderiv ℝ (positiveProductDirectCoordinate scale) p).det = scale p.1 := by
  have hfderiv :=
    (hasFDerivAt_positiveProductDirectCoordinate scale scaleDeriv p hscale).fderiv
  rw [hfderiv]
  exact positiveProductDirectCoordinateDerivative_det scale scaleDeriv p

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

/-- For the genuine two-dimensional product coordinate, the square
change-of-variables multiplier is pointwise the normal Gram factor.  This is
stronger than the fixed-sheet inverse identity: it permits tangentially
varying scales and nonzero normal coordinates, while retaining the physical
normal factor without an auxiliary Jacobian weight. -/
theorem integralOn_positiveProductDirectCoordinate_image_eq_integralOn_normalGram
    (scale scaleDeriv : ℝ → ℝ)
    (hscale : ∀ s, HasDerivAt scale (scaleDeriv s) s)
    (hpositive : ∀ s, 0 < scale s)
    [hvolume : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ))]
    (u : Set (ℝ × ℝ)) (hu : MeasurableSet u) (g : ℝ × ℝ → ℝ) :
    ∫ q in positiveProductDirectCoordinate scale '' u, g q =
      ∫ p in u, normalGramFactor (positiveProductNormalDerivative scale p.1) *
        g (positiveProductDirectCoordinate scale p) := by
  rw [integralOn_positiveProductDirectCoordinate_image_eq_integralOn_actualDerivative
    scale (fun s => (hscale s).differentiableAt) hpositive u hu g]
  apply setIntegral_congr_fun hu
  intro p _hp
  change |(fderiv ℝ (positiveProductDirectCoordinate scale) p).det| *
      g (positiveProductDirectCoordinate scale p) =
    normalGramFactor (positiveProductNormalDerivative scale p.1) *
      g (positiveProductDirectCoordinate scale p)
  rw [fderiv_positiveProductDirectCoordinate_det scale scaleDeriv p (hscale p.1),
    abs_of_pos (hpositive p.1), positiveProduct_normalGramFactor scale hpositive]

/-- The global positive-product calibration admits the exact tangential--normal
Fubini form on every measurable product cell.  The integrability hypothesis
is explicit and the normal Gram is retained inside the integrand: this is a
proved product-model rescaling identity, not a declaration of general NSR-S
coarea or posterior convergence. -/
theorem integralOn_positiveProductDirectCoordinate_productImage_eq_iterated_normalGram
    (scale scaleDeriv : ℝ → ℝ)
    (hscale : ∀ s, HasDerivAt scale (scaleDeriv s) s)
    (hpositive : ∀ s, 0 < scale s)
    [hvolume : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ))]
    (s t : Set ℝ) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (g : ℝ × ℝ → ℝ)
    (hintegrable : IntegrableOn
      (fun p : ℝ × ℝ => normalGramFactor (positiveProductNormalDerivative scale p.1) *
        g (positiveProductDirectCoordinate scale p))
      (s ×ˢ t) ((volume : Measure ℝ).prod volume)) :
    ∫ q in positiveProductDirectCoordinate scale '' (s ×ˢ t), g q =
      ∫ a in s, ∫ w in t,
        normalGramFactor (positiveProductNormalDerivative scale a) *
          g (positiveProductDirectCoordinate scale (a, w)) := by
  rw [integralOn_positiveProductDirectCoordinate_image_eq_integralOn_normalGram
    scale scaleDeriv hscale hpositive (s ×ˢ t) (hs.prod ht) g]
  simpa only [Measure.volume_eq_prod] using
    (setIntegral_prod
      (fun p : ℝ × ℝ => normalGramFactor (positiveProductNormalDerivative scale p.1) *
        g (positiveProductDirectCoordinate scale p)) hintegrable)

/-- The physical preimage of a normal-coordinate product cell has the exact
reciprocal-normal-Gram change-of-variables identity.  Unlike a base-point
calculation, this transports the full nonlinear positive product coordinate;
the set image is proved Borel through the actual homeomorphism. -/
theorem integralOn_positiveProductInverseCoordinate_productCell_eq_reciprocalNormalGram
    (scale scaleDeriv : ℝ → ℝ)
    (hscale : ∀ s, HasDerivAt scale (scaleDeriv s) s)
    (hpositive : ∀ s, 0 < scale s)
    [hvolume : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ))]
    (s t : Set ℝ) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (phi : ℝ × ℝ → ℝ) :
    ∫ p in positiveProductInverseCoordinate scale '' (s ×ˢ t), phi p =
      ∫ q in s ×ˢ t,
        (1 / normalGramFactor (positiveProductNormalDerivative scale q.1)) *
          phi (positiveProductInverseCoordinate scale q) := by
  have hdiff : Differentiable ℝ scale := fun s => (hscale s).differentiableAt
  let coordinate := positiveProductCoordinateHomeomorph scale
    hdiff.continuous hpositive
  have hmeas : MeasurableSet (positiveProductInverseCoordinate scale '' (s ×ˢ t)) := by
    change MeasurableSet (coordinate.symm '' (s ×ˢ t))
    exact coordinate.symm.toMeasurableEquiv.measurableSet_image.mpr (hs.prod ht)
  have himage : positiveProductDirectCoordinate scale ''
      (positiveProductInverseCoordinate scale '' (s ×ˢ t)) = s ×ˢ t := by
    ext q
    constructor
    · rintro ⟨p, ⟨r, hr, rfl⟩, rfl⟩
      simpa only [positiveProductDirectCoordinate_comp_inverse scale hpositive] using hr
    · intro hq
      refine ⟨positiveProductInverseCoordinate scale q, ⟨q, hq, rfl⟩, ?_⟩
      exact positiveProductDirectCoordinate_comp_inverse scale hpositive q
  let g : ℝ × ℝ → ℝ := fun q =>
    (1 / normalGramFactor (positiveProductNormalDerivative scale q.1)) *
      phi (positiveProductInverseCoordinate scale q)
  have hcov := integralOn_positiveProductDirectCoordinate_image_eq_integralOn_normalGram
    scale scaleDeriv hscale hpositive
    (positiveProductInverseCoordinate scale '' (s ×ˢ t)) hmeas g
  rw [himage] at hcov
  calc
    ∫ p in positiveProductInverseCoordinate scale '' (s ×ˢ t), phi p =
      ∫ p in positiveProductInverseCoordinate scale '' (s ×ˢ t),
        normalGramFactor (positiveProductNormalDerivative scale p.1) *
          g (positiveProductDirectCoordinate scale p) := by
        refine (setIntegral_congr_fun hmeas fun p hp => ?_).symm
        dsimp [g]
        have hfst : (positiveProductDirectCoordinate scale p).1 = p.1 := rfl
        rw [positiveProductInverseCoordinate_comp_direct scale hpositive p, hfst,
          positiveProduct_normalGramFactor scale hpositive]
        field_simp [ne_of_gt (hpositive p.1)]
    _ = ∫ q in s ×ˢ t,
        (1 / normalGramFactor (positiveProductNormalDerivative scale q.1)) *
          phi (positiveProductInverseCoordinate scale q) := by
        simpa only [g] using hcov.symm

/-- The preceding physical inverse-coordinate identity in iterated
tangential--normal form.  The only interchange premise is Mathlib's explicit
integrability hypothesis on the coordinate-cell integrand. -/
theorem integralOn_positiveProductInverseCoordinate_productCell_eq_iterated_reciprocalNormalGram
    (scale scaleDeriv : ℝ → ℝ)
    (hscale : ∀ s, HasDerivAt scale (scaleDeriv s) s)
    (hpositive : ∀ s, 0 < scale s)
    [hvolume : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ))]
    (s t : Set ℝ) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (phi : ℝ × ℝ → ℝ)
    (hintegrable : IntegrableOn
      (fun q : ℝ × ℝ =>
        (1 / normalGramFactor (positiveProductNormalDerivative scale q.1)) *
          phi (positiveProductInverseCoordinate scale q))
      (s ×ˢ t) ((volume : Measure ℝ).prod volume)) :
    ∫ p in positiveProductInverseCoordinate scale '' (s ×ˢ t), phi p =
      ∫ a in s, ∫ w in t,
        (1 / normalGramFactor (positiveProductNormalDerivative scale a)) *
          phi (positiveProductInverseCoordinate scale (a, w)) := by
  rw [integralOn_positiveProductInverseCoordinate_productCell_eq_reciprocalNormalGram
    scale scaleDeriv hscale hpositive s t hs ht phi]
  simpa only [Measure.volume_eq_prod] using
    (setIntegral_prod
      (fun q : ℝ × ℝ =>
        (1 / normalGramFactor (positiveProductNormalDerivative scale q.1)) *
          phi (positiveProductInverseCoordinate scale q)) hintegrable)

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
#print axioms VPSP.P2PositiveProductNormalChart.integralOn_positiveProductDirectCoordinate_image_eq_integralOn_normalGram
#print axioms VPSP.P2PositiveProductNormalChart.integralOn_positiveProductDirectCoordinate_productImage_eq_iterated_normalGram
#print axioms VPSP.P2PositiveProductNormalChart.integralOn_positiveProductInverseCoordinate_productCell_eq_reciprocalNormalGram
#print axioms VPSP.P2PositiveProductNormalChart.integralOn_positiveProductInverseCoordinate_productCell_eq_iterated_reciprocalNormalGram
#print axioms VPSP.P2PositiveProductNormalChart.positiveProduct_inverseNormal_abs_det
#print axioms VPSP.P2PositiveProductNormalChart.integralOn_positiveProduct_inverseNormalChart
