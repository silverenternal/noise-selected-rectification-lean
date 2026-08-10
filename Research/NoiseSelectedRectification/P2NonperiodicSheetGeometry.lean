import Research.NoiseSelectedRectification.P2AffineSheetGeometry
import Research.NoiseSelectedRectification.P2InverseResidualChartCoV
import Research.NoiseSelectedRectification.P2PositiveProductNormalChart

/-!
# A nonperiodic variable-normal-scale P2-G0 calibration

The residual `F(x,y) = (1+x²)y` has the same noncompact zero sheet `y = 0`
as the affine calibration, but its actual normal derivative varies with the
tangential position.  This provides a minimal nonperiodic F-side witness for
the P2-G0 fields before any posterior coefficient, atlas budget, or coarea
law is discussed.
-/

namespace VPSP.P2NonperiodicSheetGeometry

open MeasureTheory Set
open VPSP.P2ResidualNonescape
open VPSP.P2StrictPhysicalIncidence
open VPSP.P2StrictPhysicalIncidence.StrictPhysicalTubeAllocation
open VPSP.P2NormalResidualGeometry
open VPSP.P2NormalResidualGeometry.NormalResidualLinearization
open VPSP.P2AffineSheetGeometry
open VPSP.P1RectangularNormalGram
open VPSP.P2InverseResidualChartCoV
open VPSP.P2PositiveProductNormalChart

noncomputable section

/-- A nonperiodic residual whose normal scale changes along its literal zero sheet. -/
def nonperiodicSheetForward (p : ℝ × ℝ) : ℝ := (1 + p.1 ^ 2) * p.2

theorem nonperiodicSheetForward_zero_fibre (p : ℝ × ℝ) :
    nonperiodicSheetForward p = 0 ↔ p.2 = 0 := by
  unfold nonperiodicSheetForward
  constructor
  · intro hp
    have hfactor : (1 + p.1 ^ 2 : ℝ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hp).resolve_left hfactor
  · intro hp
    simp [hp]

/-- The same literal physical strip works because the varying normal scale is
never below one. -/
def nonperiodicSheetNonescape : ResidualNonescapeData (ℝ × ℝ) ℝ where
  forward := nonperiodicSheetForward
  target := 0
  allocated := affineSheetAllocation.allocated
  level := 1
  level_pos := by norm_num
  near_level_captured := by
    intro p hp
    rw [affineSheetAllocation_allocated]
    change |p.2| < 1
    have hfactor_nonneg : 0 ≤ 1 + p.1 ^ 2 := by positivity
    have hfactor_one : 1 ≤ |1 + p.1 ^ 2| := by
      rw [abs_of_nonneg hfactor_nonneg]
      nlinarith [sq_nonneg p.1]
    have habs : |1 + p.1 ^ 2| * |p.2| < 1 := by
      simpa [nonperiodicSheetForward, Real.norm_eq_abs, abs_mul] using hp
    have hle : |p.2| ≤ |1 + p.1 ^ 2| * |p.2| := by
      calc
        |p.2| = 1 * |p.2| := by ring
        _ ≤ |1 + p.1 ^ 2| * |p.2| :=
          mul_le_mul_of_nonneg_right hfactor_one (abs_nonneg p.2)
    exact hle.trans_lt habs

theorem nonperiodicSheet_cemetery_energy_gap {p : ℝ × ℝ}
    (hp : p ∈ affineSheetAllocation.cemetery) :
    1 ≤ ‖nonperiodicSheetForward p - 0‖ ^ 2 := by
  have hgap := residual_sq_lower_bound_outside nonperiodicSheetNonescape (x := p) (by
    simpa [nonperiodicSheetNonescape, StrictPhysicalTubeAllocation.cemetery] using hp)
  simpa [nonperiodicSheetNonescape, nonperiodicSheetForward] using hgap

/-- At tangential coordinate `s`, the actual normal residual is exactly
`(1+s²)v`; its normal scale is derived from that derivative and is never
replaced by a global synthetic coefficient. -/
def nonperiodicSheetNormalLinearization (s : ℝ) :
    NormalResidualLinearization (E := ℝ) (G := ℝ) where
  residual := fun v => (1 + s ^ 2) * v
  linearPart := fun v => (1 + s ^ 2) * v
  geometricRadius := 1
  normalScale := 1 + s ^ 2
  curvature := 0
  geometricRadius_pos := by norm_num
  normalScale_pos := by positivity
  curvature_nonneg := by norm_num
  linear_lower := by
    intro v
    calc
      (1 + s ^ 2) * ‖v‖ = |(1 + s ^ 2) * v| := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + s ^ 2)]
      _ = ‖(1 + s ^ 2) * v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖(1 + s ^ 2) * v‖ := le_rfl
  quadratic_remainder := by
    intro v
    simp

/-- The continuous-linear normal derivative of the actual residual at sheet
coordinate `s`.  The normal-scale field above is tied to this derivative. -/
def nonperiodicSheetNormalDerivative (s : ℝ) : ℝ →L[ℝ] ℝ :=
  (1 + s ^ 2) • ContinuousLinearMap.id ℝ ℝ

theorem nonperiodicSheetNormalDerivative_apply (s v : ℝ) :
    nonperiodicSheetNormalDerivative s v = (1 + s ^ 2) * v := by
  simp [nonperiodicSheetNormalDerivative]

theorem hasFDerivAt_nonperiodicSheet_normalResidual (s v : ℝ) :
    HasFDerivAt (fun w : ℝ => (1 + s ^ 2) * w)
      (nonperiodicSheetNormalDerivative s) v := by
  change HasFDerivAt ((1 + s ^ 2) • (id : ℝ → ℝ))
    ((1 + s ^ 2) • ContinuousLinearMap.id ℝ ℝ) v
  exact (hasFDerivAt_id (𝕜 := ℝ) v).const_smul (1 + s ^ 2)

theorem nonperiodicSheetNormalDerivative_injective (s : ℝ) :
    Function.Injective (nonperiodicSheetNormalDerivative s) := by
  intro u v huv
  have hpositive : 0 < 1 + s ^ 2 := by positivity
  apply mul_left_cancel₀ (ne_of_gt hpositive)
  simpa [nonperiodicSheetNormalDerivative] using huv

theorem nonperiodicSheet_normalScale_is_actualDerivativeScale (s : ℝ) :
    (nonperiodicSheetNormalLinearization s).normalScale = 1 + s ^ 2 := rfl

def nonperiodicSheetInverseNormalDerivative (s : ℝ) : ℝ →L[ℝ] ℝ :=
  (1 + s ^ 2)⁻¹ • ContinuousLinearMap.id ℝ ℝ

/-- The inverse normal-residual chart for the actual variable coefficient.
It is defined by the derived continuous-linear inverse, so its analytic
structure cannot drift from the determinant used in the COV identity. -/
def nonperiodicSheetInverseNormalChart (s w : ℝ) : ℝ :=
  nonperiodicSheetInverseNormalDerivative s w

theorem nonperiodicSheetInverseNormalChart_apply (s w : ℝ) :
    nonperiodicSheetInverseNormalChart s w = w / (1 + s ^ 2) := by
  change ((1 + s ^ 2)⁻¹ • (ContinuousLinearMap.id ℝ ℝ)) w = w / (1 + s ^ 2)
  simp [div_eq_mul_inv, mul_comm]

theorem hasFDerivAt_nonperiodicSheet_inverseNormalChart (s w : ℝ) :
    HasFDerivAt (nonperiodicSheetInverseNormalChart s)
      (nonperiodicSheetInverseNormalDerivative s) w := by
  exact (nonperiodicSheetInverseNormalDerivative s).hasFDerivAt

theorem nonperiodicSheetInverseNormalChart_injective (s : ℝ) :
    Function.Injective (nonperiodicSheetInverseNormalChart s) := by
  intro u v huv
  have hpositive : 0 < 1 + s ^ 2 := by positivity
  apply mul_right_cancel₀ (ne_of_gt (inv_pos.mpr hpositive))
  simpa [nonperiodicSheetInverseNormalChart_apply, div_eq_mul_inv] using huv

theorem nonperiodicSheet_normalGramFactor (s : ℝ) :
    normalGramFactor (nonperiodicSheetNormalDerivative s) = 1 + s ^ 2 := by
  change ((1 + s ^ 2) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).normDet = 1 + s ^ 2
  rw [LinearMap.normDet_smul, LinearMap.normDet_id, Module.finrank_self]
  simp [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 + s ^ 2)]

/-- The determinant of the actual inverse residual chart is precisely the
reciprocal normal-Gram factor. -/
theorem nonperiodicSheet_inverseNormal_abs_det (s : ℝ) :
    |(nonperiodicSheetInverseNormalDerivative s).det| =
      1 / normalGramFactor (nonperiodicSheetNormalDerivative s) := by
  rw [nonperiodicSheet_normalGramFactor]
  change |((1 + s ^ 2)⁻¹ • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).det| = 1 / (1 + s ^ 2)
  rw [LinearMap.det_smul, LinearMap.det_id, Module.finrank_self]
  simp [abs_of_pos (inv_pos.mpr (by positivity : 0 < 1 + s ^ 2))]

/-- A literal local change-of-variables identity for the nonperiodic
variable-normal-scale residual.  This instantiates the inverse orientation
of P2-G1 on an actual chart; no coarea or posterior conclusion is used. -/
theorem integralOn_nonperiodicSheet_inverseNormalChart
    (s : ℝ) (u : Set ℝ) (hu : MeasurableSet u) (g : ℝ → ℝ) :
    ∫ w in nonperiodicSheetInverseNormalChart s '' u, g w =
      ∫ z in u, (1 / normalGramFactor (nonperiodicSheetNormalDerivative s)) *
        g (nonperiodicSheetInverseNormalChart s z) := by
  simpa only using integralOn_inverseResidualChart_image_eq_integralOn_reciprocalNormalGram
    (nonperiodicSheetInverseNormalChart s)
    (fun _ => nonperiodicSheetInverseNormalDerivative s)
    (nonperiodicSheetNormalDerivative s) (fun _ => 1) u hu
    (fun z _ => (hasFDerivAt_nonperiodicSheet_inverseNormalChart s z).hasFDerivWithinAt)
    (nonperiodicSheetInverseNormalChart_injective s).injOn
    (fun z _ => by
      exact nonperiodicSheet_inverseNormal_abs_det s) g

theorem nonperiodicSheetForward_verticalOffset (s v : ℝ) :
    nonperiodicSheetForward (s, v) - 0 = (nonperiodicSheetNormalLinearization s).residual v := by
  simp [nonperiodicSheetForward, nonperiodicSheetNormalLinearization]

theorem nonperiodicSheet_normal_lower (s : ℝ) {v : ℝ}
    (hv : ‖v‖ ≤ (nonperiodicSheetNormalLinearization s).usableRadius) :
    ((nonperiodicSheetNormalLinearization s).normalScale / 2) * ‖v‖ ≤
      ‖(nonperiodicSheetNormalLinearization s).residual v‖ :=
  (nonperiodicSheetNormalLinearization s).nonlinear_norm_lower_on_usable hv

/-- The nonperiodic NSR-S calibration is literally the positive product
residual with scale `1+s²`; no chart is imported by analogy. -/
theorem nonperiodicSheetForward_eq_positiveProductForward (p : ℝ × ℝ) :
    nonperiodicSheetForward p = positiveProductForward (fun s : ℝ => 1 + s ^ 2) p := by
  rfl

/-- The varying normal scale is genuinely differentiable.  The product
calibration below takes its scalar derivative from the actual `deriv`, not a
constant or frozen normal coefficient. -/
theorem differentiable_nonperiodicSheet_scale :
    Differentiable ℝ (fun t : ℝ => 1 + t ^ 2) := by
  fun_prop

/-- A true global COV identity for the actual nonperiodic residual coordinate.
Its multiplier is the derivative-derived normal Gram at every normal offset,
so the calibration tests the same geometric coefficient that the general
NSR-S coarea bridge must recover cellwise. -/
theorem integralOn_nonperiodicSheet_directCoordinate_image_eq_integralOn_normalGram
    [hvolume : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ))]
    (u : Set (ℝ × ℝ)) (hu : MeasurableSet u) (g : ℝ × ℝ → ℝ) :
    ∫ q in positiveProductDirectCoordinate (fun s : ℝ => 1 + s ^ 2) '' u, g q =
      ∫ p in u, normalGramFactor (nonperiodicSheetNormalDerivative p.1) *
        g (positiveProductDirectCoordinate (fun s : ℝ => 1 + s ^ 2) p) := by
  simpa [nonperiodicSheetNormalDerivative, positiveProductNormalDerivative] using
    (integralOn_positiveProductDirectCoordinate_image_eq_integralOn_normalGram
      (fun s : ℝ => 1 + s ^ 2) (fun s : ℝ => deriv (fun t : ℝ => 1 + t ^ 2) s)
      (fun s => (differentiable_nonperiodicSheet_scale s).hasDerivAt)
      (fun s : ℝ => by positivity) u hu g)

/-- The nonperiodic calibration also realizes the full reciprocal normal
rescaling on physical preimages of coordinate product cells.  This is a
nonconstant, noncompact instance of the A4 product template, not merely its
abstract positive-scale statement. -/
theorem integralOn_nonperiodicSheet_inverseCoordinate_productCell_eq_iterated_reciprocalNormalGram
    [hvolume : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ))]
    (s t : Set ℝ) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (phi : ℝ × ℝ → ℝ)
    (hintegrable : IntegrableOn
      (fun q : ℝ × ℝ =>
        (1 / normalGramFactor (nonperiodicSheetNormalDerivative q.1)) *
          phi (positiveProductInverseCoordinate (fun s : ℝ => 1 + s ^ 2) q))
      (s ×ˢ t) ((volume : Measure ℝ).prod volume)) :
    ∫ p in positiveProductInverseCoordinate (fun s : ℝ => 1 + s ^ 2) '' (s ×ˢ t), phi p =
      ∫ a in s, ∫ w in t,
        (1 / normalGramFactor (nonperiodicSheetNormalDerivative a)) *
          phi (positiveProductInverseCoordinate (fun s : ℝ => 1 + s ^ 2) (a, w)) := by
  simpa [nonperiodicSheetNormalDerivative, positiveProductNormalDerivative] using
    (integralOn_positiveProductInverseCoordinate_productCell_eq_iterated_reciprocalNormalGram
      (fun s : ℝ => 1 + s ^ 2) (fun s : ℝ => deriv (fun t : ℝ => 1 + t ^ 2) s)
      (fun s => (differentiable_nonperiodicSheet_scale s).hasDerivAt)
      (fun s : ℝ => by positivity) s t hs ht phi hintegrable)

end

end VPSP.P2NonperiodicSheetGeometry

#print axioms VPSP.P2NonperiodicSheetGeometry.nonperiodicSheetForward_zero_fibre
#print axioms VPSP.P2NonperiodicSheetGeometry.nonperiodicSheet_cemetery_energy_gap
#print axioms VPSP.P2NonperiodicSheetGeometry.hasFDerivAt_nonperiodicSheet_normalResidual
#print axioms VPSP.P2NonperiodicSheetGeometry.nonperiodicSheetNormalDerivative_injective
#print axioms VPSP.P2NonperiodicSheetGeometry.nonperiodicSheet_inverseNormal_abs_det
#print axioms VPSP.P2NonperiodicSheetGeometry.integralOn_nonperiodicSheet_inverseNormalChart
#print axioms VPSP.P2NonperiodicSheetGeometry.nonperiodicSheet_normal_lower
#print axioms VPSP.P2NonperiodicSheetGeometry.integralOn_nonperiodicSheet_directCoordinate_image_eq_integralOn_normalGram
#print axioms VPSP.P2NonperiodicSheetGeometry.integralOn_nonperiodicSheet_inverseCoordinate_productCell_eq_iterated_reciprocalNormalGram
