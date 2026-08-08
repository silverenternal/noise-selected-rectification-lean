import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Finite-dimensional tube-chart Jacobian bridge

The earlier planar P1 bridge was deliberately written for `ℝ × ℝ`, because
the radial witness is planar.  A P1 theorem, however, cannot obtain a
higher-dimensional claim by renaming those coordinates.  This module records
the genuinely dimension-polymorphic change-of-variables step used by every
future codimension extension.

The theorem is still *ambient-dimension preserving*: a tangent--normal chart
must be represented by a concrete linear equivalence or a concrete product
coordinate chart before this bridge is invoked.  In particular it does not
pretend that a determinant of a square ambient derivative is the coarea/Gram
factor of an arbitrary rectangular map.  That latter normal-coordinate
identification remains an explicit geometric obligation of P1.
-/

namespace VPSP.P1FiniteDimensionalTubeJacobian

open MeasureTheory Set

noncomputable section

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Exact local COV on an arbitrary finite-dimensional real ambient space.
The literal absolute determinant is retained.  It is valid only for an
injective chart on the stated measurable domain, so no non-square/coarea
factor is silently manufactured here. -/
theorem integralOn_image_eq_integralOn_abs_det_fderiv_mul
    (chart : E → E) (derivative : E → E →L[ℝ] E)
    (s : Set E) (hs : MeasurableSet s)
    (hderivative : ∀ z ∈ s, HasFDerivWithinAt chart (derivative z) s z)
    (hinjective : Set.InjOn chart s) (g : E → ℝ) :
    ∫ x in chart '' s, g x =
      ∫ z in s, |(derivative z).det| * g (chart z) := by
  simpa only [smul_eq_mul] using
    (MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
      (μ := volume) hs hderivative hinjective g)

/-- The corresponding local integrability equivalence.  This prevents a
higher-dimensional tube proof from applying COV to a formal density without
first discharging the Bochner/Lebesgue integrability condition. -/
theorem integrableOn_image_iff_integrableOn_abs_det_fderiv_mul
    (chart : E → E) (derivative : E → E →L[ℝ] E)
    (s : Set E) (hs : MeasurableSet s)
    (hderivative : ∀ z ∈ s, HasFDerivWithinAt chart (derivative z) s z)
    (hinjective : Set.InjOn chart s) (g : E → ℝ) :
    IntegrableOn g (chart '' s) volume ↔
      IntegrableOn (fun z => |(derivative z).det| * g (chart z)) s volume := by
  simpa only [smul_eq_mul] using
    (MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      (μ := volume) hs hderivative hinjective g)

end

end VPSP.P1FiniteDimensionalTubeJacobian

#print axioms VPSP.P1FiniteDimensionalTubeJacobian.integralOn_image_eq_integralOn_abs_det_fderiv_mul
#print axioms VPSP.P1FiniteDimensionalTubeJacobian.integrableOn_image_iff_integrableOn_abs_det_fderiv_mul
