import Mathlib.Analysis.Calculus.FDeriv.Prod
import Research.NoiseSelectedRectification.P1FiniteDimensionalTubeJacobian

/-!
# Exact two-variable tube-chart Jacobian bridge

This module isolates the change-of-variables ingredient needed by the P1
program in the smallest nontrivial ambient dimension. It does not invent a
Jacobian bound or a chart: callers must provide an actual Fréchet derivative
and a global bijectivity proof. Under precisely those analytic hypotheses,
the theorem transports ambient integrals and integrability through the chart
with the literal absolute determinant factor.

The remaining P1 task is geometric, not formal: derive suitable charts,
normal estimates, and countable `pi / J` complexity from intrinsic fibre
hypotheses. This file only records the exact valid bridge once a chart has
really been constructed.
-/

namespace VPSP.P1TwoVariableTubeJacobian

open MeasureTheory Set
open VPSP.P1FiniteDimensionalTubeJacobian

noncomputable section

local instance : Measure.IsAddHaarMeasure volume (G := ℝ × ℝ) :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- Local chart form of the exact Jacobian formula.  This is the form needed
for countable tube atlases: a chart need only be injective on its own
measurable tube, and the image need not be all of the ambient space. -/
theorem integralOn_image_eq_integralOn_abs_det_fderiv_mul
    (chart : ℝ × ℝ → ℝ × ℝ)
    (derivative : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ)
    (s : Set (ℝ × ℝ)) (hs : MeasurableSet s)
    (hderivative : ∀ z ∈ s, HasFDerivWithinAt chart (derivative z) s z)
    (hinjective : Set.InjOn chart s)
    (g : ℝ × ℝ → ℝ) :
    ∫ x in chart '' s, g x =
      ∫ z in s, |(derivative z).det| * g (chart z) := by
  exact VPSP.P1FiniteDimensionalTubeJacobian.integralOn_image_eq_integralOn_abs_det_fderiv_mul
    chart derivative s hs hderivative hinjective g

/-- Integrability has the same local chart/Jacobian equivalence.  It prevents
a chart argument from using an integral identity while silently omitting the
integrability needed for its Gaussian envelope. -/
theorem integrableOn_image_iff_integrableOn_abs_det_fderiv_mul
    (chart : ℝ × ℝ → ℝ × ℝ)
    (derivative : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ)
    (s : Set (ℝ × ℝ)) (hs : MeasurableSet s)
    (hderivative : ∀ z ∈ s, HasFDerivWithinAt chart (derivative z) s z)
    (hinjective : Set.InjOn chart s)
    (g : ℝ × ℝ → ℝ) :
    IntegrableOn g (chart '' s) volume ↔
      IntegrableOn (fun z => |(derivative z).det| * g (chart z)) s volume := by
  exact VPSP.P1FiniteDimensionalTubeJacobian.integrableOn_image_iff_integrableOn_abs_det_fderiv_mul
    chart derivative s hs hderivative hinjective g

/-- Exact ambient-to-coordinate integration for a global two-dimensional
`C¹` chart. The determinant is retained pointwise; no unit-Jacobian or
constant-density shortcut is built into the result. -/
theorem integral_eq_integral_abs_det_fderiv_mul
    (chart : ℝ × ℝ → ℝ × ℝ)
    (derivative : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ)
    (hderivative : ∀ z, HasFDerivAt chart (derivative z) z)
    (hbijective : Function.Bijective chart)
    (g : ℝ × ℝ → ℝ) :
    ∫ x : ℝ × ℝ, g x =
      ∫ z : ℝ × ℝ, |(derivative z).det| * g (chart z) := by
  have hchange := integral_image_eq_integral_abs_det_fderiv_smul
    (μ := volume) (s := (Set.univ : Set (ℝ × ℝ)))
    MeasurableSet.univ
    (fun z _ => (hderivative z).hasFDerivWithinAt)
    hbijective.injective.injOn g
  have himage : chart '' (Set.univ : Set (ℝ × ℝ)) = Set.univ :=
    Set.image_univ_of_surjective hbijective.surjective
  rw [himage] at hchange
  simpa only [IntegrableOn, Measure.restrict_univ, smul_eq_mul] using hchange

/-- The same true Jacobian factor characterizes integrability after the
global chart transform. It is useful for a chartwise Gaussian envelope,
but it does not claim that the weighted integral is summable over charts. -/
theorem integrable_iff_integrable_abs_det_fderiv_mul
    (chart : ℝ × ℝ → ℝ × ℝ)
    (derivative : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ)
    (hderivative : ∀ z, HasFDerivAt chart (derivative z) z)
    (hbijective : Function.Bijective chart)
    (g : ℝ × ℝ → ℝ) :
    Integrable g volume ↔
      Integrable (fun z => |(derivative z).det| * g (chart z)) volume := by
  have hchange := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (μ := volume) (s := (Set.univ : Set (ℝ × ℝ)))
    MeasurableSet.univ
    (fun z _ => (hderivative z).hasFDerivWithinAt)
    hbijective.injective.injOn g
  have himage : chart '' (Set.univ : Set (ℝ × ℝ)) = Set.univ :=
    Set.image_univ_of_surjective hbijective.surjective
  rw [himage] at hchange
  simpa only [IntegrableOn, Measure.restrict_univ, smul_eq_mul] using hchange

end

end VPSP.P1TwoVariableTubeJacobian

#print axioms VPSP.P1TwoVariableTubeJacobian.integral_eq_integral_abs_det_fderiv_mul
#print axioms VPSP.P1TwoVariableTubeJacobian.integrable_iff_integrable_abs_det_fderiv_mul
#print axioms VPSP.P1TwoVariableTubeJacobian.integralOn_image_eq_integralOn_abs_det_fderiv_mul
#print axioms VPSP.P1TwoVariableTubeJacobian.integrableOn_image_iff_integrableOn_abs_det_fderiv_mul
