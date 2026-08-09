import Research.NoiseSelectedRectification.P1FiniteDimensionalTubeJacobian
import Research.NoiseSelectedRectification.P1RectangularNormalGram

/-!
# Inverse residual-chart change of variables

P2 uses residual coordinates in the direction opposite to the direct normal
residual map.  This module makes that orientation explicit: once an actual
square inverse chart has been constructed and its determinant identified, its
Jacobian enters the local posterior coefficient as `1 / J`, not `J`.

The inverse-chart construction and determinant identity remain hypotheses of
this local bridge.  They cannot be manufactured from a rank assertion.
-/

namespace VPSP.P2InverseResidualChartCoV

open MeasureTheory Set
open VPSP.P1FiniteDimensionalTubeJacobian
open VPSP.P1RectangularNormalGram

noncomputable section

variable {E U V : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The correct local COV formula for an inverse residual chart.  `normalMap`
is the direct normal derivative.  The determinant premise is deliberately
about the inverse chart and hence contains the reciprocal Gram factor. -/
theorem integralOn_inverseResidualChart_image_eq_integralOn_reciprocalNormalGram
    (inverseChart : E → E) (derivative : E → E →L[ℝ] E)
    (normalMap : U →L[ℝ] V) (tangentDensity : E → ℝ)
    (s : Set E) (hs : MeasurableSet s)
    (hderivative : ∀ z ∈ s,
      HasFDerivWithinAt inverseChart (derivative z) s z)
    (hinjective : Set.InjOn inverseChart s)
    (hdet : ∀ z ∈ s, |(derivative z).det| =
      tangentDensity z / normalGramFactor normalMap)
    (g : E → ℝ) :
    ∫ w in inverseChart '' s, g w ∂volume =
      ∫ z in s, (tangentDensity z / normalGramFactor normalMap) *
        g (inverseChart z) ∂volume := by
  calc
    ∫ w in inverseChart '' s, g w ∂volume =
        ∫ z in s, |(derivative z).det| * g (inverseChart z) ∂volume :=
      integralOn_image_eq_integralOn_abs_det_fderiv_mul
        inverseChart derivative s hs hderivative hinjective g
    _ = ∫ z in s, (tangentDensity z / normalGramFactor normalMap) *
        g (inverseChart z) ∂volume := by
      refine setIntegral_congr_fun hs fun z hz => ?_
      rw [hdet z hz]

/-- Injectivity of the actual direct normal derivative makes the reciprocal
factor well-defined and positive.  This is the exact local nondegeneracy
check that must accompany the inverse-chart determinant identity. -/
theorem reciprocal_normalGram_pos_of_injective
    (normalMap : U →L[ℝ] V) (hinjective : Function.Injective normalMap) :
    0 < (normalGramFactor normalMap)⁻¹ := by
  exact inv_pos.mpr (normalGramFactor_pos_of_injective normalMap hinjective)

end

end VPSP.P2InverseResidualChartCoV

#print axioms VPSP.P2InverseResidualChartCoV.integralOn_inverseResidualChart_image_eq_integralOn_reciprocalNormalGram
#print axioms VPSP.P2InverseResidualChartCoV.reciprocal_normalGram_pos_of_injective
