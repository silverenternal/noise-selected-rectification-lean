import Research.NoiseSelectedRectification.P1FiniteDimensionalTubeJacobian
import Research.NoiseSelectedRectification.P1FiniteOutputNormalGram

/-!
# Conditional local normal-chart change of variables

Mathlib provides a rigorous change-of-variables theorem for an injective
square chart.  A submersion implicit chart instead takes values in
`F × ker(DF(x))`.  This module ambientizes that local product chart through
an explicitly supplied linear equivalence and proves the strongest resulting
local integral identity available from the existing API.

The nontrivial analytic bridge is kept explicit: identifying the absolute
determinant of the ambientized chart with
`tangentDensity * sqrt(det(DF DF†))` is a hypothesis, not an invented coarea
theorem.  Under that exact identity, the local COV formula exposes the
canonical normal Jacobian in the integrand.
-/

namespace VPSP.P1LocalNormalChartCoV

open MeasureTheory Set
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1FiniteDimensionalTubeJacobian
open VPSP.P1FiniteOutputNormalGram

noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E]
  [hvolume : Measure.IsAddHaarMeasure (volume : Measure E)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Turn the actual implicit local product chart into a square ambient chart
by an explicit target-coordinate equivalence.  The equivalence is a local
coordinate choice; its volume normalization is *not* silently assumed. -/
def ambientizedSubmersionChart
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (hsubmersion : (fderiv ℝ f x).toLinearMap.range = ⊤)
    (targetToAmbient : (F × (fderiv ℝ f x).ker) ≃L[ℝ] E) : E → E :=
  fun y => targetToAmbient (submersionLocalProductChart f hf x hsubmersion y)

omit [MeasureSpace E] [BorelSpace E] hvolume in
/-- The local implicit-product target has exactly the ambient dimension at a
true finite-dimensional submersion point. -/
theorem finrank_submersionLocalProductTarget_eq
    (f : E → F) (x : E)
    (hsubmersion : (fderiv ℝ f x).toLinearMap.range = ⊤) :
    Module.finrank ℝ (F × (fderiv ℝ f x).ker) = Module.finrank ℝ E := by
  calc
    Module.finrank ℝ (F × (fderiv ℝ f x).ker) =
        Module.finrank ℝ F + Module.finrank ℝ (fderiv ℝ f x).toLinearMap.ker :=
      Module.finrank_prod
    _ = Module.finrank ℝ (fderiv ℝ f x).toLinearMap.range +
        Module.finrank ℝ (fderiv ℝ f x).toLinearMap.ker := by
      rw [hsubmersion]
      simp
    _ = Module.finrank ℝ E :=
      (fderiv ℝ f x).toLinearMap.finrank_range_add_finrank_ker

omit [MeasureSpace E] [BorelSpace E] hvolume in
/-- A finite-dimensional target-coordinate equivalence always exists at a
submersion point.  It is deliberately only a coordinate choice: no claim is
made that Mathlib's basis-selected equivalence is volume preserving. -/
noncomputable def someSubmersionTargetToAmbient
    (f : E → F) (x : E)
    (hsubmersion : (fderiv ℝ f x).toLinearMap.range = ⊤) :
    (F × (fderiv ℝ f x).ker) ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofFinrankEq
    (finrank_submersionLocalProductTarget_eq f x hsubmersion)

omit [MeasureSpace E] [BorelSpace E] hvolume in
/-- The real residual is recovered exactly from the ambientized chart by
undoing the explicitly supplied target-coordinate equivalence. -/
theorem ambientizedSubmersionChart_recovers_residual
    (f : E → F) (hf : ContDiff ℝ 1 f) (x y : E)
    (hsubmersion : (fderiv ℝ f x).toLinearMap.range = ⊤)
    (targetToAmbient : (F × (fderiv ℝ f x).ker) ≃L[ℝ] E) :
    (targetToAmbient.symm (ambientizedSubmersionChart f hf x hsubmersion targetToAmbient y)).fst =
      f y := by
  simp only [ambientizedSubmersionChart, ContinuousLinearEquiv.symm_apply_apply]
  exact submersionLocalProductChart_fst f hf x y hsubmersion

omit [MeasureSpace E] [BorelSpace E] hvolume in
/-- Ambientization preserves the actual local injectivity supplied by the
implicit-function chart; no global injectivity of `f` is claimed. -/
theorem ambientizedSubmersionChart_injOn_source
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (hsubmersion : (fderiv ℝ f x).toLinearMap.range = ⊤)
    (targetToAmbient : (F × (fderiv ℝ f x).ker) ≃L[ℝ] E) :
    Set.InjOn (ambientizedSubmersionChart f hf x hsubmersion targetToAmbient)
      (submersionLocalProductChart f hf x hsubmersion).source := by
  intro y hy z hz heq
  apply (submersionLocalProductChart f hf x hsubmersion).injOn hy hz
  apply targetToAmbient.injective
  exact heq

/-- The honest square-chart COV identity for any measurable subset of the
actual implicit-chart source.  Differentiability of the ambientized chart is
an explicit premise because Mathlib's implicit-chart API supplies the local
homeomorphism but not this determinant formula. -/
theorem integralOn_ambientizedSubmersionChart_image_eq_integralOn_abs_det
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (hsubmersion : (fderiv ℝ f x).toLinearMap.range = ⊤)
    (targetToAmbient : (F × (fderiv ℝ f x).ker) ≃L[ℝ] E)
    (derivative : E → E →L[ℝ] E) (s : Set E) (hs : MeasurableSet s)
    (hsource : s ⊆ (submersionLocalProductChart f hf x hsubmersion).source)
    (hderivative : ∀ z ∈ s,
      HasFDerivWithinAt (ambientizedSubmersionChart f hf x hsubmersion targetToAmbient)
        (derivative z) s z)
    (g : E → ℝ) :
    ∫ w in ambientizedSubmersionChart f hf x hsubmersion targetToAmbient '' s, g w =
      ∫ z in s, |(derivative z).det| *
        g (ambientizedSubmersionChart f hf x hsubmersion targetToAmbient z) := by
  exact integralOn_image_eq_integralOn_abs_det_fderiv_mul
    (ambientizedSubmersionChart f hf x hsubmersion targetToAmbient)
    derivative s hs hderivative
    (Set.InjOn.mono hsource
      (ambientizedSubmersionChart_injOn_source f hf x hsubmersion targetToAmbient)) g

/-- If the proved/assumed chart determinant factorization is exactly
`tangentDensity * J⊥(DF)`, then the local COV formula has the desired
normal-Jacobian form.  This is conditional precisely at the nontrivial point:
the factorization is not derivable merely from the implicit-function theorem.
-/
theorem integralOn_ambientizedSubmersionChart_image_eq_integralOn_normalJacobian
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (hsubmersion : (fderiv ℝ f x).toLinearMap.range = ⊤)
    (targetToAmbient : (F × (fderiv ℝ f x).ker) ≃L[ℝ] E)
    (derivative : E → E →L[ℝ] E) (tangentDensity : E → ℝ)
    (s : Set E) (hs : MeasurableSet s)
    (hsource : s ⊆ (submersionLocalProductChart f hf x hsubmersion).source)
    (hderivative : ∀ z ∈ s,
      HasFDerivWithinAt (ambientizedSubmersionChart f hf x hsubmersion targetToAmbient)
        (derivative z) s z)
    (hfactor : ∀ z ∈ s, |(derivative z).det| =
      tangentDensity z * submersionResidualGramJacobian f z)
    (g : E → ℝ) :
    ∫ w in ambientizedSubmersionChart f hf x hsubmersion targetToAmbient '' s, g w =
      ∫ z in s, tangentDensity z * submersionResidualGramJacobian f z *
        g (ambientizedSubmersionChart f hf x hsubmersion targetToAmbient z) := by
  calc
    ∫ w in ambientizedSubmersionChart f hf x hsubmersion targetToAmbient '' s, g w =
        ∫ z in s, |(derivative z).det| *
          g (ambientizedSubmersionChart f hf x hsubmersion targetToAmbient z) :=
      integralOn_ambientizedSubmersionChart_image_eq_integralOn_abs_det
        f hf x hsubmersion targetToAmbient derivative s hs hsource hderivative g
    _ = ∫ z in s, tangentDensity z * submersionResidualGramJacobian f z *
          g (ambientizedSubmersionChart f hf x hsubmersion targetToAmbient z) := by
      refine setIntegral_congr_fun hs fun z hz => ?_
      rw [hfactor z hz]

/-- A residual-observable specialization.  The target integrand is written
in local product coordinates, while the source integrand is the same
observable evaluated at the true nonlinear residual `f z`.  This is the
closest certified local coarea-shaped identity obtainable from square COV
without a separate fibre/Hausdorff disintegration theorem. -/
theorem integralOn_local_residual_observable_eq_integralOn_normalJacobian
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (hsubmersion : (fderiv ℝ f x).toLinearMap.range = ⊤)
    (targetToAmbient : (F × (fderiv ℝ f x).ker) ≃L[ℝ] E)
    (derivative : E → E →L[ℝ] E) (tangentDensity : E → ℝ)
    (s : Set E) (hs : MeasurableSet s)
    (hsource : s ⊆ (submersionLocalProductChart f hf x hsubmersion).source)
    (hderivative : ∀ z ∈ s,
      HasFDerivWithinAt (ambientizedSubmersionChart f hf x hsubmersion targetToAmbient)
        (derivative z) s z)
    (hfactor : ∀ z ∈ s, |(derivative z).det| =
      tangentDensity z * submersionResidualGramJacobian f z)
    (residualObservable : F → ℝ) :
    ∫ w in ambientizedSubmersionChart f hf x hsubmersion targetToAmbient '' s,
        residualObservable (targetToAmbient.symm w).fst =
      ∫ z in s, tangentDensity z * submersionResidualGramJacobian f z *
        residualObservable (f z) := by
  calc
    ∫ w in ambientizedSubmersionChart f hf x hsubmersion targetToAmbient '' s,
        residualObservable (targetToAmbient.symm w).fst =
      ∫ z in s, tangentDensity z * submersionResidualGramJacobian f z *
        (fun w => residualObservable (targetToAmbient.symm w).fst)
          (ambientizedSubmersionChart f hf x hsubmersion targetToAmbient z) :=
      integralOn_ambientizedSubmersionChart_image_eq_integralOn_normalJacobian
        f hf x hsubmersion targetToAmbient derivative tangentDensity s hs hsource hderivative
        hfactor (fun w => residualObservable (targetToAmbient.symm w).fst)
    _ = ∫ z in s, tangentDensity z * submersionResidualGramJacobian f z *
          residualObservable (f z) := by
      refine setIntegral_congr_fun hs fun z hz => ?_
      change tangentDensity z * submersionResidualGramJacobian f z *
          residualObservable
            (targetToAmbient.symm
              (ambientizedSubmersionChart f hf x hsubmersion targetToAmbient z)).fst =
        tangentDensity z * submersionResidualGramJacobian f z * residualObservable (f z)
      rw [ambientizedSubmersionChart_recovers_residual f hf x z hsubmersion targetToAmbient]

end

end VPSP.P1LocalNormalChartCoV

#print axioms VPSP.P1LocalNormalChartCoV.ambientizedSubmersionChart_recovers_residual
#print axioms VPSP.P1LocalNormalChartCoV.ambientizedSubmersionChart_injOn_source
#print axioms VPSP.P1LocalNormalChartCoV.finrank_submersionLocalProductTarget_eq
#print axioms VPSP.P1LocalNormalChartCoV.someSubmersionTargetToAmbient
#print axioms VPSP.P1LocalNormalChartCoV.integralOn_ambientizedSubmersionChart_image_eq_integralOn_abs_det
#print axioms VPSP.P1LocalNormalChartCoV.integralOn_ambientizedSubmersionChart_image_eq_integralOn_normalJacobian
#print axioms VPSP.P1LocalNormalChartCoV.integralOn_local_residual_observable_eq_integralOn_normalJacobian
