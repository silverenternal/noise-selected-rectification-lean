import Research.NoiseSelectedRectification.P1CleanStratumProductTube
import Research.NoiseSelectedRectification.P1FiniteDimensionalTubeJacobian

/-!
# Change of variables for a rank-selected local product chart

This module attaches Mathlib's square-chart change-of-variables theorem to
the *actual* rank-selected IFT product chart.  It is deliberately narrower
than a nonlinear coarea theorem: an explicit ambient linear target coordinate
is supplied, and any use of an original (unprojected) residual must exhibit a
pointwise local factorization through the projected residual coordinate.

Thus the theorem is a real local COV bridge usable by P1's tube estimates,
while keeping visible the two facts a future clean-fibre proof still has to
provide: a smooth/injective chart on the selected coordinate domain and an
actual residual-profile identity.  No determinant normalization is silently
attached to the arbitrary target equivalence.
-/

namespace VPSP.P1RankSelectedProductCoV

open MeasureTheory Set
open VPSP.P1FiniteDimensionalTubeJacobian
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1CleanStratumLocalGeometry

noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E]
  [hvolume : Measure.IsAddHaarMeasure (volume : Measure E)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Turn the genuine rank-selected IFT coordinate into a square ambient
coordinate through an explicit linear equivalence.  This is only an ambient
coordinate choice: its determinant is retained in the supplied derivative
field below rather than declared to be volume preserving. -/
def ambientizedRankSelectedProductChart
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (target_to_ambient :
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) ≃L[ℝ] E) :
    E → E :=
  fun z => target_to_ambient (rankSelectedOrthogonalProductChart f hf x z)

omit [MeasureSpace E] [BorelSpace E] hvolume [FiniteDimensional ℝ F] in
/-- Undoing the supplied ambient target coordinate recovers the literal
rank-selected product coordinate. -/
theorem target_coordinate_of_ambientizedRankSelectedProductChart
    (f : E → F) (hf : ContDiff ℝ 1 f) (x z : E)
    (target_to_ambient :
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) ≃L[ℝ] E) :
    target_to_ambient.symm (ambientizedRankSelectedProductChart f hf x target_to_ambient z) =
      rankSelectedOrthogonalProductChart f hf x z := by
  simp [ambientizedRankSelectedProductChart]

omit [MeasureSpace E] [BorelSpace E] hvolume [FiniteDimensional ℝ F] in
/-- The first coordinate of the ambientized chart is the frozen projected
residual, exactly rather than asymptotically. -/
theorem ambientizedRankSelectedProductChart_fst
    (f : E → F) (hf : ContDiff ℝ 1 f) (x z : E)
    (target_to_ambient :
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) ≃L[ℝ] E) :
    (target_to_ambient.symm
      (ambientizedRankSelectedProductChart f hf x target_to_ambient z)).fst =
      derivativeRangeProjection (fderiv ℝ f x) (f z) := by
  rw [target_coordinate_of_ambientizedRankSelectedProductChart]
  exact rankSelectedOrthogonalProductChart_fst f hf x z

omit [MeasureSpace E] [BorelSpace E] hvolume [FiniteDimensional ℝ F] in
/-- Ambientization preserves the actual local chart injectivity.  No global
injectivity of the residual or of the inverse coordinate is asserted. -/
theorem ambientizedRankSelectedProductChart_injOn_source
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (target_to_ambient :
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) ≃L[ℝ] E) :
    Set.InjOn (ambientizedRankSelectedProductChart f hf x target_to_ambient)
      (rankSelectedOrthogonalProductChart f hf x).source := by
  intro y hy z hz heq
  apply (rankSelectedOrthogonalProductChart f hf x).injOn hy hz
  apply target_to_ambient.injective
  exact heq

omit [FiniteDimensional ℝ F] in
/-- The honest square-chart COV formula for a measurable subset of the
rank-selected IFT source.  Differentiability and the derivative are explicit
arguments because the IFT chart itself is not being treated as an already
certified normal-bundle/coarea parametrization. -/
theorem integralOn_ambientizedRankSelectedProductChart_image_eq_integralOn_abs_det
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (target_to_ambient :
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) ≃L[ℝ] E)
    (derivative : E → E →L[ℝ] E) (s : Set E) (hs : MeasurableSet s)
    (hsource : s ⊆ (rankSelectedOrthogonalProductChart f hf x).source)
    (hderivative : ∀ z ∈ s,
      HasFDerivWithinAt (ambientizedRankSelectedProductChart f hf x target_to_ambient)
        (derivative z) s z)
    (g : E → ℝ) :
    ∫ w in ambientizedRankSelectedProductChart f hf x target_to_ambient '' s, g w =
      ∫ z in s, |(derivative z).det| *
        g (ambientizedRankSelectedProductChart f hf x target_to_ambient z) := by
  exact integralOn_image_eq_integralOn_abs_det_fderiv_mul
    (ambientizedRankSelectedProductChart f hf x target_to_ambient)
    derivative s hs hderivative
    (Set.InjOn.mono hsource
      (ambientizedRankSelectedProductChart_injOn_source f hf x target_to_ambient)) g

omit [FiniteDimensional ℝ F] in
/-- A projected-residual observable has an exact local COV expression in the
ambientized rank-selected coordinates.  This is the direct interface to the
Gaussian-profile part of a tube argument. -/
theorem integralOn_ambientizedRankSelectedProductChart_image_eq_projectedProfile
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (target_to_ambient :
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) ≃L[ℝ] E)
    (derivative : E → E →L[ℝ] E) (s : Set E) (hs : MeasurableSet s)
    (hsource : s ⊆ (rankSelectedOrthogonalProductChart f hf x).source)
    (hderivative : ∀ z ∈ s,
      HasFDerivWithinAt (ambientizedRankSelectedProductChart f hf x target_to_ambient)
        (derivative z) s z)
    (profile : (fderiv ℝ f x).toLinearMap.range → ℝ) :
    ∫ w in ambientizedRankSelectedProductChart f hf x target_to_ambient '' s,
        profile (target_to_ambient.symm w).fst =
      ∫ z in s, |(derivative z).det| *
        profile (derivativeRangeProjection (fderiv ℝ f x) (f z)) := by
  calc
    ∫ w in ambientizedRankSelectedProductChart f hf x target_to_ambient '' s,
        profile (target_to_ambient.symm w).fst =
        ∫ z in s, |(derivative z).det| *
          (fun w => profile (target_to_ambient.symm w).fst)
            (ambientizedRankSelectedProductChart f hf x target_to_ambient z) :=
      integralOn_ambientizedRankSelectedProductChart_image_eq_integralOn_abs_det
        f hf x target_to_ambient derivative s hs hsource hderivative
        (fun w => profile (target_to_ambient.symm w).fst)
    _ = ∫ z in s, |(derivative z).det| *
        profile (derivativeRangeProjection (fderiv ℝ f x) (f z)) := by
      refine setIntegral_congr_fun hs fun z hz => ?_
      change |(derivative z).det| *
        profile (target_to_ambient.symm
          (ambientizedRankSelectedProductChart f hf x target_to_ambient z)).fst =
        |(derivative z).det| *
          profile (derivativeRangeProjection (fderiv ℝ f x) (f z))
      rw [ambientizedRankSelectedProductChart_fst f hf x z target_to_ambient]

omit [FiniteDimensional ℝ F] in
/-- If a raw residual observable is explicitly known to factor through the
frozen projected residual on the chart set, the preceding COV formula is an
actual formula for the raw residual observable.  The factorization is a
premise because it is the nonlinear clean-fibre/content-of-constant-rank
bridge; it cannot be recovered from `rank (DF x)` alone. -/
theorem integralOn_ambientizedRankSelectedProductChart_image_eq_rawProfile_of_factorization
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (target_to_ambient :
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) ≃L[ℝ] E)
    (derivative : E → E →L[ℝ] E) (s : Set E) (hs : MeasurableSet s)
    (hsource : s ⊆ (rankSelectedOrthogonalProductChart f hf x).source)
    (hderivative : ∀ z ∈ s,
      HasFDerivWithinAt (ambientizedRankSelectedProductChart f hf x target_to_ambient)
        (derivative z) s z)
    (raw_profile : F → ℝ)
    (projected_profile : (fderiv ℝ f x).toLinearMap.range → ℝ)
    (hprofile : ∀ z ∈ s,
      raw_profile (f z) =
        projected_profile (derivativeRangeProjection (fderiv ℝ f x) (f z))) :
    ∫ w in ambientizedRankSelectedProductChart f hf x target_to_ambient '' s,
        projected_profile (target_to_ambient.symm w).fst =
      ∫ z in s, |(derivative z).det| * raw_profile (f z) := by
  rw [integralOn_ambientizedRankSelectedProductChart_image_eq_projectedProfile
    f hf x target_to_ambient derivative s hs hsource hderivative projected_profile]
  refine setIntegral_congr_fun hs fun z hz => ?_
  rw [← hprofile z hz]

end

end VPSP.P1RankSelectedProductCoV

#print axioms VPSP.P1RankSelectedProductCoV.target_coordinate_of_ambientizedRankSelectedProductChart
#print axioms VPSP.P1RankSelectedProductCoV.ambientizedRankSelectedProductChart_fst
#print axioms VPSP.P1RankSelectedProductCoV.ambientizedRankSelectedProductChart_injOn_source
#print axioms VPSP.P1RankSelectedProductCoV.integralOn_ambientizedRankSelectedProductChart_image_eq_integralOn_abs_det
#print axioms VPSP.P1RankSelectedProductCoV.integralOn_ambientizedRankSelectedProductChart_image_eq_projectedProfile
#print axioms VPSP.P1RankSelectedProductCoV.integralOn_ambientizedRankSelectedProductChart_image_eq_rawProfile_of_factorization
