import Research.NoiseSelectedRectification.P2NSRSEuclideanNormalTangentAssembly
import Research.NoiseSelectedRectification.P2NSRSEuclideanProductCoordinate
import Research.NoiseSelectedRectification.P2NSRSNormalGramBase
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Cross-type derivative Radon--Nikodym calibration for G2-2

The rank-selected derivative has distinct ambient and product-coordinate
codomains.  Closing its codomain by the checked orthogonal assembly reduces
change of variables to an ambient endomorphism.  The resulting exact formula
uses the normal Gram factor as a source density.  Thus it proves a weighted
calibration; it does not assert the false unweighted product-volume identity.
-/
namespace VPSP.G2_2CrossTypeRNCalibration20260923

open MeasureTheory Set
open scoped ENNReal
open VPSP.P1CleanStratumLocalGeometry VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1FiniteDimensionalSubmersionNormal VPSP.P1RectangularNormalGram
open VPSP.P2NSRSEuclideanNormalTangentAssembly
open VPSP.P2NSRSEuclideanProductCoordinate

noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The isometric closing from the rank-selected Euclidean product target
back to the ambient Euclidean space. -/
noncomputable def euclideanProductClosingAssembly
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    WithLp 2 ((fderiv ℝ f x).toLinearMap.range ×
      (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) ≃ₗᵢ[ℝ] E :=
  (euclideanProductBlockClosingIsometry f hf x).trans
    (euclideanNormalTangentAssembly f x)

/-- The closed derivative is the rank-selected derivative followed by the
orthogonal closing assembly. -/
noncomputable def closedEuclideanRankSelectedDerivativeEquiv
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) : E ≃L[ℝ] E :=
  (euclideanRankSelectedProductDerivativeEquiv f hf x).trans
    (euclideanProductClosingAssembly f hf x).toContinuousLinearEquiv

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] in
/-- Closing the cross-type derivative by a unit-volume isometry preserves its
metric determinant. -/
theorem normDet_closedEuclideanRankSelectedDerivative_eq_normalGramFactor
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    (closedEuclideanRankSelectedDerivativeEquiv f hf x).toContinuousLinearMap.toLinearMap.normDet =
      normalGramFactor (submersionNormalRestriction f x) := by
  unfold closedEuclideanRankSelectedDerivativeEquiv
  change (((euclideanProductClosingAssembly f hf x).toContinuousLinearEquiv.toContinuousLinearMap.toLinearMap) ∘ₗ
    (euclideanRankSelectedProductDerivativeEquiv f hf x).toContinuousLinearMap.toLinearMap).normDet = _
  have hdim : Module.finrank ℝ E = Module.finrank ℝ
      (WithLp 2 ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker)) :=
    (euclideanRankSelectedProductDerivativeEquiv f hf x).toLinearEquiv.finrank_eq
  rw [LinearMap.normDet_comp_of_finrank_eq _ _ hdim]
  have ha : (euclideanProductClosingAssembly f hf x).toContinuousLinearEquiv.toContinuousLinearMap.toLinearMap.normDet = 1 := by
    change (euclideanProductClosingAssembly f hf x).toLinearIsometry.toLinearMap.normDet = 1
    exact (euclideanProductClosingAssembly f hf x).toLinearIsometry.normDet_eq_one
  rw [ha, one_mul]
  rw [coe_euclideanRankSelectedProductDerivativeEquiv,
    normDet_euclideanRankSelectedProductDerivative_eq_normalGramFactor]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] in
/-- The corresponding inverse calibration is the reciprocal normal Gram
factor.  This is the base-point RN density needed if one transports ambient
volume forward without weighting it first. -/
theorem normDet_closedEuclideanRankSelectedDerivative_symm_eq_reciprocal_normalGramFactor
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    (closedEuclideanRankSelectedDerivativeEquiv f hf x).symm.toContinuousLinearMap.toLinearMap.normDet =
      (normalGramFactor (submersionNormalRestriction f x))⁻¹ := by
  let e := closedEuclideanRankSelectedDerivativeEquiv f hf x
  let a := e.toContinuousLinearMap.toLinearMap.normDet
  let b := e.symm.toContinuousLinearMap.toLinearMap.normDet
  have hdim : Module.finrank ℝ E = Module.finrank ℝ E := rfl
  have hcomp : e.toContinuousLinearMap.toLinearMap ∘ₗ
      e.symm.toContinuousLinearMap.toLinearMap = LinearMap.id := by
    exact LinearMap.ext fun q => e.apply_symm_apply q
  have hprod : 1 = a * b := by
    rw [← LinearMap.normDet_id (𝕜 := ℝ) (U := E), ← hcomp]
    exact LinearMap.normDet_comp_of_finrank_eq _ _ hdim
  have ha_eq : a = normalGramFactor (submersionNormalRestriction f x) :=
    normDet_closedEuclideanRankSelectedDerivative_eq_normalGramFactor f hf x
  have ha : a ≠ 0 := by
    rw [ha_eq]
    exact ne_of_gt (normalGramFactor_submersionNormalRestriction_pos f x)
  calc
    b = 1 * b := by ring
    _ = (a⁻¹ * a) * b := by rw [inv_mul_cancel₀ ha]
    _ = a⁻¹ * (a * b) := by ring
    _ = a⁻¹ * 1 := by rw [← hprod]
    _ = a⁻¹ := by ring
    _ = (normalGramFactor (submersionNormalRestriction f x))⁻¹ := by rw [ha_eq]

end
end VPSP.G2_2CrossTypeRNCalibration20260923

#print axioms VPSP.G2_2CrossTypeRNCalibration20260923.normDet_closedEuclideanRankSelectedDerivative_eq_normalGramFactor
#print axioms VPSP.G2_2CrossTypeRNCalibration20260923.normDet_closedEuclideanRankSelectedDerivative_symm_eq_reciprocal_normalGramFactor
