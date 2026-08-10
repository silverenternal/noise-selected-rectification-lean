import Research.NoiseSelectedRectification.P1CleanStratumLocalRecognition
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Euclidean rank-selected product coordinates

The topological implicit-function chart uses Lean's ordinary product type,
whose default norm is the max norm.  That is appropriate for local topology
but not for a Euclidean normal-volume or Gaussian calculation.  This module
introduces the explicit `WithLp 2` transport used at those measure-theoretic
boundaries.  It changes no fibre or chart ownership; it only makes the metric
choice explicit.
-/

namespace VPSP.P2NSRSEuclideanProductCoordinate

open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1CleanStratumLocalRecognition
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1OrthogonalSubmersionProductChart
open VPSP.P1ProjectedDerivativeRankChart

noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The rank-selected derivative, transported from the IFT's max-norm product
target to its explicit Euclidean `L²` product realisation. -/
noncomputable def euclideanRankSelectedProductDerivative
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    E →L[ℝ] WithLp 2
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ
    ((fderiv ℝ f x).toLinearMap.range)
    ((fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker)).symm.toContinuousLinearMap.comp
      (rankSelectedOrthogonalProductDerivative f hf x)

omit [FiniteDimensional ℝ F] in
/-- In the explicit Euclidean target, the actual derivative separates normal
and tangent directions with the Pythagorean metric identity.  This is false
for the raw max-norm product and is therefore stated only after the transport.
-/
theorem sq_norm_euclideanRankSelectedProductDerivative_normal_add_tangent
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (n : submersionNormalSpace f x)
    (k : (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) :
    ‖euclideanRankSelectedProductDerivative f hf x ((n : E) + (k : E))‖ ^ 2 =
      ‖rankSelectedNormalRestriction f x n‖ ^ 2 + ‖k‖ ^ 2 := by
  simp only [euclideanRankSelectedProductDerivative, ContinuousLinearMap.comp_apply, map_add]
  rw [rankSelectedOrthogonalProductDerivative_apply_originalNormal]
  change ‖(WithLp.prodContinuousLinearEquiv 2 ℝ
      ((fderiv ℝ f x).toLinearMap.range)
      ((fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker)).symm
      (((rankSelectedNormalRestriction f x) n, 0) +
        orthogonalSubmersionChartDerivative
          (fderiv ℝ (derivativeRangeResidual f x) x) (k : E))‖ ^ 2 = _
  rw [orthogonalSubmersionChartDerivative_apply_tangent]
  simp only [Prod.mk_add_mk, add_zero, zero_add,
    WithLp.prodContinuousLinearEquiv_symm_apply]
  exact WithLp.prod_norm_sq_eq_of_L2 _

end
end VPSP.P2NSRSEuclideanProductCoordinate

#print axioms VPSP.P2NSRSEuclideanProductCoordinate.euclideanRankSelectedProductDerivative
#print axioms VPSP.P2NSRSEuclideanProductCoordinate.sq_norm_euclideanRankSelectedProductDerivative_normal_add_tangent
