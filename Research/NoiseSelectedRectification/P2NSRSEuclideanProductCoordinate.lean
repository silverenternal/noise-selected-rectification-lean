import Research.NoiseSelectedRectification.P1CleanStratumLocalRecognition
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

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

/-- The transported Euclidean derivative is itself a genuine continuous linear
equivalence.  This is a topology-and-finite-dimension fact only; its metric
Jacobian is calibrated separately through the explicit normal/tangent block
form rather than through the raw max-norm product equivalence. -/
noncomputable def euclideanRankSelectedProductDerivativeEquiv
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    E ≃L[ℝ] WithLp 2
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) :=
  (rankSelectedOrthogonalProductDerivativeEquiv f hf x).trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      ((fderiv ℝ f x).toLinearMap.range)
      ((fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker)).symm

omit [FiniteDimensional ℝ F] in
/-- The continuous-linear component of the preceding equivalence is exactly
the Euclidean rank-selected derivative; no unverified coordinate replacement
occurs in the transport. -/
theorem coe_euclideanRankSelectedProductDerivativeEquiv
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    (euclideanRankSelectedProductDerivativeEquiv f hf x).toContinuousLinearMap =
      euclideanRankSelectedProductDerivative f hf x := by
  rfl

/-- The actual rank-selected residual/tangent coordinate, transported to the
Euclidean product used by normal Gaussian integration.  The underlying fibre
recognition is unchanged from the IFT coordinate; `WithLp.toLp` only changes
the normed target structure. -/
noncomputable def euclideanRankSelectedProductCoordinate
    (f : E → F) (_hf : ContDiff ℝ 1 f) (x z : E) :
    WithLp 2
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) :=
  WithLp.toLp 2
    (derivativeRangeResidual f x z,
      orthogonalKernelCoordinate (fderiv ℝ (derivativeRangeResidual f x) x) (z - x))

/-- The same local IFT chart, post-composed with the canonical homeomorphism
from the raw product into the Euclidean `WithLp 2` product.  It is an actual
open partial homeomorphism, so subsequent physical tube cells retain the
original source and target ownership rather than acquiring a second atlas. -/
noncomputable def euclideanRankSelectedProductChart
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    OpenPartialHomeomorph E (WithLp 2
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker)) :=
  (rankSelectedOrthogonalProductChart f hf x).transHomeomorph
    (WithLp.homeomorphProd 2
      ((fderiv ℝ f x).toLinearMap.range)
      ((fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker)).symm

omit [FiniteDimensional ℝ F] in
/-- Euclideanisation does not create a new source-side atlas: its local chart
source is definitionally the source of the original rank-selected IFT chart. -/
theorem euclideanRankSelectedProductChart_source
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    (euclideanRankSelectedProductChart f hf x).source =
      (rankSelectedOrthogonalProductChart f hf x).source := rfl

omit [FiniteDimensional ℝ F] in
/-- Target membership is transported by the literal `WithLp.ofLp` map back to
the original IFT target.  Thus all existing target-validity and ownership
facts can be reused with an explicit metric transport. -/
theorem mem_euclideanRankSelectedProductChart_target_iff
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (q : WithLp 2 ((fderiv ℝ f x).toLinearMap.range ×
      (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker)) :
    q ∈ (euclideanRankSelectedProductChart f hf x).target ↔
      WithLp.ofLp q ∈ (rankSelectedOrthogonalProductChart f hf x).target := Iff.rfl

omit [FiniteDimensional ℝ F] in
/-- The physical inverse is unchanged after converting Euclidean coordinates
back to the IFT's raw product representation. -/
theorem euclideanRankSelectedProductChart_symm_apply
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (q : WithLp 2 ((fderiv ℝ f x).toLinearMap.range ×
      (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker)) :
    (euclideanRankSelectedProductChart f hf x).symm q =
      (rankSelectedOrthogonalProductChart f hf x).symm (WithLp.ofLp q) := rfl

omit [FiniteDimensional ℝ F] in
/-- The Euclidean chart is pointwise the explicit transported coordinate. -/
theorem euclideanRankSelectedProductChart_apply
    (f : E → F) (hf : ContDiff ℝ 1 f) (x z : E) :
    euclideanRankSelectedProductChart f hf x z =
      euclideanRankSelectedProductCoordinate f hf x z := by
  rfl

omit [FiniteDimensional ℝ F] in
/-- The Euclideanised coordinate has the transported actual strict derivative
at its selected base point; no new differentiability field is supplied. -/
theorem hasStrictFDerivAt_euclideanRankSelectedProductCoordinate
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    HasStrictFDerivAt (euclideanRankSelectedProductCoordinate f hf x)
      (euclideanRankSelectedProductDerivative f hf x) x := by
  let transport :
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) →L[ℝ]
      WithLp 2
        ((fderiv ℝ f x).toLinearMap.range ×
          (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      ((fderiv ℝ f x).toLinearMap.range)
      ((fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker)).symm.toContinuousLinearMap
  change HasStrictFDerivAt
    (transport ∘ fun z => (derivativeRangeResidual f x z,
      orthogonalKernelCoordinate (fderiv ℝ (derivativeRangeResidual f x) x) (z - x)))
    (transport.comp (rankSelectedOrthogonalProductDerivative f hf x)) x
  exact transport.hasStrictFDerivAt.comp x
    (hasStrictFDerivAt_rankSelectedOrthogonalProductCoordinate f hf x)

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

omit [FiniteDimensional ℝ F] in
/-- The Euclidean derivative has the literal normal--tangent block form.  This
is stronger than the norm identity: after the genuine orthogonal splitting of
the source, the normal block is the true range-selected derivative and the
tangent block is the identity.  It is the linear J1 input for a subsequent
intrinsic `normDet` calculation. -/
theorem euclideanRankSelectedProductDerivative_normal_add_tangent_apply
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (n : submersionNormalSpace f x)
    (k : (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) :
    euclideanRankSelectedProductDerivative f hf x ((n : E) + (k : E)) =
      WithLp.toLp 2 (rankSelectedNormalRestriction f x n, k) := by
  simp only [euclideanRankSelectedProductDerivative, ContinuousLinearMap.comp_apply, map_add]
  rw [rankSelectedOrthogonalProductDerivative_apply_originalNormal]
  change (WithLp.prodContinuousLinearEquiv 2 ℝ
      ((fderiv ℝ f x).toLinearMap.range)
      ((fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker)).symm
      (((rankSelectedNormalRestriction f x) n, 0) +
        orthogonalSubmersionChartDerivative
          (fderiv ℝ (derivativeRangeResidual f x) x) (k : E)) = _
  rw [orthogonalSubmersionChartDerivative_apply_tangent]
  simp

end
end VPSP.P2NSRSEuclideanProductCoordinate

#print axioms VPSP.P2NSRSEuclideanProductCoordinate.euclideanRankSelectedProductDerivative
#print axioms VPSP.P2NSRSEuclideanProductCoordinate.euclideanRankSelectedProductDerivativeEquiv
#print axioms VPSP.P2NSRSEuclideanProductCoordinate.coe_euclideanRankSelectedProductDerivativeEquiv
#print axioms VPSP.P2NSRSEuclideanProductCoordinate.euclideanRankSelectedProductCoordinate
#print axioms VPSP.P2NSRSEuclideanProductCoordinate.euclideanRankSelectedProductChart
#print axioms VPSP.P2NSRSEuclideanProductCoordinate.euclideanRankSelectedProductChart_source
#print axioms VPSP.P2NSRSEuclideanProductCoordinate.mem_euclideanRankSelectedProductChart_target_iff
#print axioms VPSP.P2NSRSEuclideanProductCoordinate.euclideanRankSelectedProductChart_symm_apply
#print axioms VPSP.P2NSRSEuclideanProductCoordinate.euclideanRankSelectedProductChart_apply
#print axioms VPSP.P2NSRSEuclideanProductCoordinate.hasStrictFDerivAt_euclideanRankSelectedProductCoordinate
#print axioms VPSP.P2NSRSEuclideanProductCoordinate.sq_norm_euclideanRankSelectedProductDerivative_normal_add_tangent
#print axioms VPSP.P2NSRSEuclideanProductCoordinate.euclideanRankSelectedProductDerivative_normal_add_tangent_apply
