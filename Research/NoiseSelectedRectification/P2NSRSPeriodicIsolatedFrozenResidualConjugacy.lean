import Research.NoiseSelectedRectification.P2NSRSPeriodicIsolatedPlaneAffineConjugacy
import Research.NoiseSelectedRectification.P2NSRSEuclideanProductCoordinate

/-!
# Frozen projected-residual conjugacy at periodic isolated roots

At a periodic isolated root the derivative is onto the Plane. Therefore the
root-frozen range projection is the identity after coercion, and the explicit
source/output affine conjugacy transports the nonlinear projected residual.
This is the normal-coordinate atom needed before assembling the dependent
`WithLp` coordinate germ. The tangent factor is a separate subtype problem.
-/

namespace VPSP.P2NSRSPeriodicIsolatedFrozenResidualConjugacy

open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSPeriodicIsolatedPlaneAffineConjugacy
open VPSP.P2NSRSPeriodicIsolatedRankSelectedAlgebra
open VPSP.P1OrthogonalSubmersionProductChart
open VPSP.P2NSRSEuclideanProductCoordinate

noncomputable section

private theorem withLp_prodContinuousLinearEquiv_symm_apply
    (A K : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup K] [NormedSpace ℝ K] (q : A × K) :
    (WithLp.prodContinuousLinearEquiv 2 ℝ A K).symm q = WithLp.toLp 2 q := rfl

private theorem periodicPlaneForward_mem_fderiv_range_at_isolatedPoint
    (n : ℤ) (z : Plane) :
    periodicPlaneForward z ∈
      (fderiv ℝ periodicPlaneForward
        (pairToPlane (periodicIsolatedPoint n))).toLinearMap.range := by
  rw [fderiv_periodicPlaneForward_range_eq_top_at_isolatedPoint]
  simp

private theorem coe_derivativeRangeResidual_eq_periodicPlaneForward
    (n : ℤ) (z : Plane) :
    ((derivativeRangeResidual periodicPlaneForward
      (pairToPlane (periodicIsolatedPoint n)) z :
        (fderiv ℝ periodicPlaneForward
          (pairToPlane (periodicIsolatedPoint n))).toLinearMap.range) : Plane) =
      periodicPlaneForward z := by
  unfold derivativeRangeResidual
  rw [derivativeRangeProjection_apply_eq_rangeElement_of_mem
    (fderiv ℝ periodicPlaneForward (pairToPlane (periodicIsolatedPoint n)))
    (periodicPlaneForward z)
    (periodicPlaneForward_mem_fderiv_range_at_isolatedPoint n z)]

private theorem coe_periodicIsolatedPlaneOutputSignRangeEquiv
    (n : ℤ)
    (a : (fderiv ℝ periodicPlaneForward
      (pairToPlane (periodicIsolatedPoint 0))).toLinearMap.range) :
    ((periodicIsolatedPlaneOutputSignRangeEquiv n a :
      (fderiv ℝ periodicPlaneForward
        (pairToPlane (periodicIsolatedPoint n))).toLinearMap.range) : Plane) =
      periodicIsolatedPlaneOutputSign n (a : Plane) := by
  change periodicIsolatedPlaneOutputSignEquiv n (a : Plane) = _
  rw [periodicIsolatedPlaneOutputSignEquiv_apply]

/-- The frozen projected residual at root `n`, pulled back by the explicit
source translation, equals the root-zero projected residual after applying
the actual output-range equivalence. -/
theorem periodicIsolatedPlaneOutputSignRangeEquiv_derivativeRangeResidual
    (n : ℤ) (z : Plane) :
    periodicIsolatedPlaneOutputSignRangeEquiv n
      (derivativeRangeResidual periodicPlaneForward
        (pairToPlane (periodicIsolatedPoint 0)) z) =
    derivativeRangeResidual periodicPlaneForward
      (pairToPlane (periodicIsolatedPoint n))
      (periodicIsolatedPlaneSourceTranslation n z) := by
  apply Subtype.ext
  rw [coe_periodicIsolatedPlaneOutputSignRangeEquiv,
    coe_derivativeRangeResidual_eq_periodicPlaneForward,
    coe_derivativeRangeResidual_eq_periodicPlaneForward]
  exact (periodicPlaneForward_sourceOutput_conjugacy n z).symm

/-- At an isolated root the rank-selected tangent coordinate is forced to be
zero. Hence its coordinate transport is exact without an unproved claim that
the affine source translation preserves an arbitrary kernel projection. -/
theorem periodicIsolatedPlaneTangentKernelEquiv_orthogonalKernelCoordinate
    (n : ℤ) (z : Plane) :
    periodicIsolatedPlaneTangentKernelEquiv n
      (orthogonalKernelCoordinate
        (fderiv ℝ (derivativeRangeResidual periodicPlaneForward
          (pairToPlane (periodicIsolatedPoint 0)))
          (pairToPlane (periodicIsolatedPoint 0)))
        (z - pairToPlane (periodicIsolatedPoint 0))) =
    orthogonalKernelCoordinate
      (fderiv ℝ (derivativeRangeResidual periodicPlaneForward
        (pairToPlane (periodicIsolatedPoint n)))
        (pairToPlane (periodicIsolatedPoint n)))
      (periodicIsolatedPlaneSourceTranslation n z -
        pairToPlane (periodicIsolatedPoint n)) := by
  have hbotn := periodicIsolated_fderiv_derivativeRangeResidual_ker_eq_bot n
  letI : Subsingleton
      (fderiv ℝ (derivativeRangeResidual periodicPlaneForward
        (pairToPlane (periodicIsolatedPoint n)))
        (pairToPlane (periodicIsolatedPoint n))).toLinearMap.ker :=
    Submodule.subsingleton_iff_eq_bot.mpr hbotn
  exact Subsingleton.elim _ _

/-- The two nonlinear factors above assemble into the literal raw product
identity, before Euclidean `WithLp` transport is introduced. -/
theorem periodicIsolatedRankSelected_rawCoordinate_conjugacy
    (n : ℤ) (z : Plane) :
    ((periodicIsolatedPlaneOutputSignRangeEquiv n).prodCongr
      (periodicIsolatedPlaneTangentKernelEquiv n))
      (derivativeRangeResidual periodicPlaneForward
        (pairToPlane (periodicIsolatedPoint 0)) z,
        orthogonalKernelCoordinate
          (fderiv ℝ (derivativeRangeResidual periodicPlaneForward
            (pairToPlane (periodicIsolatedPoint 0)))
            (pairToPlane (periodicIsolatedPoint 0)))
          (z - pairToPlane (periodicIsolatedPoint 0))) =
    (derivativeRangeResidual periodicPlaneForward
      (pairToPlane (periodicIsolatedPoint n))
      (periodicIsolatedPlaneSourceTranslation n z),
      orthogonalKernelCoordinate
        (fderiv ℝ (derivativeRangeResidual periodicPlaneForward
          (pairToPlane (periodicIsolatedPoint n)))
          (pairToPlane (periodicIsolatedPoint n)))
        (periodicIsolatedPlaneSourceTranslation n z -
          pairToPlane (periodicIsolatedPoint n))) := by
  apply Prod.ext
  · exact periodicIsolatedPlaneOutputSignRangeEquiv_derivativeRangeResidual n z
  · exact periodicIsolatedPlaneTangentKernelEquiv_orthogonalKernelCoordinate n z

/-- The raw factor equality yields the complete Euclidean coordinate germ
identity after the existing `WithLp` transport. -/
theorem periodicIsolatedRankSelectedWithLpEquiv_euclideanCoordinate
    (n : ℤ) (z : Plane) :
    periodicIsolatedRankSelectedWithLpEquiv n
      (euclideanRankSelectedProductCoordinate periodicPlaneForward
        (contDiff_periodicPlaneForward.of_le (by norm_num))
        (pairToPlane (periodicIsolatedPoint 0)) z) =
    euclideanRankSelectedProductCoordinate periodicPlaneForward
      (contDiff_periodicPlaneForward.of_le (by norm_num))
      (pairToPlane (periodicIsolatedPoint n))
      (periodicIsolatedPlaneSourceTranslation n z) := by
  have hraw := periodicIsolatedRankSelected_rawCoordinate_conjugacy n z
  simpa only [periodicIsolatedRankSelectedWithLpEquiv,
    euclideanRankSelectedProductCoordinate,
    ContinuousLinearEquiv.trans_apply,
    WithLp.prodContinuousLinearEquiv_apply,
    WithLp.ofLp_toLp,
    withLp_prodContinuousLinearEquiv_symm_apply] using congrArg (WithLp.toLp 2) hraw

end
end VPSP.P2NSRSPeriodicIsolatedFrozenResidualConjugacy

#print axioms VPSP.P2NSRSPeriodicIsolatedFrozenResidualConjugacy.periodicIsolatedPlaneOutputSignRangeEquiv_derivativeRangeResidual
#print axioms VPSP.P2NSRSPeriodicIsolatedFrozenResidualConjugacy.periodicIsolatedPlaneTangentKernelEquiv_orthogonalKernelCoordinate
#print axioms VPSP.P2NSRSPeriodicIsolatedFrozenResidualConjugacy.periodicIsolatedRankSelected_rawCoordinate_conjugacy
#print axioms VPSP.P2NSRSPeriodicIsolatedFrozenResidualConjugacy.periodicIsolatedRankSelectedWithLpEquiv_euclideanCoordinate
