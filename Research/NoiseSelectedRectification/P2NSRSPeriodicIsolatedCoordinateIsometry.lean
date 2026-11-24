import Research.NoiseSelectedRectification.P2NSRSPeriodicIsolatedLocalInverseTransport

/-!
# Isometric periodic transport of isolated-root rank-selected coordinates

For the periodic isolated roots, the rank-selected coordinate transport is not
merely a continuous linear equivalence.  Its normal component is the explicit
Euclidean output reflection and its tangent component has zero source and
target spaces.  This file proves the resulting dependent `WithLp 2`
equivalence preserves norms exactly.

This discharges the norm part of the uniform-radius transport question.  It
does not upgrade the rootwise eventual local-inverse equality to a common
neighborhood.
-/

namespace VPSP.P2NSRSPeriodicIsolatedCoordinateIsometry

open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicIsolatedConjugacy
open VPSP.P2NSRSPeriodicIsolatedPlaneAffineConjugacy
open VPSP.P2NSRSPeriodicIsolatedRankSelectedAlgebra
open Metric Set

noncomputable section

/-- The explicit Plane output reflection preserves the actual Euclidean norm.
The pair presentation is used only to calculate the Euclidean square; no
identification with the product max norm is made. -/
theorem periodicIsolatedPlaneOutputSign_norm (n : ℤ) (x : Plane) :
    ‖periodicIsolatedPlaneOutputSign n x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hsign : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
    rw [pow_two, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    have hdouble : n + n = 2 * n := by ring
    rw [hdouble, zpow_mul]
    norm_num
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp [periodicIsolatedPlaneOutputSign, pairToPlane, planeToPair,
    periodicIsolatedOutputSign, mul_pow, hsign]

/-- The range-restricted normal component of the periodic transport is an
isometry because its ambient action is the explicit output reflection. -/
theorem periodicIsolatedPlaneOutputSignRangeEquiv_norm (n : ℤ)
    (a : (fderiv ℝ periodicPlaneForward
      (pairToPlane (periodicIsolatedPoint 0))).toLinearMap.range) :
    ‖periodicIsolatedPlaneOutputSignRangeEquiv n a‖ = ‖a‖ := by
  rw [← Submodule.norm_coe, ← Submodule.norm_coe]
  change ‖((periodicIsolatedPlaneOutputSignRangeEquiv n a :
    (fderiv ℝ periodicPlaneForward
      (pairToPlane (periodicIsolatedPoint n))).toLinearMap.range) : Plane)‖ =
      ‖(a : Plane)‖
  rw [periodicIsolatedPlaneOutputSignRangeEquiv,
    ContinuousLinearEquiv.ofSubmodules_apply,
    periodicIsolatedPlaneOutputSignEquiv_apply]
  exact periodicIsolatedPlaneOutputSign_norm n (a : Plane)

/-- The complete dependent coordinate transport at an isolated periodic root
preserves the `WithLp 2` norm exactly.  The tangent term is zero by the
already checked rank-selected kernel computation, rather than by a dimension
annotation. -/
theorem periodicIsolatedRankSelectedWithLpEquiv_norm (n : ℤ)
    (q : WithLp 2
      ((fderiv ℝ periodicPlaneForward (pairToPlane (periodicIsolatedPoint 0))).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual periodicPlaneForward
          (pairToPlane (periodicIsolatedPoint 0)))
          (pairToPlane (periodicIsolatedPoint 0))).toLinearMap.ker)) :
    ‖periodicIsolatedRankSelectedWithLpEquiv n q‖ = ‖q‖ := by
  simp only [periodicIsolatedRankSelectedWithLpEquiv,
    ContinuousLinearEquiv.trans_apply, WithLp.prodContinuousLinearEquiv_apply]
  have hker0 := periodicIsolated_fderiv_derivativeRangeResidual_ker_eq_bot 0
  have hkern := periodicIsolated_fderiv_derivativeRangeResidual_ker_eq_bot n
  rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
  simp only [WithLp.prodContinuousLinearEquiv_symm_apply, WithLp.toLp_fst,
    WithLp.toLp_snd, ContinuousLinearEquiv.prodCongr_apply]
  rw [periodicIsolatedPlaneOutputSignRangeEquiv_norm]
  have hqzero : q.ofLp.2 = 0 := by
    apply Subtype.ext
    exact (Submodule.mem_bot ℝ).mp (by simpa only [hker0] using q.ofLp.2.property)
  rw [hqzero]
  simp only [map_zero, norm_zero]
  rw [← WithLp.ofLp_fst q, ← WithLp.ofLp_snd q, hqzero]
  norm_num

/-- The exact isometry transports every zero-centred coordinate closed ball
into the target ball with the same radius. -/
theorem periodicIsolatedRankSelectedWithLpEquiv_maps_closedBall_zero
    (n : ℤ) (r : ℝ) :
    periodicIsolatedRankSelectedWithLpEquiv n ''
      closedBall (0 : WithLp 2
        ((fderiv ℝ periodicPlaneForward (pairToPlane (periodicIsolatedPoint 0))).toLinearMap.range ×
          (fderiv ℝ (derivativeRangeResidual periodicPlaneForward
            (pairToPlane (periodicIsolatedPoint 0)))
            (pairToPlane (periodicIsolatedPoint 0))).toLinearMap.ker)) r ⊆
      closedBall (0 : WithLp 2
        ((fderiv ℝ periodicPlaneForward (pairToPlane (periodicIsolatedPoint n))).toLinearMap.range ×
          (fderiv ℝ (derivativeRangeResidual periodicPlaneForward
            (pairToPlane (periodicIsolatedPoint n)))
            (pairToPlane (periodicIsolatedPoint n))).toLinearMap.ker)) r := by
  rintro z ⟨q, hq, rfl⟩
  rw [mem_closedBall_zero_iff] at hq ⊢
  simpa only [map_zero] using (periodicIsolatedRankSelectedWithLpEquiv_norm n q).le.trans hq

end
end VPSP.P2NSRSPeriodicIsolatedCoordinateIsometry

#print axioms VPSP.P2NSRSPeriodicIsolatedCoordinateIsometry.periodicIsolatedPlaneOutputSign_norm
#print axioms VPSP.P2NSRSPeriodicIsolatedCoordinateIsometry.periodicIsolatedPlaneOutputSignRangeEquiv_norm
#print axioms VPSP.P2NSRSPeriodicIsolatedCoordinateIsometry.periodicIsolatedRankSelectedWithLpEquiv_norm
#print axioms VPSP.P2NSRSPeriodicIsolatedCoordinateIsometry.periodicIsolatedRankSelectedWithLpEquiv_maps_closedBall_zero
