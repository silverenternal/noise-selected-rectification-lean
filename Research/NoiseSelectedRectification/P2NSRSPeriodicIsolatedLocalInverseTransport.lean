import Research.NoiseSelectedRectification.P2NSRSPeriodicIsolatedFrozenResidualConjugacy
import Research.NoiseSelectedRectification.P2RankSelectedLocalInverseAffineConjugacy

/-!
# Strict local-inverse transport at periodic isolated roots

The source symmetry between isolated periodic roots is affine rather than
linear.  Centering at the two roots makes its linear part the identity, while
the target coordinate transport is the checked dependent `WithLp` equivalence.
This file applies strict-inverse uniqueness directly to that affine germ.
-/

namespace VPSP.P2NSRSPeriodicIsolatedLocalInverseTransport

open Filter Topology
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicIsolatedGermTransport
open VPSP.P2NSRSPeriodicIsolatedPlaneAffineConjugacy
open VPSP.P2NSRSPeriodicIsolatedFrozenResidualConjugacy
open VPSP.P2NSRSEuclideanProductCoordinate

noncomputable section

private theorem continuous_periodicIsolatedPlaneSourceTranslation (n : ℤ) :
    Continuous (periodicIsolatedPlaneSourceTranslation n) := by
  change Continuous (fun x : Plane =>
    pairToPlane ((n : ℝ) + (planeToPair x).1, (planeToPair x).2))
  apply contDiff_pairToPlane.continuous.comp
  exact (continuous_const.add (continuous_fst.comp continuous_planeToPair)).prodMk
    (continuous_snd.comp continuous_planeToPair)

private theorem periodicIsolatedPlaneSourceTranslation_comp (n : ℤ) (x : Plane) :
    periodicIsolatedPlaneSourceTranslation n
      (periodicIsolatedPlaneSourceTranslation (-n) x) = x := by
  apply planeToPair_injective
  simp [planeToPair_periodicIsolatedPlaneSourceTranslation,
    periodicIsolatedSourceTranslation]

private theorem periodicIsolatedPlaneSourceTranslation_neg_comp (n : ℤ) (x : Plane) :
    periodicIsolatedPlaneSourceTranslation (-n)
      (periodicIsolatedPlaneSourceTranslation n x) = x := by
  apply planeToPair_injective
  simp [planeToPair_periodicIsolatedPlaneSourceTranslation,
    periodicIsolatedSourceTranslation]

/-- The strict Euclidean rank-selected local inverse at root zero is carried
to the strict local inverse at root `n` by the actual source translation and
the checked dependent `WithLp` coordinate equivalence.  The conclusion is a
germ statement, as supplied by the strict inverse theorem. -/
theorem periodicIsolated_euclideanLocalInverse_affine_germ_transport (n : ℤ) :
    let hf : ContDiff ℝ 1 periodicPlaneForward :=
      contDiff_periodicPlaneForward.of_le (by norm_num)
    let x0 : Plane := pairToPlane (periodicIsolatedPoint 0)
    let xn : Plane := pairToPlane (periodicIsolatedPoint n)
    let coordinate0 := euclideanRankSelectedProductCoordinate periodicPlaneForward hf x0
    let inverse0 := euclideanRankSelectedProductCoordinateLocalInverse periodicPlaneForward hf x0
    let inverse1 := euclideanRankSelectedProductCoordinateLocalInverse periodicPlaneForward hf xn
    ∀ᶠ q in 𝓝 (coordinate0 x0),
      periodicIsolatedPlaneSourceTranslation n (inverse0 q) =
        inverse1 (periodicIsolatedRankSelectedWithLpEquiv n q) := by
  dsimp
  let hf : ContDiff ℝ 1 periodicPlaneForward :=
    contDiff_periodicPlaneForward.of_le (by norm_num)
  let x0 : Plane := pairToPlane (periodicIsolatedPoint 0)
  let xn : Plane := pairToPlane (periodicIsolatedPoint n)
  let coordinate0 := euclideanRankSelectedProductCoordinate periodicPlaneForward hf x0
  let coordinate1 := euclideanRankSelectedProductCoordinate periodicPlaneForward hf xn
  let inverse0 := euclideanRankSelectedProductCoordinateLocalInverse periodicPlaneForward hf x0
  let inverse1 := euclideanRankSelectedProductCoordinateLocalInverse periodicPlaneForward hf xn
  let Q := periodicIsolatedRankSelectedWithLpEquiv n
  have hroot : periodicIsolatedPlaneSourceTranslation n x0 = xn := by
    exact periodicIsolatedPlaneSourceTranslation_root_zero n
  have hstrict0 := hasStrictFDerivAt_euclideanRankSelectedProductCoordinate
    periodicPlaneForward hf x0
  have hstrict1 := hasStrictFDerivAt_euclideanRankSelectedProductCoordinate
    periodicPlaneForward hf xn
  have hSinv_tendsto : Tendsto (periodicIsolatedPlaneSourceTranslation (-n))
      (𝓝 xn) (𝓝 x0) := by
    have hbase : periodicIsolatedPlaneSourceTranslation (-n) xn = x0 := by
      rw [← hroot]
      exact periodicIsolatedPlaneSourceTranslation_neg_comp n x0
    rw [← hbase]
    exact (continuous_periodicIsolatedPlaneSourceTranslation (-n)).continuousAt.tendsto
  let candidate := fun y => periodicIsolatedPlaneSourceTranslation n (inverse0 (Q.symm y))
  have hconj_at_target : ∀ᶠ w in 𝓝 xn,
      coordinate1 w = Q (coordinate0 (periodicIsolatedPlaneSourceTranslation (-n) w)) := by
    filter_upwards with w
    have h := periodicIsolatedRankSelectedWithLpEquiv_euclideanCoordinate n
      (periodicIsolatedPlaneSourceTranslation (-n) w)
    change Q (coordinate0 (periodicIsolatedPlaneSourceTranslation (-n) w)) =
      coordinate1 (periodicIsolatedPlaneSourceTranslation n
        (periodicIsolatedPlaneSourceTranslation (-n) w)) at h
    rw [periodicIsolatedPlaneSourceTranslation_comp] at h
    exact h.symm
  have hinverse0_at_target : ∀ᶠ w in 𝓝 xn,
      inverse0 (coordinate0 (periodicIsolatedPlaneSourceTranslation (-n) w)) =
        periodicIsolatedPlaneSourceTranslation (-n) w := by
    exact hSinv_tendsto.eventually hstrict0.eventually_left_inverse
  have hleft : ∀ᶠ w in 𝓝 xn, candidate (coordinate1 w) = w := by
    filter_upwards [hconj_at_target, hinverse0_at_target] with w hw hInv
    rw [show candidate (coordinate1 w) = periodicIsolatedPlaneSourceTranslation n
      (inverse0 (Q.symm (coordinate1 w))) by rfl, hw, Q.symm_apply_apply, hInv,
      periodicIsolatedPlaneSourceTranslation_comp]
  have hunique : ∀ᶠ y in 𝓝 (coordinate1 xn), candidate y = inverse1 y :=
    hstrict1.localInverse_unique hleft
  have hQ_tendsto : Tendsto Q (𝓝 (coordinate0 x0)) (𝓝 (coordinate1 xn)) := by
    rw [show coordinate1 xn = Q (coordinate0 x0) by
      have h := periodicIsolatedRankSelectedWithLpEquiv_euclideanCoordinate n x0
      change Q (coordinate0 x0) = coordinate1
        (periodicIsolatedPlaneSourceTranslation n x0) at h
      rw [hroot] at h
      exact h.symm]
    exact Q.continuous.continuousAt.tendsto
  filter_upwards [hQ_tendsto.eventually hunique] with q hq
  simpa [candidate, inverse0, inverse1, coordinate0, coordinate1, Q] using hq

end
end VPSP.P2NSRSPeriodicIsolatedLocalInverseTransport

#print axioms VPSP.P2NSRSPeriodicIsolatedLocalInverseTransport.periodicIsolated_euclideanLocalInverse_affine_germ_transport
