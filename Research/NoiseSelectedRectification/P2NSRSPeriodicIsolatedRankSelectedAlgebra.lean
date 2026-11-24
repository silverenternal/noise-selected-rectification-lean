import Research.NoiseSelectedRectification.P2NSRSPeriodicNormalGram
import Research.NoiseSelectedRectification.P1ProjectedDerivativeRankChart

/-!
# Rank-selected algebra at periodic isolated roots

At an isolated root the actual periodic derivative is full rank. This file
transfers that fact through the F-derived projected-residual construction:
the rank-selected tangent kernel is zero, so future root-equivariance work
has only the normal coordinate to transport.
-/

namespace VPSP.P2NSRSPeriodicIsolatedRankSelectedAlgebra

open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSPositiveWitnessOwnership

noncomputable section

/-- The F-derived projected residual is surjective at every selected base
point; this specialization records the exact periodic isolated-root source
used by the subsequent zero-kernel theorem. -/
theorem periodicIsolated_fderiv_derivativeRangeResidual_range_eq_top (n : ℤ) :
    (fderiv ℝ (derivativeRangeResidual periodicPlaneForward
      (pairToPlane (periodicIsolatedPoint n)))
      (pairToPlane (periodicIsolatedPoint n))).toLinearMap.range = ⊤ := by
  exact derivativeRangeResidual_submersion periodicPlaneForward
    (contDiff_periodicPlaneForward.of_le (by norm_num))
    (pairToPlane (periodicIsolatedPoint n))

/-- The rank-selected tangent factor is literally zero at an isolated root.
It is obtained from the projected-residual kernel identity and the actual
full-rank periodic derivative, not from a stratum-dimension annotation. -/
theorem periodicIsolated_fderiv_derivativeRangeResidual_ker_eq_bot (n : ℤ) :
    (fderiv ℝ (derivativeRangeResidual periodicPlaneForward
      (pairToPlane (periodicIsolatedPoint n)))
      (pairToPlane (periodicIsolatedPoint n))).toLinearMap.ker = ⊥ := by
  rw [ker_fderiv_derivativeRangeResidual_eq periodicPlaneForward
    (contDiff_periodicPlaneForward.of_le (by norm_num))
    (pairToPlane (periodicIsolatedPoint n))]
  exact LinearMap.ker_eq_bot.mpr
    (fderiv_periodicPlaneForward_injective_at_isolatedPoint n)

end
end VPSP.P2NSRSPeriodicIsolatedRankSelectedAlgebra

#print axioms VPSP.P2NSRSPeriodicIsolatedRankSelectedAlgebra.periodicIsolated_fderiv_derivativeRangeResidual_range_eq_top
#print axioms VPSP.P2NSRSPeriodicIsolatedRankSelectedAlgebra.periodicIsolated_fderiv_derivativeRangeResidual_ker_eq_bot
