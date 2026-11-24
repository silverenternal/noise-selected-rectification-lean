import Research.NoiseSelectedRectification.P2NSRSEuclideanProductOwnership
import Research.NoiseSelectedRectification.P2NSRSPeriodicCleanCompatibility
import Research.NoiseSelectedRectification.P2NSRSPositiveWitnessOwnership

/-!
# Chart-compatible local product geometry on the periodic sheet

The periodic witness has a literal global swap-coordinate owner, but the
NSR-S analytic API uses the point-dependent Euclidean rank-selected chart.
This file gives the precise valid connection: at every sheet point, an actual
open ball in that chart is a normal/tangent product neighbourhood whose zero
normal slice recognizes the literal sheet stratum.  It does not assert that
the global swap coordinate equals this nonlinear local chart.
-/

namespace VPSP.P2NSRSPeriodicSheetChartCompatibleProduct

open Metric
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSEuclideanProductOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSPositiveWitnessOwnership

noncomputable section

/-- Every literal periodic-sheet point admits an actual NSR-S Euclidean
rank-selected product ball.  On that same ball the metric-coherent local
inverse agrees with the physical chart inverse, and its zero normal component
is equivalent to membership in the declared sheet stratum. -/
theorem exists_periodicSheet_chartCompatible_ownedProductBall (s : ℝ) :
    let x : Plane := pairToPlane (periodicSheetPoint s)
    let hf : ContDiff ℝ 1 periodicNSRSSkeleton.forward :=
      contDiff_periodicPlaneForward.of_le (by norm_num)
    let q0 := euclideanRankSelectedProductCoordinate periodicNSRSSkeleton.forward hf x x
    ∃ r : ℝ, 0 < r ∧
      let U := ball q0 r
      U ⊆ (euclideanRankSelectedProductChart periodicNSRSSkeleton.forward hf x).target ∧
      ∀ q ∈ U,
        euclideanRankSelectedProductCoordinateLocalInverse periodicNSRSSkeleton.forward hf x q =
          (euclideanRankSelectedProductChart periodicNSRSSkeleton.forward hf x).symm q ∧
        (euclideanRankSelectedProductCoordinateLocalInverse periodicNSRSSkeleton.forward hf x q ∈
            periodicNSRSSkeleton.stratum (Sum.inl ()) ↔
          q.fst = derivativeRangeProjection
            (fderiv ℝ periodicNSRSSkeleton.forward x)
              (periodicNSRSSkeleton.forward x)) := by
  exact exists_owned_euclideanLocalInverseBall periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inl ()) (by
      change (planeToPair (pairToPlane (periodicSheetPoint s))).2 = 0
      rw [planeToPair_pairToPlane]
      simp [periodicSheetPoint])

/-- The same periodic-sheet statement in its literal normal-times-tangent
form.  The region is a product before the explicit `WithLp` transport, so it
is suitable as the chart-level geometric input to a product-saturation
argument.  It is a local chart statement and does not identify the chart
with the witness's global coordinate swap. -/
theorem exists_periodicSheet_chartCompatible_normalTimesTangentRegion (s : ℝ) :
    let x : Plane := pairToPlane (periodicSheetPoint s)
    let hf : ContDiff ℝ 1 periodicNSRSSkeleton.forward :=
      contDiff_periodicPlaneForward.of_le (by norm_num)
    ∃ r : ℝ, 0 < r ∧
      let rawRegion :=
        ball (rankSelectedOrthogonalProductChart periodicNSRSSkeleton.forward hf x x).1 r ×ˢ
        ball (rankSelectedOrthogonalProductChart periodicNSRSSkeleton.forward hf x x).2 r
      let U := WithLp.toLp 2 '' rawRegion
      U ⊆ (euclideanRankSelectedProductChart periodicNSRSSkeleton.forward hf x).target ∧
      ∀ q ∈ U,
        ((euclideanRankSelectedProductChart periodicNSRSSkeleton.forward hf x).symm q ∈
            periodicNSRSSkeleton.stratum (Sum.inl ()) ↔
          q.fst = derivativeRangeProjection
            (fderiv ℝ periodicNSRSSkeleton.forward x)
              (periodicNSRSSkeleton.forward x)) := by
  exact exists_owned_euclideanProductRegion periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inl ()) (by
      change (planeToPair (pairToPlane (periodicSheetPoint s))).2 = 0
      rw [planeToPair_pairToPlane]
      simp [periodicSheetPoint])

end
end VPSP.P2NSRSPeriodicSheetChartCompatibleProduct

#print axioms VPSP.P2NSRSPeriodicSheetChartCompatibleProduct.exists_periodicSheet_chartCompatible_ownedProductBall
#print axioms VPSP.P2NSRSPeriodicSheetChartCompatibleProduct.exists_periodicSheet_chartCompatible_normalTimesTangentRegion
