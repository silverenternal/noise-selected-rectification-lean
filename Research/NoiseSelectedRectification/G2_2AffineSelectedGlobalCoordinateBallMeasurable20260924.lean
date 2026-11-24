import Research.NoiseSelectedRectification.G2_2AffineSelectedGlobalCoordinateBall20260924

namespace VPSP.G2_2AffineSelectedGlobalCoordinateBallMeasurable20260924
open Set Metric MeasureTheory
open VPSP.G2_2AffineSelectedGlobalCoordinateBall20260924
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.P2NSRSPositiveWitnessOwnership
noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

theorem continuous_affineSheetGlobalProductCoordinateInv :
    Continuous affineSheetGlobalProductCoordinateInv := by
  change Continuous (pairToPlane ∘ (Prod.swap : ℝ × ℝ → ℝ × ℝ))
  exact contDiff_pairToPlane.continuous.comp continuous_swap

theorem affineGlobalCoordinateBall_eq_preimage (q : Plane) (r : ℝ) :
    affineGlobalCoordinateBall q r =
      affineSheetGlobalProductCoordinateInv ⁻¹' Metric.ball q r := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    change affineSheetGlobalProductCoordinateInv
      (affineSheetGlobalProductCoordinate z) ∈ Metric.ball q r
    rw [affineSheetGlobalProductCoordinate_left_inv]
    exact hz
  · intro hp
    refine ⟨affineSheetGlobalProductCoordinateInv p, hp, ?_⟩
    exact affineSheetGlobalProductCoordinate_right_inv p

theorem measurableSet_affineGlobalCoordinateBall (q : Plane) (r : ℝ) :
    MeasurableSet (affineGlobalCoordinateBall q r) := by
  rw [affineGlobalCoordinateBall_eq_preimage]
  exact (isOpen_ball.measurableSet.preimage
    continuous_affineSheetGlobalProductCoordinateInv.measurable)

end
end VPSP.G2_2AffineSelectedGlobalCoordinateBallMeasurable20260924
#print axioms VPSP.G2_2AffineSelectedGlobalCoordinateBallMeasurable20260924.measurableSet_affineGlobalCoordinateBall
