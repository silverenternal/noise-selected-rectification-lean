import Research.NoiseSelectedRectification.N1AffineBoundaryRemainderVolumeNull20260926

/-!
# Ambient-ball obstruction for the affine zero fibre

The affine zero fibre is a lower-dimensional subset of the ambient plane.  Its
ambient volume is zero, so no positive-radius ambient metric ball can be
contained in it.  This is the precise geometric obstruction behind any attempt
to replace a relative-fibre ball by a positive-thickness ambient tube without
an additional transverse chart/image construction.
-/
namespace VPSP.N1AffineNoAmbientBallZeroFibre20260926

open Set MeasureTheory Metric
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1AffineBoundaryRemainderVolumeNull20260926

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- No positive-radius ambient ball lies inside the affine zero fibre. -/
theorem no_ambient_ball_subset_zeroFibre {x : Plane} {r : ℝ} (hr : 0 < r) :
    ¬ Metric.ball x r ⊆ affineSheetNSRSSkeleton.zeroFibre := by
  intro hsubset
  have hball_pos : 0 < (volume : Measure Plane) (Metric.ball x r) := by
    exact Metric.measure_ball_pos volume x hr
  have hball_zero : (volume : Measure Plane) (Metric.ball x r) = 0 := by
    exact Measure.mono_null hsubset volume_affineSheet_zeroFibre
  exact (ne_of_gt hball_pos) hball_zero

/-- Consequently, a full ambient tube contained in a safe core that itself
lies in the zero fibre is impossible at positive radius. -/
theorem no_positive_radius_ball_subset_core_of_core_subset_zeroFibre
    {core : Set Plane} (hcore : core ⊆ affineSheetNSRSSkeleton.zeroFibre)
    {x : Plane} {r : ℝ} (hr : 0 < r) :
    ¬ Metric.ball x r ⊆ core := by
  intro hball
  exact no_ambient_ball_subset_zeroFibre hr (hball.trans hcore)

end
end VPSP.N1AffineNoAmbientBallZeroFibre20260926

#print axioms VPSP.N1AffineNoAmbientBallZeroFibre20260926.no_ambient_ball_subset_zeroFibre
#print axioms VPSP.N1AffineNoAmbientBallZeroFibre20260926.no_positive_radius_ball_subset_core_of_core_subset_zeroFibre
