import Research.NoiseSelectedRectification.G2_2AffineSheetRankChartCoordinateEquivariance20260923

/-!
# Concrete local-ball interface for the affine selected strict-IFT source

For every literal affine-sheet base point, the actual source selected by the
rank-selected strict-IFT constructor contains a positive metric ball centred
at that point.  This is obtained from the *actual* `OpenPartialHomeomorph`
source, rather than from an abstract local-source contract.

The radius is deliberately existential and point-dependent.  This module does
not claim a common radius on the noncompact sheet, source translation
naturality, a uniform reciprocal-grid COV certificate, or canonical
nonescape.  It records the earliest genuine public interface available to a
direct fixed-radius proof.
-/

namespace VPSP.G2_2AffineSelectedSourceLocalBall20260924

open Set Metric Topology
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetTranslationAtom20260923
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility

noncomputable section

abbrev Plane := NSRSAmbient 2

private theorem affineSheet_contDiff : ContDiff ℝ 1 affineSheetPlaneForward :=
  affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)

/-- The concrete strict-IFT partial-homeomorphism source is open at every
literal affine-sheet centre. -/
theorem affineSheet_selectedSource_isOpen
    (q : affineSheetPlaneStratum ()) :
    IsOpen (rankSelectedOrthogonalProductChart affineSheetPlaneForward
      affineSheet_contDiff (q : Plane)).source := by
  exact (rankSelectedOrthogonalProductChart affineSheetPlaneForward
    affineSheet_contDiff (q : Plane)).open_source

/-- The actual strict-IFT source selected at a literal affine-sheet point
contains some positive centred metric ball. -/
theorem exists_affineSheet_selectedSource_ball
    (q : affineSheetPlaneStratum ()) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (q : Plane) r ⊆
      (rankSelectedOrthogonalProductChart affineSheetPlaneForward
        affineSheet_contDiff (q : Plane)).source := by
  rw [← Metric.mem_nhds_iff]
  exact (affineSheet_selectedSource_isOpen q).mem_nhds
    (mem_rankSelectedOrthogonalProductChart_source affineSheetPlaneForward
      affineSheet_contDiff (q : Plane))

/-- Re-centering a selected source at any horizontally translated affine-sheet
point retains its own positive local ball.  This is a direct use of the actual
selected chart source; no equality between the two sources is asserted. -/
theorem exists_affineSheet_selectedSource_ball_at_horizontalTranslation
    (a : ℝ) (q : affineSheetPlaneStratum ()) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball
      (affineSheetHorizontalTranslation a (q : Plane)) r ⊆
      (rankSelectedOrthogonalProductChart affineSheetPlaneForward
        affineSheet_contDiff
        (affineSheetHorizontalTranslation a (q : Plane))).source := by
  let q' : affineSheetPlaneStratum () :=
    ⟨affineSheetHorizontalTranslation a (q : Plane),
      (mem_affineSheetPlaneStratum_horizontalTranslation_iff a (q : Plane)).2 q.property⟩
  simpa [q'] using exists_affineSheet_selectedSource_ball q'

end
end VPSP.G2_2AffineSelectedSourceLocalBall20260924

#print axioms VPSP.G2_2AffineSelectedSourceLocalBall20260924.affineSheet_selectedSource_isOpen
#print axioms VPSP.G2_2AffineSelectedSourceLocalBall20260924.exists_affineSheet_selectedSource_ball
#print axioms VPSP.G2_2AffineSelectedSourceLocalBall20260924.exists_affineSheet_selectedSource_ball_at_horizontalTranslation
