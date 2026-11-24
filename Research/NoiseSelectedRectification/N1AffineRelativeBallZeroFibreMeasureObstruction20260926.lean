import Research.NoiseSelectedRectification.N1AffineAllChildLiveMeasureCOV20260924
import Research.NoiseSelectedRectification.N1AffineBoundaryRemainderVolumeNull20260926
import Research.NoiseSelectedRectification.N1AffineCoreRelativeBallMiddleware20260926

/-!
# Relative-ball/core interface: the ambient corrected measure sees no zero fibre

The relative-ball middleware is intrinsically a statement on the zero fibre,
whereas the live COV measure is an ambient two-dimensional volume density.
This file records both sides of that interface.  In particular, restricting a
live corrected cell measure to the zero fibre has mass zero.  Thus the
relative-ball inclusion cannot by itself be promoted to a positive physical
cell charge or to the intrinsic `H¹` charge used by the fixed-slice argument.
-/
namespace VPSP.N1AffineRelativeBallZeroFibreMeasureObstruction20260926

open Set MeasureTheory Metric
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1AffineAllChildLiveMeasureCOV20260924
open VPSP.N1AffineBoundaryRemainderVolumeNull20260926
open VPSP.N1AffineCoreRelativeBallMiddleware20260926
open VPSP.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSGaussianPriorCompatibility

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/- A purely set-theoretic consumer for the relative-ball theorem. -/
theorem inter_zeroFibre_subset_of_subset_ball_of_ball_inter_subset
    {C core : Set Plane} {x : Plane} {r : ℝ}
    (hC : C ⊆ Metric.ball x r)
    (hball : Metric.ball x r ∩ affineSheetNSRSSkeleton.zeroFibre ⊆ core) :
    C ∩ affineSheetNSRSSkeleton.zeroFibre ⊆ core := by
  intro z hz
  exact hball ⟨hC hz.1, hz.2⟩

/- The relative-ball producer and the preceding consumer in one typed
   interface.  This is the strongest unconditional local statement available
   without an ambient tube-containment hypothesis. -/
theorem exists_ball_covering_set_with_zeroFibre_core_intersection
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (k : ℕ) {x : Plane}
    (hx : x ∈ affineCanonicalRelativeInteriorCore hnonescape hne k)
    (C : Set Plane) (hC : C ⊆ Metric.ball x (Classical.choose
      (exists_pos_radius_ball_inter_zeroFibre_subset_relativeInteriorCore
        hnonescape hne k hx))) :
    C ∩ affineSheetNSRSSkeleton.zeroFibre ⊆
      affineCanonicalRelativeInteriorCore hnonescape hne k := by
  exact inter_zeroFibre_subset_of_subset_ball_of_ball_inter_subset hC
    (Classical.choose_spec
      (exists_pos_radius_ball_inter_zeroFibre_subset_relativeInteriorCore
        hnonescape hne k hx)).2

/- The ambient live corrected measure cannot charge a fibre slice. -/
theorem correctedExplicitCellMeasure_zeroFibre
    {q : ℕ} (P : AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :
    P.correctedExplicitCellMeasure prior epsilon
      affineSheetNSRSSkeleton.zeroFibre = 0 := by
  rw [P.correctedExplicitCellMeasure_eq_physical prior epsilon]
  exact ((withDensity_absolutelyContinuous ((volume : Measure Plane).restrict P.cell)
      (P.physicalWeight prior epsilon)).trans
    Measure.absolutelyContinuous_restrict)
      (volume_affineSheet_zeroFibre)

end
end VPSP.N1AffineRelativeBallZeroFibreMeasureObstruction20260926

#print axioms VPSP.N1AffineRelativeBallZeroFibreMeasureObstruction20260926.inter_zeroFibre_subset_of_subset_ball_of_ball_inter_subset
#print axioms VPSP.N1AffineRelativeBallZeroFibreMeasureObstruction20260926.exists_ball_covering_set_with_zeroFibre_core_intersection
#print axioms VPSP.N1AffineRelativeBallZeroFibreMeasureObstruction20260926.correctedExplicitCellMeasure_zeroFibre
