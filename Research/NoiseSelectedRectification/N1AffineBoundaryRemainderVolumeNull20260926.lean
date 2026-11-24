import Research.NoiseSelectedRectification.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924
import Research.NoiseSelectedRectification.G2_2AffineExplicitRawCoordinateBridge20260924
import Research.NoiseSelectedRectification.G2_2AffineSelectedGlobalCoordinateBallMeasurable20260924

namespace VPSP.N1AffineBoundaryRemainderVolumeNull20260926

open Set MeasureTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineExplicitRawCoordinateBridge20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

theorem volume_affineSheet_zeroFibre :
    volume affineSheetNSRSSkeleton.zeroFibre = 0 := by
  have hz : MeasurableSet affineSheetNSRSSkeleton.zeroFibre := by
    rw [affineSheetNSRSSkeleton_zeroFibre]
    exact measurable_affineSheetPlaneStratum ()
  have hpre : affineSheetGlobalProductCoordinateInv ⁻¹'
      affineSheetNSRSSkeleton.zeroFibre = ({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by
    ext p
    change pairToPlane (p.2, p.1) ∈ affineSheetNSRSSkeleton.zeroFibre ↔ _
    rw [affineSheetNSRSSkeleton_zeroFibre]
    change (planeToPair (pairToPlane (p.2, p.1))).2 = 0 ↔ _
    simp [affineSheetPlaneStratum, planeToPair, pairToPlane]
  have hmap := congrArg (fun m : Measure Plane => m affineSheetNSRSSkeleton.zeroFibre)
    measurePreserving_affineSheetGlobalProductCoordinateInv.map_eq
  rw [Measure.map_apply
    VPSP.G2_2AffineSelectedGlobalCoordinateBallMeasurable20260924.continuous_affineSheetGlobalProductCoordinateInv.measurable hz] at hmap
  rw [hpre] at hmap
  rw [Measure.volume_eq_prod ℝ ℝ] at hmap
  rw [Measure.prod_prod] at hmap
  simp only [measure_singleton, measure_univ, zero_mul] at hmap
  exact hmap.symm

theorem volume_affineCanonicalBoundaryRemainder_zero
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (k : ℕ) :
    volume (affineCanonicalBoundaryRemainder hnonescape hne k) = 0 := by
  apply measure_mono_null
    (fun x hx => hx.2)
  exact volume_affineSheet_zeroFibre

theorem withDensity_affineCanonicalBoundaryRemainder_zero
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (k : ℕ)
    (f : Plane → ℝ≥0∞)
    (hmeas : MeasurableSet (affineCanonicalBoundaryRemainder hnonescape hne k)) :
    ((volume : Measure Plane).withDensity f)
      (affineCanonicalBoundaryRemainder hnonescape hne k) = 0 := by
  exact (withDensity_absolutelyContinuous (volume : Measure Plane) f)
    (volume_affineCanonicalBoundaryRemainder_zero hnonescape hne k)

theorem withDensity_restrict_affineCanonicalBoundaryRemainder_zero
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (k : ℕ)
    (C : Set Plane) (f : Plane → ℝ≥0∞) :
    (((volume : Measure Plane).restrict C).withDensity f)
      (affineCanonicalBoundaryRemainder hnonescape hne k) = 0 := by
  exact ((withDensity_absolutelyContinuous ((volume : Measure Plane).restrict C) f).trans
    Measure.absolutelyContinuous_restrict)
    (volume_affineCanonicalBoundaryRemainder_zero hnonescape hne k)

end
end VPSP.N1AffineBoundaryRemainderVolumeNull20260926

#print axioms VPSP.N1AffineBoundaryRemainderVolumeNull20260926.volume_affineSheet_zeroFibre
#print axioms VPSP.N1AffineBoundaryRemainderVolumeNull20260926.volume_affineCanonicalBoundaryRemainder_zero
#print axioms VPSP.N1AffineBoundaryRemainderVolumeNull20260926.withDensity_affineCanonicalBoundaryRemainder_zero
#print axioms VPSP.N1AffineBoundaryRemainderVolumeNull20260926.withDensity_restrict_affineCanonicalBoundaryRemainder_zero
