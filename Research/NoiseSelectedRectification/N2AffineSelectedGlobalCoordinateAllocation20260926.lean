import Research.NoiseSelectedRectification.P2NSRSNearLevelPhysicalAllocation
import Research.NoiseSelectedRectification.G2_2AffineSheetSkeleton20260923
import Research.NoiseSelectedRectification.G2_2AffineExplicitRawCoordinateBridge20260924
import Research.NoiseSelectedRectification.G2_2AffineSelectedGlobalCoordinateBallMeasurable20260924
import Research.NoiseSelectedRectification.N1AffineSigmaTaggedTargetSupport20260924

/-!
The actual selected physical allocation of the affine NSR-S witness is
transported into one common global normal/tangent coordinate. Unlike the
individual strict-IFT chart images, these images remain pairwise disjoint.
-/

namespace VPSP.N2AffineSelectedGlobalCoordinateAllocation20260926

open Set MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineExplicitRawCoordinateBridge20260924
open VPSP.G2_2AffineSelectedGlobalCoordinateBallMeasurable20260924
open VPSP.N1AffineSigmaTaggedTargetSupport20260924

noncomputable section

/-- Actual selected physical cell in the single global affine product
coordinate, with normal coordinate first. -/
def affineSelectedGlobalCell
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    Set (ℝ × ℝ) :=
  affineSheetGlobalProductCoordinate ''
    nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n

theorem measurableSet_affineSelectedGlobalCell
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    MeasurableSet (affineSelectedGlobalCell hnonescape hne n) := by
  have hcell := measurableSet_nearLevelCanonicalAllocatedCell
    affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  have hset : affineSelectedGlobalCell hnonescape hne n =
      affineSheetGlobalProductCoordinateInv ⁻¹'
        nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      change affineSheetGlobalProductCoordinateInv
        (affineSheetGlobalProductCoordinate z) ∈
        nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
      rw [affineSheetGlobalProductCoordinate_left_inv]
      exact hz
    · intro hp
      exact ⟨affineSheetGlobalProductCoordinateInv p, hp,
        affineSheetGlobalProductCoordinate_right_inv p⟩
  rw [hset]
  exact hcell.preimage continuous_affineSheetGlobalProductCoordinateInv.measurable

theorem pairwiseDisjoint_affineSelectedGlobalCell
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    Pairwise (Function.onFun Disjoint (affineSelectedGlobalCell hnonescape hne)) := by
  exact pairwiseDisjoint_image_of_injective
    (nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne)
    (pairwiseDisjoint_nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne)
    affineSheetGlobalProductCoordinate
    affineSheetGlobalProductCoordinate_left_inv.injective

end
end VPSP.N2AffineSelectedGlobalCoordinateAllocation20260926

#print axioms VPSP.N2AffineSelectedGlobalCoordinateAllocation20260926.pairwiseDisjoint_affineSelectedGlobalCell
#print axioms VPSP.N2AffineSelectedGlobalCoordinateAllocation20260926.measurableSet_affineSelectedGlobalCell
