import Research.NoiseSelectedRectification.G2_2AffineGlobalFrozenRawRectangleCOV20260924
import Research.NoiseSelectedRectification.G2_2AffineSelectedSourceLocalBall20260924

/-!
# Local selected-source global-coordinate ball middleware

A selected strict-IFT source supplies a positive ambient ball at each affine
sheet centre. This module transports exactly that ball through the concrete
global affine coordinate and records the raw frozen-density identity on the
resulting coordinate set. No canonical allocation is used.
-/
namespace VPSP.G2_2AffineSelectedGlobalCoordinateBall20260924

open Set Metric
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineGlobalFrozenRawRectangleCOV20260924
open VPSP.G2_2FrozenHaarGaussianDensityMatch20260923
open VPSP.G2_2AffineCoupledNormalEnvelope20260923
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P1CleanStratumLocalGeometry
noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

private theorem affineSheet_contDiff : ContDiff ℝ 1 VPSP.G2_2AffineSheetSkeleton20260923.affineSheetPlaneForward :=
  VPSP.G2_2AffineSheetSkeleton20260923.affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)

/-- The exact global-coordinate image of an ambient ball. This definition
keeps its centre and its metric origin visible, without silently replacing the
Euclidean ball by an unproved product-norm rectangle. -/
def affineGlobalCoordinateBall (q : Plane) (r : ℝ) : Set (ℝ × ℝ) :=
  affineSheetGlobalProductCoordinate '' Metric.ball q r

/-- Every selected affine-sheet centre has a positive global-coordinate ball
whose inverse image lies in its actual selected strict-IFT source; on each
coordinate of that ball the concrete frozen seed is the raw coupled density. -/
theorem exists_affineSelected_globalCoordinateBall_rawFrozen
    (q : VPSP.G2_2AffineSheetSkeleton20260923.affineSheetPlaneStratum ()) :
    ∃ r : ℝ, 0 < r ∧
      ∀ p ∈ affineGlobalCoordinateBall (q : Plane) r,
        affineSheetGlobalProductCoordinateInv p ∈
          (rankSelectedOrthogonalProductChart VPSP.G2_2AffineSheetSkeleton20260923.affineSheetPlaneForward
            affineSheet_contDiff (q : Plane)).source ∧
        frozenHaarPulledProductDensity VPSP.G2_2AffineGlobalProductWithLpEquiv20260924.affineGlobalProductWithLpEquiv
          (VPSP.G2_2AffineRawFrozenSeedBridge20260924.affineRawFrozenSeed VPSP.G2_2AffineGlobalProductWithLpEquiv20260924.affineGlobalProductWithLpEquiv) p =
          affineCoupledDensity p.1 p.2 := by
  rcases VPSP.G2_2AffineSelectedSourceLocalBall20260924.exists_affineSheet_selectedSource_ball q with ⟨r, hr, hsource⟩
  refine ⟨r, hr, ?_⟩
  intro p hp
  rcases hp with ⟨z, hz, rfl⟩
  constructor
  · rw [affineSheetGlobalProductCoordinate_left_inv]
    exact hsource hz
  · exact frozenGlobalSeed_eq_affineCoupledDensity _

end
end VPSP.G2_2AffineSelectedGlobalCoordinateBall20260924

#print axioms VPSP.G2_2AffineSelectedGlobalCoordinateBall20260924.exists_affineSelected_globalCoordinateBall_rawFrozen
