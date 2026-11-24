import Research.NoiseSelectedRectification.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924

/-!
# Relative-ball extraction for affine safe cores
-/
namespace VPSP.N1AffineCoreRelativeBallMiddleware20260926

open Filter Set Topology MeasureTheory Metric
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923

noncomputable section
abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

theorem exists_pos_radius_ball_inter_zeroFibre_subset_relativeInteriorCore
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (k : ℕ) {x : Plane}
    (hx : x ∈ affineCanonicalRelativeInteriorCore hnonescape hne k) :
    ∃ r : ℝ, 0 < r ∧
      Metric.ball x r ∩ affineSheetNSRSSkeleton.zeroFibre ⊆
        affineCanonicalRelativeInteriorCore hnonescape hne k := by
  let O : Set Plane :=
    nearLevelCanonicalAllocationSource affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne k \
      closure (affineCanonicalPreviousSources hnonescape hne k)
  have hsourceOpen : IsOpen
      (nearLevelCanonicalAllocationSource affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne k) := by
    exact isOpen_nearLevelCanonicalSource affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape
      (nearLevelCanonicalAllocationCenters affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne k)
  have hOopen : IsOpen O := by
    dsimp only [O]
    exact IsOpen.sdiff hsourceOpen isClosed_closure
  have hxO : x ∈ O := hx.1
  have hcoreNhds : affineCanonicalRelativeInteriorCore hnonescape hne k ∈
      nhdsWithin x affineSheetNSRSSkeleton.zeroFibre := by
    simpa only [affineCanonicalRelativeInteriorCore, O, inter_comm] using
      (inter_mem_nhdsWithin affineSheetNSRSSkeleton.zeroFibre
        (hOopen.mem_nhds hxO))
  exact (Metric.mem_nhdsWithin_iff.mp hcoreNhds)

end
end VPSP.N1AffineCoreRelativeBallMiddleware20260926

#print axioms VPSP.N1AffineCoreRelativeBallMiddleware20260926.exists_pos_radius_ball_inter_zeroFibre_subset_relativeInteriorCore
