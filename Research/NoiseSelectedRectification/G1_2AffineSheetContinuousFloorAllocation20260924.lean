import Research.NoiseSelectedRectification.G1_2AffineSheetParameterizedFloorAllocation20260923
import Research.NoiseSelectedRectification.G1_2AnchoredSliceAllocationContinuity20260924

/-!
# Affine continuous floor-refined anchored allocation

This is the concrete affine consumer of the parameterized area producer's
per-cell continuity payload.  It packages exactly the same anchored cells,
positive intrinsic-density floors, and Hausdorff reassembly, while retaining
`ContinuousOn actualZeroSlice` on each returned tangent cell.  It is not a
canonical allocation, an anchored/canonical bridge, or a charge statement.
-/

namespace VPSP.G1_2AffineSheetContinuousFloorAllocation20260924

open MeasureTheory Set Topology
open scoped ENNReal BigOperators
open VPSP.G1_2FloorRefinedAnchoredSliceAllocation20260923
open VPSP.G1_2ZeroFibreAnchoredSliceAllocation20260923
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineSheetFloorRefinedAllocation20260923
open VPSP.G1_2AffineSheetAnchoredAllocation20260923
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2LocalIntrinsicGqDensityFloor20260923
open VPSP.P2NSRSParameterizedCommonWindowAreaAssembly20260923
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSClosedGridTaylor VPSP.P2NSRSStratumOwnership
open VPSP.P1RectangularNormalGram VPSP.P2ActualTangentSliceArea
open VPSP.P2ActualInverseTangentJacobian VPSP.P2NSRSEuclideanProductCoordinate

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- For fixed `q`, the affine parameterized floor allocation retains continuity
of the literal actual zero slice on every returned tangent cell.  The floor,
area, and reassembly content are exactly those of its producer. -/
theorem exists_affineSheet_continuousFloorRefinedAnchoredSliceAllocation
    (q : ℕ) :
    ∃ n : ℕ,
      ∃ A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility,
      ∃ c : ℕ → ℝ≥0∞,
        (∀ i, 0 < c i) ∧
        (∀ i, IsOpen (A.allocation.floorDomain i)) ∧
        (∀ i, ∀ z ∈ A.allocation.floorDomain i, c i ≤ ENNReal.ofReal
          (closedGridDerivedIntrinsicGqIntegrand q affineSheetNSRSSkeleton
            affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1 z)) ∧
        Measure.euclideanHausdorffMeasure n affineSheetNSRSSkeleton.zeroFibre = ∑' i,
          ∫⁻ t in A.allocation.anchored.tangentCell i, ENNReal.ofReal
            (normalGramFactor (actualTangentMap affineSheetNSRSSkeleton
              affineSheetNSRSSkeleton_hasCleanStratumCompatibility
              (A.allocation.anchored.center i : Plane)
              ((euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
                (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
                (A.allocation.anchored.center i : Plane)
                (A.allocation.anchored.center i : Plane)).fst, t))) ∂
                (Measure.euclideanHausdorffMeasure n) := by
  choose c hc V hVopen hxV hfloor using fun x : affineSheetNSRSSkeleton.zeroFibre =>
    exists_affineSheet_open_floorDomain_at_zeroFibre q x
  obtain ⟨n, centers, B, cell, hB, hdisjoint, hcover, hcell, hcontinuous,
    himage, hsubset, harea⟩ :=
    exists_parameterized_actualSlice_zeroFibre_area_assembly_of_common_normalRank
      affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership affineSheet_zeroFibre_nonempty 1 V
      hVopen hxV (fun z => affineSheet_normalRank_eq_one z)
  let anchored : ZeroFibreAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility :=
    { center := centers
      ambientCell := B
      tangentCell := cell
      ambient_measurable := hB
      ambient_pairwise_disjoint := hdisjoint
      zeroFibre_covered := hcover
      tangent_measurable := hcell
      slice_image_eq := himage }
  let floorAllocation : FloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility :=
    { anchored := anchored
      floorDomain := fun i => V (centers i)
      slice_image_subset_floor := hsubset }
  let A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility :=
    { allocation := floorAllocation
      continuousOn_actualZeroSlice := hcontinuous }
  refine ⟨n, A, fun i => c (centers i), ?_, ?_, ?_, ?_⟩
  · intro i
    exact hc (centers i)
  · intro i
    exact hVopen (centers i)
  · intro i z hz
    exact hfloor (centers i) z hz
  · simpa [A, floorAllocation, anchored] using harea

end
end VPSP.G1_2AffineSheetContinuousFloorAllocation20260924

#print axioms VPSP.G1_2AffineSheetContinuousFloorAllocation20260924.exists_affineSheet_continuousFloorRefinedAnchoredSliceAllocation
