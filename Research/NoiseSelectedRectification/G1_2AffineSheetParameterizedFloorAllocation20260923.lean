import Research.NoiseSelectedRectification.P2NSRSParameterizedCommonWindowAreaAssembly20260923
import Research.NoiseSelectedRectification.G1_2AffineSheetFloorRefinedAllocation20260923

/-!
# Affine-sheet parameterized floor-refined allocation

This instantiates the caller-window parameterized area assembly with the open
local intrinsic-density floor returned at every affine-sheet zero-fibre point.
The result is a literal anchored zero-fibre allocation whose exact slice image
lies in its own positive floor domain.  It has no canonical index, canonical
nonescape, charge, or tube content.
-/

namespace VPSP.G1_2AffineSheetParameterizedFloorAllocation20260923

open MeasureTheory Set
open scoped ENNReal BigOperators
open VPSP.G1_2FloorRefinedAnchoredSliceAllocation20260923
open VPSP.G1_2ZeroFibreAnchoredSliceAllocation20260923
open VPSP.G1_2AffineSheetAnchoredAllocation20260923
open VPSP.G1_2AffineSheetFloorRefinedAllocation20260923
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2LocalIntrinsicGqDensityFloor20260923
open VPSP.P2NSRSParameterizedCommonWindowAreaAssembly20260923
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSClosedGridTaylor
open VPSP.P2NSRSStratumOwnership
open VPSP.P1RectangularNormalGram VPSP.P2ActualTangentSliceArea
open VPSP.P2ActualInverseTangentJacobian VPSP.P2NSRSEuclideanProductCoordinate

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- For every fixed `q`, the affine sheet has a countable exact zero-fibre
allocation with one positive ambient-open intrinsic-density floor per child.
The density floor is asserted only on the returned child image/domain. -/
theorem exists_affineSheet_floorRefinedAnchoredSliceAllocation
    (q : ℕ) :
    ∃ n : ℕ,
      ∃ A : FloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility,
      ∃ c : ℕ → ℝ≥0∞,
        (∀ i, 0 < c i) ∧
        (∀ i, IsOpen (A.floorDomain i)) ∧
        (∀ i, ∀ z ∈ A.floorDomain i, c i ≤ ENNReal.ofReal
          (closedGridDerivedIntrinsicGqIntegrand q affineSheetNSRSSkeleton
            affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1 z)) ∧
        Measure.euclideanHausdorffMeasure n affineSheetNSRSSkeleton.zeroFibre = ∑' i,
          ∫⁻ t in A.anchored.tangentCell i, ENNReal.ofReal
            (normalGramFactor (actualTangentMap affineSheetNSRSSkeleton
              affineSheetNSRSSkeleton_hasCleanStratumCompatibility
              (A.anchored.center i : Plane)
              ((euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
                (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
                (A.anchored.center i : Plane) (A.anchored.center i : Plane)).fst, t))) ∂
                (Measure.euclideanHausdorffMeasure n) := by
  choose c hc V hVopen hxV hfloor using fun x : affineSheetNSRSSkeleton.zeroFibre =>
    exists_affineSheet_open_floorDomain_at_zeroFibre q x
  obtain ⟨n, centers, B, cell, hB, hdisjoint, hcover, hcell, _hcontinuous, himage, hsubset, harea⟩ :=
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
  let A : FloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility :=
    { anchored := anchored
      floorDomain := fun i => V (centers i)
      slice_image_subset_floor := hsubset }
  refine ⟨n, A, fun i => c (centers i), ?_, ?_, ?_, ?_⟩
  · intro i
    exact hc (centers i)
  · intro i
    exact hVopen (centers i)
  · intro i z hz
    exact hfloor (centers i) z hz
  · simpa [A, anchored] using harea

end
end VPSP.G1_2AffineSheetParameterizedFloorAllocation20260923

#print axioms VPSP.G1_2AffineSheetParameterizedFloorAllocation20260923.exists_affineSheet_floorRefinedAnchoredSliceAllocation
