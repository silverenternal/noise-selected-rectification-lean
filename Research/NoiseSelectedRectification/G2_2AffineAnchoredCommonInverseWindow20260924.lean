import Research.NoiseSelectedRectification.G2_2AffineAnchoredBaseFootprintAlignment20260924
import Research.NoiseSelectedRectification.P2NSRSFixedSourceCommonWindow

/-!
# Affine anchored common inverse-window middleware

The fixed-source theory constructs windows on which the metric Euclidean
local inverse used by `actualZeroSlice` agrees with the inverse of the
topological selected chart.  The parameterized anchored allocation currently
forgets that witness.  This file gives the minimal retained-window structure
and derives injectivity of the literal actual slice on every tangent subset
whose frozen coordinates stay in that window.

Combining the retained window with selected-footprint window containment and
physical-base image incidence constructs the exact alignment structure from
`G2_2AffineAnchoredBaseFootprintAlignment20260924`.
-/

namespace VPSP.G2_2AffineAnchoredCommonInverseWindow20260924

open Set
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2NSRSPhysicalBaseIncidence
open VPSP.P2ActualTangentSliceArea
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineAnchoredBaseFootprintAlignment20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- The frozen normal/tangent coordinate used by the actual zero slice at one
anchored centre. -/
def affineAnchoredFrozenCoordinate
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (i : ℕ)
    (t : (fderiv ℝ
      (derivativeRangeResidual affineSheetNSRSSkeleton.forward
        (A.allocation.anchored.center i : Plane))
      (A.allocation.anchored.center i : Plane)).toLinearMap.ker) :=
  WithLp.toLp 2
    ((euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
      (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
      (A.allocation.anchored.center i : Plane)
      (A.allocation.anchored.center i : Plane)).fst, t)

/-- The exact common inverse-window data discarded by the current anchored
allocation interface.  It retains one coordinate window inside the selected
chart target, agreement of the metric actual slice with the chart inverse on
that window, and containment of the anchored tangent cell in the window. -/
structure AffineAnchoredCommonInverseWindow
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (i : ℕ) where
  window : Set (WithLp 2
    ((fderiv ℝ affineSheetNSRSSkeleton.forward
      (A.allocation.anchored.center i : Plane)).toLinearMap.range ×
    (fderiv ℝ
      (derivativeRangeResidual affineSheetNSRSSkeleton.forward
        (A.allocation.anchored.center i : Plane))
      (A.allocation.anchored.center i : Plane)).toLinearMap.ker))
  window_subset_target : window ⊆
    (euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
      (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
      (A.allocation.anchored.center i : Plane)).target
  actual_eq_chart_symm : ∀ t, affineAnchoredFrozenCoordinate A i t ∈ window →
    actualZeroSlice affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane) t =
      (euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (A.allocation.anchored.center i : Plane)).symm
          (affineAnchoredFrozenCoordinate A i t)
  tangentCell_frozen_subset : ∀ t ∈ A.allocation.anchored.tangentCell i,
    affineAnchoredFrozenCoordinate A i t ∈ window

/-- On every source subset whose frozen coordinates lie in the retained
window, the literal actual-zero-slice map is injective.  The proof uses only
chart-inverse injectivity on its target and injectivity of `t ↦ (p₀.fst,t)`.
-/
theorem AffineAnchoredCommonInverseWindow.injOn_actualZeroSlice
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {i : ℕ} (W : AffineAnchoredCommonInverseWindow A i)
    (s : Set ((fderiv ℝ
      (derivativeRangeResidual affineSheetNSRSSkeleton.forward
        (A.allocation.anchored.center i : Plane))
      (A.allocation.anchored.center i : Plane)).toLinearMap.ker))
    (hs : ∀ t ∈ s, affineAnchoredFrozenCoordinate A i t ∈ W.window) :
    Set.InjOn
      (actualZeroSlice affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane)) s := by
  intro t ht u hu htu
  have htW := hs t ht
  have huW := hs u hu
  rw [W.actual_eq_chart_symm t htW, W.actual_eq_chart_symm u huW] at htu
  have hcoord :=
    (euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
      (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
      (A.allocation.anchored.center i : Plane)).symm.injOn
        (W.window_subset_target htW) (W.window_subset_target huW) htu
  have hsnd := congrArg (fun p => p.snd) hcoord
  simpa [affineAnchoredFrozenCoordinate] using hsnd

/-- Selected-footprint data which fits one retained anchored inverse window.
The image-incidence field is exactly the remaining ambient statement needed
by the preceding alignment theorem. -/
structure AffineSelectedFootprintCommonWindowAlignment
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {i : ℕ} (W : AffineAnchoredCommonInverseWindow A i)
    (cell : Set Plane) : Prop where
  footprint_frozen_subset : ∀ t ∈
    canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (A.allocation.anchored.center i : Plane) cell,
    affineAnchoredFrozenCoordinate A i t ∈ W.window
  footprint_image_subset_physicalBase :
    actualZeroSlice affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane) ''
      canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane) cell ⊆
      canonicalOwnedPhysicalBase affineSheetNSRSSkeleton
        (A.allocation.anchored.ambientCell i)

/-- A retained common inverse window converts selected-footprint window and
image incidence into the exact alignment structure needed for source
containment. -/
theorem AffineSelectedFootprintCommonWindowAlignment.toBaseFootprintAlignment
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {i : ℕ} {W : AffineAnchoredCommonInverseWindow A i}
    {cell : Set Plane}
    (h : AffineSelectedFootprintCommonWindowAlignment W cell) :
    AffineAnchoredBaseFootprintAlignment A cell i := by
  refine {
    injOn_actualZeroSlice := W.injOn_actualZeroSlice _ (by
    intro t ht
    rcases ht with ht | ht
    · exact h.footprint_frozen_subset t ht
    · exact W.tangentCell_frozen_subset t ht)
    footprint_image_subset_physicalBase := h.footprint_image_subset_physicalBase }

/-- Consumer form: the common-window alignment closes producer (1), namely
containment of the selected base footprint in anchored tangent cell `i`. -/
theorem AffineSelectedFootprintCommonWindowAlignment.footprint_subset_tangentCell
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {i : ℕ} {W : AffineAnchoredCommonInverseWindow A i}
    {cell : Set Plane}
    (h : AffineSelectedFootprintCommonWindowAlignment W cell) :
    canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane) cell ⊆
      A.allocation.anchored.tangentCell i :=
  h.toBaseFootprintAlignment.footprint_subset_tangentCell

end
end VPSP.G2_2AffineAnchoredCommonInverseWindow20260924

#print axioms VPSP.G2_2AffineAnchoredCommonInverseWindow20260924.AffineAnchoredCommonInverseWindow.injOn_actualZeroSlice
#print axioms VPSP.G2_2AffineAnchoredCommonInverseWindow20260924.AffineSelectedFootprintCommonWindowAlignment.footprint_subset_tangentCell
