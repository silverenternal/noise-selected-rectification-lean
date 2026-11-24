import Research.NoiseSelectedRectification.G2_2AffineAnchoredCommonInverseWindow20260924
import Research.NoiseSelectedRectification.G2_2AffineSelectedSquareCanonicalFootprint20260924
import Research.NoiseSelectedRectification.G2_2CanonicalEuclideanCoordinateIdentification20260921
import Research.NoiseSelectedRectification.G2_2AffineRetainedRadiusAreaCertificate20260924

/-!
# Selected-square criterion for one anchored inverse window

This file isolates the two literal set conditions needed to attach a selected
affine square to one already-labelled anchored cell.  They are deliberately
not inferred from countable cover statements: the square's literal physical
base must lie in the physical base of `ambientCell i`, and its selected-chart
image must lie in the retained inverse window at the same centre `i`.

Under those conditions, canonical base-footprint membership supplies a point
of the same physical square.  Exact canonical/Euclidean coordinate
identification then puts its frozen coordinate in the window; inverse
agreement identifies its actual slice with that physical point.  This proves
both fields of `AffineSelectedFootprintCommonWindowAlignment` without changing
the centre, cell, map, or allocation label.
-/

namespace VPSP.G2_2AffineSelectedSquareAnchoredWindowCriterion20260924

open Set Metric Topology
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1CleanStratumLocalGeometry VPSP.P1RankSelectedProductCoV
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalCellCover VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSPhysicalBaseIncidence VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2ActualTangentSliceArea
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSelectedGlobalCoordinateRectangle20260924
open VPSP.G2_2AffineSelectedSquareRawFrozenCOV20260924
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineAnchoredCommonInverseWindow20260924
open VPSP.G2_2CanonicalEuclideanCoordinateIdentification20260921
open VPSP.G2_2AffineRetainedRadiusAreaCertificate20260924
open VPSP.G1_2ZeroFibreAnchoredCanonicalSliceBridge20260923
open VPSP.G1_2AffineJointCanonicalChildBridge20260924
open VPSP.G2_2AffineBaseFootprintSameChildIncidence20260924
open VPSP.G2_2AffineSameCrossImageAreaCertificate20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- The centre of an affine anchored cell, regarded in the unique literal
affine stratum. -/
def affineAnchoredCenterStratum
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (i : ℕ) : affineSheetPlaneStratum () :=
  ⟨A.allocation.anchored.center i, by
    rw [← affineSheetNSRSSkeleton_zeroFibre]
    exact (A.allocation.anchored.center i).property⟩

/-- The extra topological fact carried by the closed-ball windows constructed
upstream: the frozen base coordinate is an interior point of the retained
window.  This property is deliberately separate from the older window
structure because an arbitrary set containing the base point need not absorb
any selected square. -/
structure AffineAnchoredCommonInverseNeighborhoodWindow
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {i : ℕ} (W : AffineAnchoredCommonInverseWindow A i) : Prop where
  window_mem_nhds : W.window ∈ 𝓝
    (euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
      (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
      (A.allocation.anchored.center i : Plane)
      (A.allocation.anchored.center i : Plane))

/-- Every positive closed-ball inverse window has the neighbourhood property
needed by the selected-square shrinking argument. -/
theorem affineAnchoredCommonInverseNeighborhoodWindow_of_closedBall
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {i : ℕ} (W : AffineAnchoredCommonInverseWindow A i)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hwindow : W.window = Metric.closedBall
      (euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (A.allocation.anchored.center i : Plane)
        (A.allocation.anchored.center i : Plane)) ρ) :
    AffineAnchoredCommonInverseNeighborhoodWindow W := by
  refine ⟨?_⟩
  rw [hwindow]
  exact Metric.closedBall_mem_nhds _ hρ

/-- A neighbourhood inverse window absorbs a positive selected/canonical
square at the same anchored centre.  This constructs the formerly missing
frozen-window producer; the independent same-label physical-base containment
is intentionally not asserted here. -/
theorem AffineAnchoredCommonInverseNeighborhoodWindow.exists_selectedSquare_fits_window
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {i : ℕ} {W : AffineAnchoredCommonInverseWindow A i}
    (H : AffineAnchoredCommonInverseNeighborhoodWindow W) :
    ∃ r c δ : ℝ, 0 < r ∧ 0 < δ ∧
      IsCanonicalOwnedCOVCell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility ()
        (affineAnchoredCenterStratum A i) r c ∧
      let cell := affineSquareAmbientPullback
        (affineSheetGlobalProductCoordinate
          (A.allocation.anchored.center i : Plane)) δ
      cell ⊆ localCOVCellSource (A.allocation.anchored.center i : Plane) r ∧
      cell ⊆ (euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (A.allocation.anchored.center i : Plane)).source ∧
      euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (A.allocation.anchored.center i : Plane) '' cell ⊆ W.window := by
  let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
  let q : Plane := A.allocation.anchored.center i
  let coordinate := euclideanRankSelectedProductCoordinate
    affineSheetNSRSSkeleton.forward hf q
  have hcoordinate : Continuous coordinate :=
    (contDiff_euclideanRankSelectedProductCoordinate
      affineSheetNSRSSkeleton.forward hf q).continuous
  have hpre : coordinate ⁻¹' W.window ∈ 𝓝 q := by
    apply hcoordinate.continuousAt.preimage_mem_nhds
    simpa [coordinate, q, hf] using H.window_mem_nhds
  rcases Metric.mem_nhds_iff.mp hpre with ⟨R, hR, hball⟩
  rcases VPSP.G2_2AffineSelectedSquareCanonicalFootprint20260924.exists_affineSelected_square_canonicalFootprint_preimage
      (affineAnchoredCenterStratum A i) R hR with
    ⟨r, c, δ, hr, hrR, hδ, hcert, hcell, hlocal, hselected, _hmeas, _hpreimage⟩
  refine ⟨r, c, δ, hr, hδ, hcert, hlocal, hselected, ?_⟩
  rintro y ⟨z, hz, rfl⟩
  change coordinate z ∈ W.window
  apply hball
  exact Metric.ball_subset_ball hrR (hlocal hz)

/-- Exact selected-square data sufficient to attach that square to anchored
label `i`.  The last two fields are label-sensitive and cannot be recovered
from union coverage alone. -/
structure AffineSelectedSquareAnchoredWindowCriterion
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (i : ℕ) (W : AffineAnchoredCommonInverseWindow A i)
    (r c δ : ℝ) : Prop where
  radius_pos : 0 < r
  square_radius_pos : 0 < δ
  canonical : IsCanonicalOwnedCOVCell affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility ()
    (affineAnchoredCenterStratum A i) r c
  square_subset_local :
    affineSquareAmbientPullback
        (affineSheetGlobalProductCoordinate
          (A.allocation.anchored.center i : Plane)) δ ⊆
      localCOVCellSource (A.allocation.anchored.center i : Plane) r
  square_subset_selectedSource :
    affineSquareAmbientPullback
        (affineSheetGlobalProductCoordinate
          (A.allocation.anchored.center i : Plane)) δ ⊆
      (euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (A.allocation.anchored.center i : Plane)).source
  selectedImage_subset_window :
    euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (A.allocation.anchored.center i : Plane) ''
      affineSquareAmbientPullback
        (affineSheetGlobalProductCoordinate
          (A.allocation.anchored.center i : Plane)) δ ⊆ W.window
  squarePhysicalBase_subset_anchoredPhysicalBase :
    canonicalOwnedPhysicalBase affineSheetNSRSSkeleton
      (affineSquareAmbientPullback
        (affineSheetGlobalProductCoordinate
          (A.allocation.anchored.center i : Plane)) δ) ⊆
    canonicalOwnedPhysicalBase affineSheetNSRSSkeleton
      (A.allocation.anchored.ambientCell i)

/-- If one anchored ambient cell is an actual neighbourhood of its own
centre, the same shrinking argument places a positive selected/canonical
square simultaneously in that cell and in the retained inverse window.  This
turns the physical-base inclusion into a theorem rather than a free set
premise. -/
theorem AffineAnchoredCommonInverseNeighborhoodWindow.exists_selectedSquare_criterion_of_open_ambientCell
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {i : ℕ} {W : AffineAnchoredCommonInverseWindow A i}
    (H : AffineAnchoredCommonInverseNeighborhoodWindow W)
    (hopen : IsOpen (A.allocation.anchored.ambientCell i))
    (hcenter : (A.allocation.anchored.center i : Plane) ∈
      A.allocation.anchored.ambientCell i) :
    ∃ r c δ : ℝ, AffineSelectedSquareAnchoredWindowCriterion A i W r c δ := by
  let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
  let q : Plane := A.allocation.anchored.center i
  let coordinate := euclideanRankSelectedProductCoordinate
    affineSheetNSRSSkeleton.forward hf q
  have hcoordinate : Continuous coordinate :=
    (contDiff_euclideanRankSelectedProductCoordinate
      affineSheetNSRSSkeleton.forward hf q).continuous
  have hwindowPre : coordinate ⁻¹' W.window ∈ 𝓝 q := by
    apply hcoordinate.continuousAt.preimage_mem_nhds
    simpa [coordinate, q, hf] using H.window_mem_nhds
  have hambient : A.allocation.anchored.ambientCell i ∈ 𝓝 q :=
    hopen.mem_nhds hcenter
  rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hwindowPre hambient) with
    ⟨R, hR, hball⟩
  rcases VPSP.G2_2AffineSelectedSquareCanonicalFootprint20260924.exists_affineSelected_square_canonicalFootprint_preimage
      (affineAnchoredCenterStratum A i) R hR with
    ⟨r, c, δ, hr, hrR, hδ, hcert, _hcell, hlocal, hselected,
      _hmeas, _hpreimage⟩
  let cell := affineSquareAmbientPullback
    (affineSheetGlobalProductCoordinate
      (A.allocation.anchored.center i : Plane)) δ
  have hcellBall : cell ⊆ Metric.ball q R := by
    exact hlocal.trans (Metric.ball_subset_ball hrR)
  have hcellWindow :
      euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward hf q '' cell ⊆
        W.window := by
    rintro y ⟨z, hz, rfl⟩
    change coordinate z ∈ W.window
    exact (hball (hcellBall hz)).1
  have hcellAmbient : cell ⊆ A.allocation.anchored.ambientCell i := by
    intro z hz
    exact (hball (hcellBall hz)).2
  refine ⟨r, c, δ, {
    radius_pos := hr
    square_radius_pos := hδ
    canonical := hcert
    square_subset_local := hlocal
    square_subset_selectedSource := hselected
    selectedImage_subset_window := ?_
    squarePhysicalBase_subset_anchoredPhysicalBase := ?_ }⟩
  · simpa only [cell, q, hf] using hcellWindow
  · rintro z ⟨hzcell, hzforward⟩
    exact ⟨hcellAmbient hzcell, hzforward⟩

/-- The preceding construction can use one common shrunken ball for the
inverse-agreement window, the certified area radius, and the same labelled
open ambient cell.  It also returns Borel measurability of the exact canonical
base footprint, leaving only canonical-child incidence for the downstream
same-cross-image certificate. -/
theorem AffineAnchoredCommonInverseNeighborhoodWindow.exists_selectedSquare_criterion_and_area_of_open_ambientCell
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {i : ℕ} {W : AffineAnchoredCommonInverseWindow A i}
    (H : AffineAnchoredCommonInverseNeighborhoodWindow W)
    (Warea : AffineAnchoredCertifiedAreaWindow A i)
    (hopen : IsOpen (A.allocation.anchored.ambientCell i))
    (hcenter : (A.allocation.anchored.center i : Plane) ∈
      A.allocation.anchored.ambientCell i) :
    ∃ r c δ : ℝ,
      AffineSelectedSquareAnchoredWindowCriterion A i W r c δ ∧
      let cell := affineSquareAmbientPullback
        (affineSheetGlobalProductCoordinate
          (A.allocation.anchored.center i : Plane)) δ
      MeasurableSet (canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane) cell) ∧
      euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (A.allocation.anchored.center i : Plane) '' cell ⊆
        Metric.closedBall
          (euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
            (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
            (A.allocation.anchored.center i : Plane)
            (A.allocation.anchored.center i : Plane)) Warea.radius := by
  let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
  let q : Plane := A.allocation.anchored.center i
  let coordinate := euclideanRankSelectedProductCoordinate
    affineSheetNSRSSkeleton.forward hf q
  have hcoordinate : Continuous coordinate :=
    (contDiff_euclideanRankSelectedProductCoordinate
      affineSheetNSRSSkeleton.forward hf q).continuous
  have hwindowPre : coordinate ⁻¹' W.window ∈ 𝓝 q := by
    apply hcoordinate.continuousAt.preimage_mem_nhds
    simpa [coordinate, q, hf] using H.window_mem_nhds
  have hareaPre : coordinate ⁻¹' Metric.closedBall (coordinate q) Warea.radius ∈ 𝓝 q := by
    apply hcoordinate.continuousAt.preimage_mem_nhds
    exact Metric.closedBall_mem_nhds _ Warea.radius_pos
  have hambient : A.allocation.anchored.ambientCell i ∈ 𝓝 q :=
    hopen.mem_nhds hcenter
  have hall : (coordinate ⁻¹' W.window ∩
      coordinate ⁻¹' Metric.closedBall (coordinate q) Warea.radius) ∩
      A.allocation.anchored.ambientCell i ∈ 𝓝 q :=
    Filter.inter_mem (Filter.inter_mem hwindowPre hareaPre) hambient
  rcases Metric.mem_nhds_iff.mp hall with ⟨R, hR, hball⟩
  rcases VPSP.G2_2AffineSelectedSquareCanonicalFootprint20260924.exists_affineSelected_square_canonicalFootprint_preimage
      (affineAnchoredCenterStratum A i) R hR with
    ⟨r, c, δ, hr, hrR, hδ, hcert, hcellMeas, hlocal, hselected,
      _hcoordinateMeas, _hpreimage⟩
  let cell := affineSquareAmbientPullback
    (affineSheetGlobalProductCoordinate
      (A.allocation.anchored.center i : Plane)) δ
  have hcellBall : cell ⊆ Metric.ball q R :=
    hlocal.trans (Metric.ball_subset_ball hrR)
  have hcellAll : ∀ z ∈ cell,
      coordinate z ∈ W.window ∧
      coordinate z ∈ Metric.closedBall (coordinate q) Warea.radius ∧
      z ∈ A.allocation.anchored.ambientCell i := by
    intro z hz
    rcases hball (hcellBall hz) with ⟨⟨hzW, hzarea⟩, hzambient⟩
    exact ⟨hzW, hzarea, hzambient⟩
  have hchartWindow :
      euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward hf q '' cell ⊆
        W.window := by
    rintro y ⟨z, hz, rfl⟩
    exact (hcellAll z hz).1
  have hchartArea :
      euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward hf q '' cell ⊆
        Metric.closedBall (coordinate q) Warea.radius := by
    rintro y ⟨z, hz, rfl⟩
    exact (hcellAll z hz).2.1
  have hcellAmbient : cell ⊆ A.allocation.anchored.ambientCell i := by
    intro z hz
    exact (hcellAll z hz).2.2
  let criterion : AffineSelectedSquareAnchoredWindowCriterion A i W r c δ := {
    radius_pos := hr
    square_radius_pos := hδ
    canonical := hcert
    square_subset_local := hlocal
    square_subset_selectedSource := hselected
    selectedImage_subset_window := by simpa only [cell, q, hf] using hchartWindow
    squarePhysicalBase_subset_anchoredPhysicalBase := by
      rintro z ⟨hzcell, hzforward⟩
      exact ⟨hcellAmbient hzcell, hzforward⟩ }
  refine ⟨r, c, δ, criterion, ?_, ?_⟩
  · exact measurableSet_canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership ()
      (affineAnchoredCenterStratum A i) r c hcert hcellMeas hlocal
  · simpa only [cell, q, coordinate, hf] using hchartArea

/-- A canonical base-footprint point of the selected square has its literal
frozen Euclidean coordinate in the retained window. -/
theorem AffineSelectedSquareAnchoredWindowCriterion.footprint_frozen_subset
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {i : ℕ} {W : AffineAnchoredCommonInverseWindow A i}
    {r c δ : ℝ} (h : AffineSelectedSquareAnchoredWindowCriterion A i W r c δ) :
    ∀ t ∈ canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (A.allocation.anchored.center i : Plane)
      (affineSquareAmbientPullback
        (affineSheetGlobalProductCoordinate
          (A.allocation.anchored.center i : Plane)) δ),
      affineAnchoredFrozenCoordinate A i t ∈ W.window := by
  intro t ht
  apply h.selectedImage_subset_window
  rw [euclideanRankSelectedChart_image_eq_toLp_canonicalOwnedCoordinateSubcell
    affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    (A.allocation.anchored.center i : Plane)
    (affineSquareAmbientPullback
      (affineSheetGlobalProductCoordinate
        (A.allocation.anchored.center i : Plane)) δ)]
  refine ⟨_, ?_, rfl⟩
  exact ht

/-- The actual slice image of the same selected footprint lies in the same
anchored physical base.  The proof identifies the footprint point with a
point of the physical square via the exact selected chart and retained inverse
agreement. -/
theorem AffineSelectedSquareAnchoredWindowCriterion.footprint_image_subset_physicalBase
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {i : ℕ} {W : AffineAnchoredCommonInverseWindow A i}
    {r c δ : ℝ} (h : AffineSelectedSquareAnchoredWindowCriterion A i W r c δ) :
    actualZeroSlice affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane) ''
      canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane)
        (affineSquareAmbientPullback
          (affineSheetGlobalProductCoordinate
            (A.allocation.anchored.center i : Plane)) δ) ⊆
      canonicalOwnedPhysicalBase affineSheetNSRSSkeleton
        (A.allocation.anchored.ambientCell i) := by
  rintro y ⟨t, ht, rfl⟩
  have htW := h.footprint_frozen_subset t ht
  rw [W.actual_eq_chart_symm t htW]
  rw [canonicalOwnedPhysicalBase]
  have hcoord : affineAnchoredFrozenCoordinate A i t ∈
      euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (A.allocation.anchored.center i : Plane) ''
      affineSquareAmbientPullback
        (affineSheetGlobalProductCoordinate
          (A.allocation.anchored.center i : Plane)) δ := by
    rw [euclideanRankSelectedChart_image_eq_toLp_canonicalOwnedCoordinateSubcell
      affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (A.allocation.anchored.center i : Plane)
      (affineSquareAmbientPullback
        (affineSheetGlobalProductCoordinate
          (A.allocation.anchored.center i : Plane)) δ)]
    exact ⟨_, ht, rfl⟩
  rcases hcoord with ⟨z, hz, hzt⟩
  have hzsource := h.square_subset_selectedSource hz
  have hinv := (euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
    (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
    (A.allocation.anchored.center i : Plane)).left_inv hzsource
  rw [← hzt, hinv]
  rcases (mem_canonicalOwnedBaseFootprint_iff_exists_physicalBase
    affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership ()
    (affineAnchoredCenterStratum A i) r c h.canonical
    h.square_subset_local t).1 ht with ⟨z', hz', hzcoord⟩
  have hz'source := h.square_subset_selectedSource hz'.1
  have hz'raw := hzcoord
  simp [affineAnchoredCenterStratum, localCOVCellChart,
    ambientizedRankSelectedProductChart] at hz'raw
  have hcancel := (canonicalTargetToAmbient affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    (A.allocation.anchored.center i : Plane)).symm_apply_apply
      (rankSelectedOrthogonalProductChart affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (A.allocation.anchored.center i : Plane) z')
  have hz'raw' := hcancel.symm.trans hz'raw
  have hp0fst :
      (euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (A.allocation.anchored.center i : Plane)
        (A.allocation.anchored.center i : Plane)).fst =
      derivativeRangeProjection
        (fderiv ℝ affineSheetNSRSSkeleton.forward
          (A.allocation.anchored.center i : Plane))
        (affineSheetNSRSSkeleton.forward
          (A.allocation.anchored.center i : Plane)) := by
    simp [euclideanRankSelectedProductCoordinate, derivativeRangeResidual]
  have hz'euclidean :
      euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (A.allocation.anchored.center i : Plane) z' =
      affineAnchoredFrozenCoordinate A i t := by
    rw [euclideanRankSelectedProductChart_apply]
    change WithLp.toLp 2
      (rankSelectedOrthogonalProductChart affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (A.allocation.anchored.center i : Plane) z') = _
    rw [affineAnchoredFrozenCoordinate, hp0fst]
    exact congrArg (WithLp.toLp 2) hz'raw'
  have hzz' : z = z' := by
    apply (euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
      (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
      (A.allocation.anchored.center i : Plane)).injOn hzsource hz'source
    exact hzt.trans hz'euclidean.symm
  subst z'
  exact h.squarePhysicalBase_subset_anchoredPhysicalBase hz'

/-- The selected-square criterion constructs the exact common-window
alignment consumed by the anchored base-footprint middleware. -/
theorem AffineSelectedSquareAnchoredWindowCriterion.toCommonWindowAlignment
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {i : ℕ} {W : AffineAnchoredCommonInverseWindow A i}
    {r c δ : ℝ} (h : AffineSelectedSquareAnchoredWindowCriterion A i W r c δ) :
    AffineSelectedFootprintCommonWindowAlignment W
      (affineSquareAmbientPullback
        (affineSheetGlobalProductCoordinate
          (A.allocation.anchored.center i : Plane)) δ) :=
  { footprint_frozen_subset := h.footprint_frozen_subset
    footprint_image_subset_physicalBase := h.footprint_image_subset_physicalBase }

/-- The two literal selected-square conditions close the source-side
containment used by the same-child middleware. -/
theorem AffineSelectedSquareAnchoredWindowCriterion.footprint_subset_tangentCell
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {i : ℕ} {W : AffineAnchoredCommonInverseWindow A i}
    {r c δ : ℝ} (h : AffineSelectedSquareAnchoredWindowCriterion A i W r c δ) :
    canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane)
        (affineSquareAmbientPullback
          (affineSheetGlobalProductCoordinate
            (A.allocation.anchored.center i : Plane)) δ) ⊆
      A.allocation.anchored.tangentCell i :=
  h.toCommonWindowAlignment.footprint_subset_tangentCell

/-- With an explicitly retained single-child bridge, the common shrunken
selected square also yields the full same-cross-image area certificate.  The
canonical index is exactly `B.canonicalIndex i`; no child is selected from
union coverage inside this theorem. -/
theorem AffineAnchoredCommonInverseNeighborhoodWindow.exists_selectedSquare_sameCrossImageAreaCertificate_of_open_ambientCell
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {i : ℕ} {W : AffineAnchoredCommonInverseWindow A i}
    (H : AffineAnchoredCommonInverseNeighborhoodWindow W)
    (Warea : AffineAnchoredCertifiedAreaWindow A i)
    (hopen : IsOpen (A.allocation.anchored.ambientCell i))
    (hcenter : (A.allocation.anchored.center i : Plane) ∈
      A.allocation.anchored.ambientCell i)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (B : AnchoredCanonicalSliceBridge affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
      A.allocation.anchored) :
    ∃ r c δ : ℝ,
      let cell := affineSquareAmbientPullback
        (affineSheetGlobalProductCoordinate
          (A.allocation.anchored.center i : Plane)) δ
      AffineSelectedSquareAnchoredWindowCriterion A i W r c δ ∧
      AffineSameCrossImageAreaCertificate A hnonescape hne cell i
        (B.canonicalIndex i) := by
  rcases H.exists_selectedSquare_criterion_and_area_of_open_ambientCell
      Warea hopen hcenter with
    ⟨r, c, δ, hcriterion, hmeas, hchartArea⟩
  let cell := affineSquareAmbientPullback
    (affineSheetGlobalProductCoordinate
      (A.allocation.anchored.center i : Plane)) δ
  have htangent : canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (A.allocation.anchored.center i : Plane) cell ⊆
      A.allocation.anchored.tangentCell i := by
    simpa only [cell] using hcriterion.footprint_subset_tangentCell
  have hphysical : actualZeroSlice affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane) ''
      canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane) cell ⊆
      canonicalOwnedPhysicalBase affineSheetNSRSSkeleton
        (A.allocation.anchored.ambientCell i) := by
    simpa only [cell] using hcriterion.footprint_image_subset_physicalBase
  have hchild : actualZeroSlice affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane) ''
      canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane) cell ⊆
      affineCanonicalChild hnonescape hne (B.canonicalIndex i) :=
    hphysical.trans (physicalBase_subset_canonicalSlice
      affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
      A.allocation.anchored B i)
  have hjoint := canonicalOwnedBaseFootprint_subset_affineJointCell_of_tangent_of_image
    A hnonescape hne cell i (B.canonicalIndex i) htangent hchild
  have hcert : AffineSameCrossImageAreaCertificate A hnonescape hne cell i
      (B.canonicalIndex i) :=
    Warea.toSameCrossImageAreaCertificate_of_chartImage hmeas hjoint
      (by simpa only [cell] using hchartArea)
  exact ⟨r, c, δ, hcriterion, hcert⟩

end
end VPSP.G2_2AffineSelectedSquareAnchoredWindowCriterion20260924

#print axioms VPSP.G2_2AffineSelectedSquareAnchoredWindowCriterion20260924.AffineSelectedSquareAnchoredWindowCriterion.footprint_frozen_subset
#print axioms VPSP.G2_2AffineSelectedSquareAnchoredWindowCriterion20260924.AffineSelectedSquareAnchoredWindowCriterion.footprint_image_subset_physicalBase
#print axioms VPSP.G2_2AffineSelectedSquareAnchoredWindowCriterion20260924.AffineSelectedSquareAnchoredWindowCriterion.footprint_subset_tangentCell
#print axioms VPSP.G2_2AffineSelectedSquareAnchoredWindowCriterion20260924.affineAnchoredCommonInverseNeighborhoodWindow_of_closedBall
#print axioms VPSP.G2_2AffineSelectedSquareAnchoredWindowCriterion20260924.AffineAnchoredCommonInverseNeighborhoodWindow.exists_selectedSquare_fits_window
#print axioms VPSP.G2_2AffineSelectedSquareAnchoredWindowCriterion20260924.AffineAnchoredCommonInverseNeighborhoodWindow.exists_selectedSquare_criterion_of_open_ambientCell
#print axioms VPSP.G2_2AffineSelectedSquareAnchoredWindowCriterion20260924.AffineAnchoredCommonInverseNeighborhoodWindow.exists_selectedSquare_criterion_and_area_of_open_ambientCell
#print axioms VPSP.G2_2AffineSelectedSquareAnchoredWindowCriterion20260924.AffineAnchoredCommonInverseNeighborhoodWindow.exists_selectedSquare_sameCrossImageAreaCertificate_of_open_ambientCell
