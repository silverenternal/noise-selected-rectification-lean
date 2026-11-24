import Research.NoiseSelectedRectification.G2_2AffineSelectedSquareAnchoredWindowCriterion20260924
import Research.NoiseSelectedRectification.G2_2AffineRetainedRadiusAreaCertificate20260924

/-!
# Shrinking an anchored selected square into the retained area ball

Starting from an already-labelled selected-square criterion, shrink only its
positive square radius.  All allocation, inverse-window, local-COV, centre,
and label data are retained, while the selected-chart image is forced into
the certified area ball at that same centre.
-/

namespace VPSP.G2_2AffineSelectedSquareAreaBallShrink20260924

open Set Metric Topology MeasureTheory
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSPhysicalBaseIncidence VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSCanonicalPhysicalRegion VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2ActualTangentSliceArea
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineContinuousJointRefinementInterface20260924
open VPSP.G1_2AffineJointCanonicalChildBridge20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineSelectedGlobalCoordinateBall20260924
open VPSP.G2_2AffineSelectedGlobalCoordinateBallMeasurable20260924
open VPSP.G2_2AffineSelectedGlobalCoordinateRectangle20260924
open VPSP.G2_2AffineSelectedSquareRawFrozenCOV20260924
open VPSP.G2_2AffineAnchoredCommonInverseWindow20260924
open VPSP.G2_2AffineSelectedSquareAnchoredWindowCriterion20260924
open VPSP.G2_2AffineRetainedRadiusAreaCertificate20260924
open VPSP.G2_2AffineSameCrossImageAreaCertificate20260924
open VPSP.G2_2AffineBaseFootprintSameChildIncidence20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- Axis-aligned affine coordinate squares are monotone in their positive
radius. -/
theorem affineCoordinateSquare_mono {p : ℝ × ℝ} {a b : ℝ}
    (hab : a ≤ b) : affineCoordinateSquare p a ⊆ affineCoordinateSquare p b := by
  rintro z ⟨hz₁, hz₂⟩
  exact ⟨⟨by linarith [hz₁.1], by linarith [hz₁.2]⟩,
    ⟨by linarith [hz₂.1], by linarith [hz₂.2]⟩⟩

/-- The ambient pullbacks of the same coordinate squares inherit radius
monotonicity without changing the global coordinate map. -/
theorem affineSquareAmbientPullback_mono {p : ℝ × ℝ} {a b : ℝ}
    (hab : a ≤ b) :
    affineSquareAmbientPullback p a ⊆ affineSquareAmbientPullback p b := by
  intro z hz
  exact affineCoordinateSquare_mono hab hz

/-- Shrink an existing selected-square criterion into the exact retained area
ball.  The same `A`, `i`, inverse window `W`, canonical radius `r`, and COV
constant `c` remain in the output; only `δ` is replaced by a smaller positive
radius. -/
theorem exists_shrunk_selectedSquare_criterion_chartImage_subset_areaBall
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {i : ℕ} {W : AffineAnchoredCommonInverseWindow A i}
    {r c δ : ℝ}
    (h : AffineSelectedSquareAnchoredWindowCriterion A i W r c δ)
    (Warea : AffineAnchoredCertifiedAreaWindow A i) :
    ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧
      AffineSelectedSquareAnchoredWindowCriterion A i W r c δ' ∧
      let cell := affineSquareAmbientPullback
        (affineSheetGlobalProductCoordinate
          (A.allocation.anchored.center i : Plane)) δ'
      euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (A.allocation.anchored.center i : Plane) '' cell ⊆
        closedBall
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
  have hpre : coordinate ⁻¹' closedBall (coordinate q) Warea.radius ∈ nhds q := by
    apply hcoordinate.continuousAt.preimage_mem_nhds
    exact closedBall_mem_nhds _ Warea.radius_pos
  rcases Metric.mem_nhds_iff.mp hpre with ⟨ε, hε, hball⟩
  rcases exists_affineCoordinateSquare_subset_globalCoordinateBall q hε with
    ⟨η, hη, hsquare⟩
  let δ' := min δ η
  have hδ' : 0 < δ' := lt_min h.square_radius_pos hη
  have hsubOld : affineSquareAmbientPullback
      (affineSheetGlobalProductCoordinate q) δ' ⊆
      affineSquareAmbientPullback (affineSheetGlobalProductCoordinate q) δ :=
    affineSquareAmbientPullback_mono (min_le_left _ _)
  have hsubBall : affineSquareAmbientPullback
      (affineSheetGlobalProductCoordinate q) δ' ⊆ ball q ε := by
    intro z hz
    have hzη : affineSheetGlobalProductCoordinate z ∈
        affineCoordinateSquare (affineSheetGlobalProductCoordinate q) η :=
      affineCoordinateSquare_mono (min_le_right _ _) hz
    have hzglobal := hsquare hzη
    rw [affineGlobalCoordinateBall_eq_preimage] at hzglobal
    change affineSheetGlobalProductCoordinateInv
      (affineSheetGlobalProductCoordinate z) ∈ ball q ε at hzglobal
    rw [affineSheetGlobalProductCoordinate_left_inv] at hzglobal
    exact hzglobal
  let h' : AffineSelectedSquareAnchoredWindowCriterion A i W r c δ' := {
    radius_pos := h.radius_pos
    square_radius_pos := hδ'
    canonical := h.canonical
    square_subset_local := hsubOld.trans h.square_subset_local
    square_subset_selectedSource := hsubOld.trans h.square_subset_selectedSource
    selectedImage_subset_window := (image_mono hsubOld).trans h.selectedImage_subset_window
    squarePhysicalBase_subset_anchoredPhysicalBase := by
      intro z hz
      exact h.squarePhysicalBase_subset_anchoredPhysicalBase ⟨hsubOld hz.1, hz.2⟩ }
  refine ⟨δ', hδ', min_le_left _ _, h', ?_⟩
  dsimp only
  rintro y ⟨z, hz, rfl⟩
  change coordinate z ∈ closedBall (coordinate q) Warea.radius
  exact hball (hsubBall hz)

/-- Complete common certified selected-square payload. -/
structure AffineSelectedSquareCommonCertifiedWindow
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (i : ℕ) (W : AffineAnchoredCommonInverseWindow A i)
    (Warea : AffineAnchoredCertifiedAreaWindow A i)
    (r c δ : ℝ) : Prop where
  criterion : AffineSelectedSquareAnchoredWindowCriterion A i W r c δ
  chartImage_subset_areaBall :
    let cell := affineSquareAmbientPullback
      (affineSheetGlobalProductCoordinate
        (A.allocation.anchored.center i : Plane)) δ
    euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (A.allocation.anchored.center i : Plane) '' cell ⊆
      closedBall
        (euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (A.allocation.anchored.center i : Plane)
          (A.allocation.anchored.center i : Plane)) Warea.radius

/-- The exact selected square used by a common certified window. -/
abbrev AffineSelectedSquareCommonCertifiedWindow.cell
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {i : ℕ} {W : AffineAnchoredCommonInverseWindow A i}
    {Warea : AffineAnchoredCertifiedAreaWindow A i}
    {r c δ : ℝ}
    (_H : AffineSelectedSquareCommonCertifiedWindow A i W Warea r c δ) : Set Plane :=
  affineSquareAmbientPullback
    (affineSheetGlobalProductCoordinate
      (A.allocation.anchored.center i : Plane)) δ

/-- Its canonical base footprint is Borel, using the canonical local-COV
certificate already retained by the same selected-square criterion. -/
theorem AffineSelectedSquareCommonCertifiedWindow.footprint_measurable
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {i : ℕ} {W : AffineAnchoredCommonInverseWindow A i}
    {Warea : AffineAnchoredCertifiedAreaWindow A i}
    {r c δ : ℝ}
    (H : AffineSelectedSquareCommonCertifiedWindow A i W Warea r c δ) :
    MeasurableSet (affineBaseFootprint A H.cell i) := by
  exact measurableSet_canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership ()
    (affineAnchoredCenterStratum A i) r c H.criterion.canonical
    (measurableSet_affineSquareAmbientPullback _ _) H.criterion.square_subset_local

/-- The chart-image field gives literal containment of the same footprint in
the certified tangent ball. -/
theorem AffineSelectedSquareCommonCertifiedWindow.footprint_subset_areaBall
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {i : ℕ} {W : AffineAnchoredCommonInverseWindow A i}
    {Warea : AffineAnchoredCertifiedAreaWindow A i}
    {r c δ : ℝ}
    (H : AffineSelectedSquareCommonCertifiedWindow A i W Warea r c δ) :
    affineBaseFootprint A H.cell i ⊆ closedBall
      (euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (A.allocation.anchored.center i : Plane)
        (A.allocation.anchored.center i : Plane)).snd Warea.radius := by
  exact affineBaseFootprint_subset_certifiedTangentBall_of_chartImage
    A H.cell i Warea.radius H.chartImage_subset_areaBall

/-- Once the still-independent same-child image incidence is supplied, the
common certified square directly instantiates the existing area certificate.
All indices and maps are literal. -/
theorem AffineSelectedSquareCommonCertifiedWindow.toSameCrossImageAreaCertificate
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {i : ℕ} {W : AffineAnchoredCommonInverseWindow A i}
    {Warea : AffineAnchoredCertifiedAreaWindow A i}
    {r c δ : ℝ}
    (H : AffineSelectedSquareCommonCertifiedWindow A i W Warea r c δ)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (k : ℕ)
    (hchild : actualZeroSlice affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane) ''
      affineBaseFootprint A H.cell i ⊆ affineCanonicalChild hnonescape hne k) :
    AffineSameCrossImageAreaCertificate A hnonescape hne H.cell i k := by
  have hjoint : affineBaseFootprint A H.cell i ⊆
      affineJointCell A (affineCanonicalChild hnonescape hne) i k :=
    canonicalOwnedBaseFootprint_subset_affineJointCell_of_tangent_of_image
      A hnonescape hne H.cell i k H.criterion.footprint_subset_tangentCell hchild
  exact Warea.toSameCrossImageAreaCertificate H.footprint_measurable hjoint
    H.footprint_subset_areaBall

/-- Package the preceding shrink as one typed common-window object. -/
theorem exists_affineSelectedSquareCommonCertifiedWindow
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {i : ℕ} {W : AffineAnchoredCommonInverseWindow A i}
    {r c δ : ℝ}
    (h : AffineSelectedSquareAnchoredWindowCriterion A i W r c δ)
    (Warea : AffineAnchoredCertifiedAreaWindow A i) :
    ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧
      AffineSelectedSquareCommonCertifiedWindow A i W Warea r c δ' := by
  rcases exists_shrunk_selectedSquare_criterion_chartImage_subset_areaBall h Warea with
    ⟨δ', hδ', hle, hcriterion, himage⟩
  exact ⟨δ', hδ', hle, ⟨hcriterion, himage⟩⟩

end
end VPSP.G2_2AffineSelectedSquareAreaBallShrink20260924

#print axioms VPSP.G2_2AffineSelectedSquareAreaBallShrink20260924.affineCoordinateSquare_mono
#print axioms VPSP.G2_2AffineSelectedSquareAreaBallShrink20260924.exists_shrunk_selectedSquare_criterion_chartImage_subset_areaBall
#print axioms VPSP.G2_2AffineSelectedSquareAreaBallShrink20260924.exists_affineSelectedSquareCommonCertifiedWindow
#print axioms VPSP.G2_2AffineSelectedSquareAreaBallShrink20260924.AffineSelectedSquareCommonCertifiedWindow.footprint_measurable
#print axioms VPSP.G2_2AffineSelectedSquareAreaBallShrink20260924.AffineSelectedSquareCommonCertifiedWindow.toSameCrossImageAreaCertificate
