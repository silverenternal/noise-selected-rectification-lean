import Research.NoiseSelectedRectification.G2_2AffineFirstCellPhysicalBaseRetention20260924
import Research.NoiseSelectedRectification.G2_2AffineSelectedSquareAreaBallShrink20260924
import Research.NoiseSelectedRectification.G2_2FixedRankRelativeNeighborhoodSliceLocalization20260923

/-!
# Localizing the label-zero affine selected square in one canonical child

The anchored label-zero cell is an open neighbourhood of its own centre, but
the independently disjointified canonical family need not have the same
label or retain a neighbourhood of that centre.  This file records the exact
local datum that closes the incidence: one canonical child is a relative
neighbourhood of the anchored centre in the literal zero fibre.

Under that datum, only the selected-square radius is shrunk.  The allocation,
anchored label, local-COV certificate, inverse window, area window, actual
slice map, and canonical child index remain literal.  No index is selected
from union coverage.
-/

namespace VPSP.G2_2AffineLabelZeroCanonicalChildLocalization20260924

open Filter Metric Set Topology MeasureTheory
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1CleanStratumLocalGeometry
open VPSP.P1RankSelectedProductCoV
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.P2NSRSOwnedLocalCOVCell VPSP.P2NSRSPhysicalBaseIncidence
open VPSP.P2NSRSCanonicalCellCover VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSCanonicalPhysicalRegion VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSNearLevelFrozenGramInterface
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
open VPSP.G2_2AffineSelectedSquareAreaBallShrink20260924
open VPSP.G2_2AffineFirstCellPhysicalBaseRetention20260924
open VPSP.G2_2AffineRetainedRadiusAreaCertificate20260924
open VPSP.G2_2CanonicalEuclideanCoordinateIdentification20260921
open VPSP.G2_2AffineSameCrossImageAreaCertificate20260924
open VPSP.G2_2AffineBaseFootprintSameChildIncidence20260924
open VPSP.G2_2FixedRankRelativeNeighborhoodSliceLocalization20260923

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- Membership in the first disjointified child does not by itself make that
child a neighbourhood, even relative to the whole ambient space.  This is
the exact topological obstruction preventing a union-cover argument from
supplying the local premise used below. -/
theorem exists_first_disjointified_child_mem_but_not_relativeNeighborhood :
    ∃ U : ℕ → Set ℝ,
      (0 : ℝ) ∈ disjointifyCover U 0 ∧
      disjointifyCover U 0 ∉ 𝓝[(Set.univ : Set ℝ)] (0 : ℝ) := by
  have hsingleton : ({0} : Set ℝ) ∉ 𝓝 (0 : ℝ) := by
    intro h
    rcases Metric.mem_nhds_iff.mp h with ⟨ε, hε, hball⟩
    have hhalf : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      linarith
    have hz := hball hhalf
    simp only [Set.mem_singleton_iff] at hz
    linarith
  let U : ℕ → Set ℝ := fun n => if n = 0 then {0} else Set.univ
  refine ⟨U, ?_, ?_⟩
  · rw [disjointifyCover_zero_eq]
    simp [U]
  · rw [disjointifyCover_zero_eq, nhdsWithin_univ]
    simpa [U] using hsingleton

/-- Before using the anchored-cell inclusion, the common-window calculation
actually identifies the selected footprint image with points of the same
literal physical square.  This stronger local form is what permits a further
ambient shrink into a canonical child. -/
theorem footprint_image_subset_squarePhysicalBase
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
        (affineSquareAmbientPullback
          (affineSheetGlobalProductCoordinate
            (A.allocation.anchored.center i : Plane)) δ) := by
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
  exact hz'

/-- If one literal canonical child is a relative neighbourhood of the
anchored centre in the zero fibre, a common certified selected square can be
shrunk into that same child without changing any label or certificate except
the square radius. -/
theorem exists_shrunk_commonCertifiedWindow_image_subset_canonicalChild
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
    (hlocal : affineCanonicalChild hnonescape hne k ∈
      𝓝[affineSheetNSRSSkeleton.zeroFibre]
        (A.allocation.anchored.center i : Plane)) :
    ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧
      AffineSelectedSquareCommonCertifiedWindow A i W Warea r c δ' ∧
      actualZeroSlice affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          (A.allocation.anchored.center i : Plane) ''
        affineBaseFootprint A
          (affineSquareAmbientPullback
            (affineSheetGlobalProductCoordinate
              (A.allocation.anchored.center i : Plane)) δ') i ⊆
        affineCanonicalChild hnonescape hne k := by
  let q : Plane := A.allocation.anchored.center i
  rcases exists_open_inter_subset_of_mem_nhdsWithin
      affineSheetNSRSSkeleton.zeroFibre
      (affineCanonicalChild hnonescape hne k) q hlocal with
    ⟨V, hVopen, hqV, hVchild⟩
  rcases Metric.mem_nhds_iff.mp (hVopen.mem_nhds hqV) with
    ⟨ε, hε, hballV⟩
  rcases exists_affineCoordinateSquare_subset_globalCoordinateBall q hε with
    ⟨η, hη, hsquare⟩
  let δ' := min δ η
  have hδ' : 0 < δ' := lt_min H.criterion.square_radius_pos hη
  have hsubOld : affineSquareAmbientPullback
      (affineSheetGlobalProductCoordinate q) δ' ⊆
      affineSquareAmbientPullback (affineSheetGlobalProductCoordinate q) δ :=
    affineSquareAmbientPullback_mono (min_le_left _ _)
  have hsubV : affineSquareAmbientPullback
      (affineSheetGlobalProductCoordinate q) δ' ⊆ V := by
    intro z hz
    have hzη : affineSheetGlobalProductCoordinate z ∈
        affineCoordinateSquare (affineSheetGlobalProductCoordinate q) η :=
      affineCoordinateSquare_mono (min_le_right _ _) hz
    have hzball := hsquare hzη
    rw [affineGlobalCoordinateBall_eq_preimage] at hzball
    change affineSheetGlobalProductCoordinateInv
      (affineSheetGlobalProductCoordinate z) ∈ ball q ε at hzball
    rw [affineSheetGlobalProductCoordinate_left_inv] at hzball
    exact hballV hzball
  let criterion' : AffineSelectedSquareAnchoredWindowCriterion A i W r c δ' := {
    radius_pos := H.criterion.radius_pos
    square_radius_pos := hδ'
    canonical := H.criterion.canonical
    square_subset_local := hsubOld.trans H.criterion.square_subset_local
    square_subset_selectedSource :=
      hsubOld.trans H.criterion.square_subset_selectedSource
    selectedImage_subset_window :=
      (image_mono hsubOld).trans H.criterion.selectedImage_subset_window
    squarePhysicalBase_subset_anchoredPhysicalBase := by
      intro z hz
      exact H.criterion.squarePhysicalBase_subset_anchoredPhysicalBase
        ⟨hsubOld hz.1, hz.2⟩ }
  let H' : AffineSelectedSquareCommonCertifiedWindow A i W Warea r c δ' := {
    criterion := criterion'
    chartImage_subset_areaBall :=
      (image_mono hsubOld).trans H.chartImage_subset_areaBall }
  refine ⟨δ', hδ', min_le_left _ _, H', ?_⟩
  have himage := footprint_image_subset_squarePhysicalBase criterion'
  intro y hy
  have hybase := himage hy
  rw [canonicalOwnedPhysicalBase] at hybase
  apply hVchild
  refine ⟨hsubV hybase.1, ?_⟩
  change affineSheetNSRSSkeleton.residual y = 0
  exact sub_eq_zero.mpr hybase.2

/-- The concrete label-zero retention fact and a relative-neighbourhood
canonical child produce the full same-cross-image area certificate.  The
canonical index `k` is supplied by the local incidence datum; it is never
chosen from the countable union cover. -/
theorem exists_labelZero_selectedSquare_sameCrossImageAreaCertificate
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (N : AffineFirstAmbientCellNeighborhood A)
    (W : AffineAnchoredCommonInverseWindow A 0)
    (Hwindow : AffineAnchoredCommonInverseNeighborhoodWindow W)
    (Warea : AffineAnchoredCertifiedAreaWindow A 0)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (k : ℕ)
    (hlocal : affineCanonicalChild hnonescape hne k ∈
      𝓝[affineSheetNSRSSkeleton.zeroFibre]
        (A.allocation.anchored.center 0 : Plane)) :
    ∃ r c δ : ℝ,
      AffineSelectedSquareCommonCertifiedWindow A 0 W Warea r c δ ∧
      AffineSameCrossImageAreaCertificate A hnonescape hne
        (affineSquareAmbientPullback
          (affineSheetGlobalProductCoordinate
            (A.allocation.anchored.center 0 : Plane)) δ) 0 k := by
  rcases Hwindow.exists_selectedSquare_criterion_and_area_of_open_ambientCell
      Warea N.isOpen_zero N.center_zero_mem with
    ⟨r, c, δ, hcriterion, _hmeas, harea⟩
  let H : AffineSelectedSquareCommonCertifiedWindow A 0 W Warea r c δ :=
    ⟨hcriterion, harea⟩
  rcases exists_shrunk_commonCertifiedWindow_image_subset_canonicalChild
      H hnonescape hne k hlocal with
    ⟨δ', _hδ', _hle, H', hchild⟩
  exact ⟨r, c, δ', H',
    H'.toSameCrossImageAreaCertificate hnonescape hne k hchild⟩

end
end VPSP.G2_2AffineLabelZeroCanonicalChildLocalization20260924

#print axioms VPSP.G2_2AffineLabelZeroCanonicalChildLocalization20260924.footprint_image_subset_squarePhysicalBase
#print axioms VPSP.G2_2AffineLabelZeroCanonicalChildLocalization20260924.exists_first_disjointified_child_mem_but_not_relativeNeighborhood
#print axioms VPSP.G2_2AffineLabelZeroCanonicalChildLocalization20260924.exists_shrunk_commonCertifiedWindow_image_subset_canonicalChild
#print axioms VPSP.G2_2AffineLabelZeroCanonicalChildLocalization20260924.exists_labelZero_selectedSquare_sameCrossImageAreaCertificate
