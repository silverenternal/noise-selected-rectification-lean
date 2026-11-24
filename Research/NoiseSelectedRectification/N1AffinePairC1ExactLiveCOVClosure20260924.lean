import Research.NoiseSelectedRectification.N1AffinePairExactLiveCOVProducer20260924
import Research.NoiseSelectedRectification.G2_2AffineC1AlignedFirstNormalTubeCell20260924
import Research.NoiseSelectedRectification.G2_2AffineC1AlignedDeterminantBound20260924
import Research.NoiseSelectedRectification.P2NSRSEuclideanLocalGaussianCOV
import Research.NoiseSelectedRectification.N1AffineVariableCorrectionNormalizedTransport20260924

/-!
# Premise-free exact live COV after literal pair-cell refinement

The child-zero C1-window and coordinate-integrability constructions use only
the five fields retained by `AffineAlignedNormalTubeCOVData`: the allocation,
the two local-COV parameters, the square radius, and its certified window.
This file repeats those constructions on an arbitrary
`AffinePairAlignedNormalTubeCell`, retaining the same external child in the
area certificate.  The only change is two explicit restrictions of the
physical square (first into an inverse-agreement ball, then to half radius).

Thus every arbitrary-child local tube has a literal refined tube on which the
exact unnormalised and normalised live measure COV needs no caller-supplied
analytic premise.
-/

namespace VPSP.N1AffinePairC1ExactLiveCOVClosure20260924

open Set Metric Topology MeasureTheory
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSelectedGlobalCoordinateRectangle20260924
open VPSP.G2_2AffineSelectedGlobalCoordinateBallMeasurable20260924
open VPSP.G2_2AffineSelectedSquareRawFrozenCOV20260924
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineSelectedSquareAreaBallShrink20260924
open VPSP.G2_2AffineSelectedSquareAnchoredWindowCriterion20260924
open VPSP.G2_2AffineRetainedRadiusAreaCertificate20260924
open VPSP.G2_2AffineSameCrossImageAreaCertificate20260924
open VPSP.G2_2AffineC1AlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineC1AlignedDeterminantBound20260924
open VPSP.G2_2RefinedC1WindowAllocation20260921
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.N1AffineSetwiseRelativeInteriorCoreCoverObstruction20260924
open VPSP.N1AffineAllChildLiveMeasureCOV20260924
open VPSP.N1AffinePairExactLiveCOVProducer20260924
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924
open VPSP.P2NSRSEuclideanLocalGaussianCOV

noncomputable section

set_option maxHeartbeats 1600000

abbrev Plane := NSRSAmbient 2

/-- An arbitrary-child tube together with an inverse-agreement/C1 ball.  The
external pair and its same-child area certificate remain inside `P`. -/
structure AffinePairC1AlignedNormalTubeCell
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (p : ℕ × ℕ) (q : ℕ) where
  P : AffinePairAlignedNormalTubeCell A hnonescape hne p q
  inverseRadius : ℝ
  inverseRadius_pos : 0 < inverseRadius
  chartImage_subset_inverseBall :
    euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (P.R.A.allocation.anchored.center 0 : Plane) ''
        (affinePairAlignedNormalTubeCellToCOVData P).cell ⊆
      ball
        (euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (P.R.A.allocation.anchored.center 0 : Plane)
          (P.R.A.allocation.anchored.center 0 : Plane)) inverseRadius
  inverseBall_subset_target :
    ball
        (euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (P.R.A.allocation.anchored.center 0 : Plane)
          (P.R.A.allocation.anchored.center 0 : Plane)) inverseRadius ⊆
      (euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (P.R.A.allocation.anchored.center 0 : Plane)).target
  inverse_agreement_c1 : ∀ z ∈ ball
      (euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (P.R.A.allocation.anchored.center 0 : Plane)
        (P.R.A.allocation.anchored.center 0 : Plane)) inverseRadius,
    euclideanRankSelectedProductCoordinateLocalInverse
        affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (P.R.A.allocation.anchored.center 0 : Plane) z =
      (euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (P.R.A.allocation.anchored.center 0 : Plane)).symm z ∧
    ContDiffAt ℝ 1
      (euclideanRankSelectedProductCoordinateLocalInverse
        affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (P.R.A.allocation.anchored.center 0 : Plane)) z

/-- Restrict an arbitrary-child tube into an inverse-agreement/C1 ball. -/
theorem exists_affinePairC1_refinement
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {p : ℕ × ℕ} {q : ℕ}
    (P : AffinePairAlignedNormalTubeCell A hnonescape hne p q) :
    ∃ Q : AffinePairC1AlignedNormalTubeCell A hnonescape hne p q,
      Q.P.R = P.R ∧ Q.P.squareRadius ≤ P.squareRadius ∧
      (affinePairAlignedNormalTubeCellToCOVData Q.P).cell ⊆
        (affinePairAlignedNormalTubeCellToCOVData P).cell := by
  let x : Plane := P.R.A.allocation.anchored.center 0
  obtain ⟨r, ε, hr, hε, _hsource, hcoord, htarget, hC1⟩ :=
    exists_owned_ambient_ball_preimage_euclideanInverseC1Ball
      affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership ()
      (affineAnchoredCenterStratum P.R.A 0).property
  have hxcenter : (affineAnchoredCenterStratum P.R.A 0 : Plane) = x := rfl
  rw [hxcenter] at hcoord htarget hC1
  obtain ⟨η, hη, hsquare⟩ :=
    exists_affineCoordinateSquare_subset_globalCoordinateBall x hε
  let δ' := min P.squareRadius η
  have hδ' : 0 < δ' := lt_min P.window.criterion.square_radius_pos hη
  have hδle : δ' ≤ P.squareRadius := min_le_left _ _
  have hsub : affineSquareAmbientPullback
      (affineSheetGlobalProductCoordinate x) δ' ⊆
      (affinePairAlignedNormalTubeCellToCOVData P).cell :=
    affineSquareAmbientPullback_mono hδle
  have hsubAmbient : affineSquareAmbientPullback
      (affineSheetGlobalProductCoordinate x) δ' ⊆ ball x ε := by
    intro z hz
    have hzη : affineSheetGlobalProductCoordinate z ∈
        affineCoordinateSquare (affineSheetGlobalProductCoordinate x) η :=
      affineCoordinateSquare_mono (min_le_right _ _) hz
    have hzball := hsquare hzη
    rw [affineGlobalCoordinateBall_eq_preimage] at hzball
    change affineSheetGlobalProductCoordinateInv
      (affineSheetGlobalProductCoordinate z) ∈ ball x ε at hzball
    rw [affineSheetGlobalProductCoordinate_left_inv] at hzball
    exact hzball
  let criterion' : AffineSelectedSquareAnchoredWindowCriterion P.R.A 0
      (P.R.commonInverseWindow 0) P.covRadius P.covShift δ' := {
    radius_pos := P.window.criterion.radius_pos
    square_radius_pos := hδ'
    canonical := P.window.criterion.canonical
    square_subset_local := hsub.trans P.window.criterion.square_subset_local
    square_subset_selectedSource :=
      hsub.trans P.window.criterion.square_subset_selectedSource
    selectedImage_subset_window :=
      (image_mono hsub).trans P.window.criterion.selectedImage_subset_window
    squarePhysicalBase_subset_anchoredPhysicalBase := by
      intro z hz
      exact P.window.criterion.squarePhysicalBase_subset_anchoredPhysicalBase
        ⟨hsub hz.1, hz.2⟩ }
  let window' : AffineSelectedSquareCommonCertifiedWindow P.R.A 0
      (P.R.commonInverseWindow 0)
      (Classical.choice (exists_affineAnchoredCertifiedAreaWindow P.R.A 0))
      P.covRadius P.covShift δ' := {
    criterion := criterion'
    chartImage_subset_areaBall :=
      (image_mono hsub).trans P.window.chartImage_subset_areaBall }
  let cell' : Set Plane := affineSquareAmbientPullback
    (affineSheetGlobalProductCoordinate x) δ'
  let cert' : AffineSameCrossImageAreaCertificate P.R.A hnonescape hne
      cell' 0 p.2 :=
    AffineSameCrossImageAreaCertificate.mono
      P.areaCertificate hsub window'.footprint_measurable
  let P' : AffinePairAlignedNormalTubeCell A hnonescape hne p q := {
    relativeCentre := P.relativeCentre
    R := P.R
    centre_eq := P.centre_eq
    covRadius := P.covRadius
    covShift := P.covShift
    squareRadius := δ'
    window := window'
    areaCertificate := by simpa only [cell'] using cert' }
  have himage : euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        x '' (affinePairAlignedNormalTubeCellToCOVData P').cell ⊆
      ball
        (euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          x x) r := by
    rintro z ⟨y, hy, rfl⟩
    exact hcoord (hsubAmbient hy)
  let Q : AffinePairC1AlignedNormalTubeCell A hnonescape hne p q := {
    P := P'
    inverseRadius := r
    inverseRadius_pos := hr
    chartImage_subset_inverseBall := by simpa only [P', x] using himage
    inverseBall_subset_target := by simpa only [P', x] using htarget
    inverse_agreement_c1 := by simpa only [P', x] using hC1 }
  refine ⟨Q, rfl, ?_, ?_⟩
  · simpa [Q, P'] using hδle
  · change cell' ⊆ (affinePairAlignedNormalTubeCellToCOVData P).cell
    exact hsub

/-- Half-radius restriction of a pair-C1 tube together with a compact set
between its exact chart image and the unchanged inverse ball. -/
theorem exists_affinePairC1_halfRadius_compactContainment
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {p : ℕ × ℕ} {q : ℕ}
    (Q : AffinePairC1AlignedNormalTubeCell A hnonescape hne p q) :
    ∃ Q' : AffinePairC1AlignedNormalTubeCell A hnonescape hne p q,
      Q'.P.R = Q.P.R ∧
      Q'.P.squareRadius = Q.P.squareRadius / 2 ∧
      (affinePairAlignedNormalTubeCellToCOVData Q'.P).cell ⊆
        (affinePairAlignedNormalTubeCellToCOVData Q.P).cell ∧
      ∃ K : Set (WithLp 2
        ((fderiv ℝ affineSheetNSRSSkeleton.forward
          (Q'.P.R.A.allocation.anchored.center 0 : Plane)).toLinearMap.range ×
         (fderiv ℝ (derivativeRangeResidual affineSheetNSRSSkeleton.forward
          (Q'.P.R.A.allocation.anchored.center 0 : Plane))
          (Q'.P.R.A.allocation.anchored.center 0 : Plane)).toLinearMap.ker)),
        IsCompact K ∧
        euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (Q'.P.R.A.allocation.anchored.center 0 : Plane) ''
          (affinePairAlignedNormalTubeCellToCOVData Q'.P).cell ⊆ K ∧
        K ⊆ ball
          (euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
            (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
            (Q'.P.R.A.allocation.anchored.center 0 : Plane)
            (Q'.P.R.A.allocation.anchored.center 0 : Plane)) Q'.inverseRadius := by
  let x : Plane := Q.P.R.A.allocation.anchored.center 0
  let δ' := Q.P.squareRadius / 2
  have hδ' : 0 < δ' := half_pos Q.P.window.criterion.square_radius_pos
  have hδle : δ' ≤ Q.P.squareRadius := by
    dsimp only [δ']; linarith [Q.P.window.criterion.square_radius_pos]
  have hcell : affineSquareAmbientPullback
      (affineSheetGlobalProductCoordinate x) δ' ⊆
      (affinePairAlignedNormalTubeCellToCOVData Q.P).cell :=
    affineSquareAmbientPullback_mono hδle
  let criterion' : AffineSelectedSquareAnchoredWindowCriterion Q.P.R.A 0
      (Q.P.R.commonInverseWindow 0) Q.P.covRadius Q.P.covShift δ' := {
    radius_pos := Q.P.window.criterion.radius_pos
    square_radius_pos := hδ'
    canonical := Q.P.window.criterion.canonical
    square_subset_local := hcell.trans Q.P.window.criterion.square_subset_local
    square_subset_selectedSource :=
      hcell.trans Q.P.window.criterion.square_subset_selectedSource
    selectedImage_subset_window :=
      (image_mono hcell).trans Q.P.window.criterion.selectedImage_subset_window
    squarePhysicalBase_subset_anchoredPhysicalBase := by
      intro z hz
      exact Q.P.window.criterion.squarePhysicalBase_subset_anchoredPhysicalBase
        ⟨hcell hz.1, hz.2⟩ }
  let window' : AffineSelectedSquareCommonCertifiedWindow Q.P.R.A 0
      (Q.P.R.commonInverseWindow 0)
      (Classical.choice (exists_affineAnchoredCertifiedAreaWindow Q.P.R.A 0))
      Q.P.covRadius Q.P.covShift δ' := {
    criterion := criterion'
    chartImage_subset_areaBall :=
      (image_mono hcell).trans Q.P.window.chartImage_subset_areaBall }
  let cell' : Set Plane := affineSquareAmbientPullback
    (affineSheetGlobalProductCoordinate x) δ'
  let cert' : AffineSameCrossImageAreaCertificate Q.P.R.A hnonescape hne
      cell' 0 p.2 :=
    AffineSameCrossImageAreaCertificate.mono
      Q.P.areaCertificate hcell window'.footprint_measurable
  let P' : AffinePairAlignedNormalTubeCell A hnonescape hne p q := {
    relativeCentre := Q.P.relativeCentre
    R := Q.P.R
    centre_eq := Q.P.centre_eq
    covRadius := Q.P.covRadius
    covShift := Q.P.covShift
    squareRadius := δ'
    window := window'
    areaCertificate := by simpa only [cell'] using cert' }
  let Q' : AffinePairC1AlignedNormalTubeCell A hnonescape hne p q := {
    P := P'
    inverseRadius := Q.inverseRadius
    inverseRadius_pos := Q.inverseRadius_pos
    chartImage_subset_inverseBall :=
      (image_mono hcell).trans Q.chartImage_subset_inverseBall
    inverseBall_subset_target := Q.inverseBall_subset_target
    inverse_agreement_c1 := Q.inverse_agreement_c1 }
  let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
  let chart := euclideanRankSelectedProductChart
    affineSheetNSRSSkeleton.forward hf x
  let C := affineClosedCoordinateSquare
    (affineSheetGlobalProductCoordinate x) Q'.P.squareRadius
  let F : ℝ × ℝ → WithLp 2
      ((fderiv ℝ affineSheetNSRSSkeleton.forward x).toLinearMap.range ×
       (fderiv ℝ (derivativeRangeResidual affineSheetNSRSSkeleton.forward x) x).toLinearMap.ker) :=
    fun u => chart (affineSheetGlobalProductCoordinateInv u)
  let K := F '' C
  have hF : Continuous F :=
    (contDiff_euclideanRankSelectedProductCoordinate
      affineSheetNSRSSkeleton.forward hf x).continuous.comp
        continuous_affineSheetGlobalProductCoordinateInv
  have hKcompact : IsCompact K :=
    (isCompact_affineClosedCoordinateSquare _ _).image hF
  have himageK : chart '' (affinePairAlignedNormalTubeCellToCOVData Q'.P).cell ⊆ K := by
    rintro z ⟨y, hy, rfl⟩
    refine ⟨affineSheetGlobalProductCoordinate y, ?_, ?_⟩
    · exact ⟨⟨hy.1.1.le, hy.1.2.le⟩, ⟨hy.2.1.le, hy.2.2.le⟩⟩
    · change chart (affineSheetGlobalProductCoordinateInv
        (affineSheetGlobalProductCoordinate y)) = chart y
      rw [affineSheetGlobalProductCoordinate_left_inv]
  have hclosed_old : ∀ u ∈ C,
      affineSheetGlobalProductCoordinateInv u ∈
        (affinePairAlignedNormalTubeCellToCOVData Q.P).cell := by
    intro u hu
    change affineSheetGlobalProductCoordinate
        (affineSheetGlobalProductCoordinateInv u) ∈
      affineCoordinateSquare
        (affineSheetGlobalProductCoordinate x) Q.P.squareRadius
    rw [affineSheetGlobalProductCoordinate_right_inv]
    have hu' : u ∈ affineClosedCoordinateSquare
        (affineSheetGlobalProductCoordinate x) (Q.P.squareRadius / 2) := by
      simpa only [C, Q', P', δ', x] using hu
    exact affineClosedCoordinateSquare_half_subset_open _
      Q.P.window.criterion.square_radius_pos hu'
  have hKball : K ⊆ ball
      (euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward hf x x)
      Q'.inverseRadius := by
    rintro z ⟨u, hu, rfl⟩
    have hold := Q.chartImage_subset_inverseBall
      ⟨affineSheetGlobalProductCoordinateInv u, hclosed_old u hu, rfl⟩
    simpa only [F, Q', x, hf] using hold
  refine ⟨Q', rfl, rfl, ?_, K, hKcompact, ?_, ?_⟩
  · change cell' ⊆ (affinePairAlignedNormalTubeCellToCOVData Q.P).cell
    exact hcell
  · simpa only [chart, x, hf] using himageK
  · simpa only [Q', x, hf] using hKball

/-- Exact live measure and normalised COV on a pair-C1 cell whose chart image
has compact containment in its inverse ball. -/
theorem affinePairC1_exact_live_measureCOV_of_compactContainment
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {p : ℕ × ℕ} {q : ℕ}
    (Q : AffinePairC1AlignedNormalTubeCell A hnonescape hne p q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (_hepsilon : 0 < epsilon)
    (K : Set (WithLp 2
      ((fderiv ℝ affineSheetNSRSSkeleton.forward
        (Q.P.R.A.allocation.anchored.center 0 : Plane)).toLinearMap.range ×
       (fderiv ℝ (derivativeRangeResidual affineSheetNSRSSkeleton.forward
        (Q.P.R.A.allocation.anchored.center 0 : Plane))
        (Q.P.R.A.allocation.anchored.center 0 : Plane)).toLinearMap.ker)))
    (hK : IsCompact K)
    (hchartK : euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (Q.P.R.A.allocation.anchored.center 0 : Plane) ''
        (affinePairAlignedNormalTubeCellToCOVData Q.P).cell ⊆ K)
    (hKball : K ⊆ ball
      (euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (Q.P.R.A.allocation.anchored.center 0 : Plane)
        (Q.P.R.A.allocation.anchored.center 0 : Plane)) Q.inverseRadius) :
    Measure.map (affinePairAlignedNormalTubeCellToCOVData Q.P).physicalToSelected
        ((affinePairAlignedNormalTubeCellToCOVData Q.P).correctedExplicitCellMeasure
          prior epsilon) =
      (affinePairAlignedNormalTubeCellToCOVData Q.P).liveSelectedCellMeasure prior epsilon ∧
    Measure.map (affinePairAlignedNormalTubeCellToCOVData Q.P).physicalToSelected
        (affineNormalizeMeasure
          ((affinePairAlignedNormalTubeCellToCOVData Q.P).correctedExplicitCellMeasure
            prior epsilon)) =
      affineNormalizeMeasure
        ((affinePairAlignedNormalTubeCellToCOVData Q.P).liveSelectedCellMeasure
          prior epsilon) := by
  let x : Plane := Q.P.R.A.allocation.anchored.center 0
  let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse
    affineSheetNSRSSkeleton.forward hf x
  let e := euclideanRankSelectedProductDerivativeEquiv
    affineSheetNSRSSkeleton.forward hf x
  have hcoordinate : IntegrableOn (fun w =>
      |(fderiv ℝ (fun v => Xi (e v)) w).det| *
        ((prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight (Xi (e w))) *
          residualGaussianLikelihood affineSheetNSRSSkeleton epsilon (Xi (e w))))
      (e ⁻¹' ((euclideanRankSelectedProductChart
        affineSheetNSRSSkeleton.forward hf x) ''
          (affinePairAlignedNormalTubeCellToCOVData Q.P).cell)) volume := by
    have hbig := integrableOn_euclideanLocalInverse_gaussianCOVIntegrand_of_isCompact
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility prior x K hK
      (fun z hz => (Q.inverse_agreement_c1 z (hKball hz)).2) epsilon
    exact hbig.mono_set (fun w hw => hchartK hw)
  have hwindow : ∀ z ∈ (affinePairAlignedNormalTubeCellToCOVData Q.P).cell,
      euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward hf x z ∈
        ball (euclideanRankSelectedProductCoordinate
          affineSheetNSRSSkeleton.forward hf x x) Q.inverseRadius := by
    intro z hz
    exact Q.chartImage_subset_inverseBall ⟨z, hz, rfl⟩
  exact affinePair_exact_live_measureCOV_of_coordinateIntegrable
    Q.P prior
    (ball (euclideanRankSelectedProductCoordinate
      affineSheetNSRSSkeleton.forward hf x x) Q.inverseRadius)
    hwindow Q.inverseBall_subset_target
    (fun z hz => (Q.inverse_agreement_c1 z hz).1)
    (fun z hz => (Q.inverse_agreement_c1 z hz).2)
    epsilon hcoordinate

/-- Every arbitrary-child tube has a same-allocation, same-child literal
refinement with exact unnormalised and normalised live measure COV. -/
theorem exists_affinePair_refinement_exact_live_measureCOV
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {p : ℕ × ℕ} {q : ℕ}
    (P : AffinePairAlignedNormalTubeCell A hnonescape hne p q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ Q : AffinePairAlignedNormalTubeCell A hnonescape hne p q,
      Q.R = P.R ∧ Q.squareRadius ≤ P.squareRadius ∧
      (affinePairAlignedNormalTubeCellToCOVData Q).cell ⊆
        (affinePairAlignedNormalTubeCellToCOVData P).cell ∧
      (Measure.map (affinePairAlignedNormalTubeCellToCOVData Q).physicalToSelected
          ((affinePairAlignedNormalTubeCellToCOVData Q).correctedExplicitCellMeasure
            prior epsilon) =
        (affinePairAlignedNormalTubeCellToCOVData Q).liveSelectedCellMeasure prior epsilon ∧
       Measure.map (affinePairAlignedNormalTubeCellToCOVData Q).physicalToSelected
          (affineNormalizeMeasure
            ((affinePairAlignedNormalTubeCellToCOVData Q).correctedExplicitCellMeasure
              prior epsilon)) =
        affineNormalizeMeasure
          ((affinePairAlignedNormalTubeCellToCOVData Q).liveSelectedCellMeasure
            prior epsilon)) := by
  obtain ⟨Q0, hR0, hr0, hcell0⟩ := exists_affinePairC1_refinement P
  obtain ⟨Q, hRQ, hrQ, hcellQ, K, hK, hchartK, hKball⟩ :=
    exists_affinePairC1_halfRadius_compactContainment Q0
  refine ⟨Q.P, hRQ.trans hR0, ?_, hcellQ.trans hcell0, ?_⟩
  · rw [hrQ]
    exact (half_le_self (le_of_lt Q0.P.window.criterion.square_radius_pos)).trans hr0
  · exact affinePairC1_exact_live_measureCOV_of_compactContainment
      Q prior epsilon hepsilon K hK hchartK hKball

end
end VPSP.N1AffinePairC1ExactLiveCOVClosure20260924

#print axioms VPSP.N1AffinePairC1ExactLiveCOVClosure20260924.exists_affinePairC1_refinement
#print axioms VPSP.N1AffinePairC1ExactLiveCOVClosure20260924.exists_affinePairC1_halfRadius_compactContainment
#print axioms VPSP.N1AffinePairC1ExactLiveCOVClosure20260924.affinePairC1_exact_live_measureCOV_of_compactContainment
#print axioms VPSP.N1AffinePairC1ExactLiveCOVClosure20260924.exists_affinePair_refinement_exact_live_measureCOV
