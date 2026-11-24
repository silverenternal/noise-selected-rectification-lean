import Research.NoiseSelectedRectification.G2_2AffineC1AlignedDeterminantBound20260924
import Research.NoiseSelectedRectification.G2_2AffineC1AlignedIntegrabilityMiddleware20260924

/-!
# Compact coordinate sandwich for a half-radius C1-aligned cell

The half-radius refinement provides a strict global-coordinate margin.  This
module retains the resulting compact coordinate hull as a typed certificate
and applies the exact coordinate-integrability middleware to the same refined
cell, selected chart, derivative equivalence, and local inverse.
-/

namespace VPSP.G2_2AffineC1HalfRadiusCompactSandwich20260924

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
open VPSP.G2_2AffineSelectedSquareRawFrozenCOV20260924
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineSelectedGlobalCoordinateBallMeasurable20260924
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineC1AlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineC1AlignedDeterminantBound20260924
open VPSP.G2_2AffineC1AlignedIntegrabilityMiddleware20260924
open VPSP.G2_2AffineRetainedRadiusAreaCertificate20260924
open VPSP.G2_2AffineSelectedSquareAnchoredWindowCriterion20260924
open VPSP.G2_2AffineSelectedSquareAreaBallShrink20260924
open VPSP.G2_2AffineSameCrossImageAreaCertificate20260924
open VPSP.G1_2AffineSheetAnchoredAllocation20260923

noncomputable section

set_option maxHeartbeats 1600000

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- A compact set between the exact selected-chart image and the retained
inverse-agreement/C1 ball of the same C1-aligned cell. -/
structure AffineC1CoordinateCompactSandwich
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (Q : AffineC1AlignedFirstNormalTubeCell q hnonescape) where
  K : Set (WithLp 2
    ((fderiv ℝ affineSheetNSRSSkeleton.forward
      (Q.P.R.A.allocation.anchored.center 0 : Plane)).toLinearMap.range ×
     (fderiv ℝ (derivativeRangeResidual affineSheetNSRSSkeleton.forward
      (Q.P.R.A.allocation.anchored.center 0 : Plane))
      (Q.P.R.A.allocation.anchored.center 0 : Plane)).toLinearMap.ker))
  isCompact_K : IsCompact K
  chartImage_subset_K :
    euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
      (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
      (Q.P.R.A.allocation.anchored.center 0 : Plane) '' Q.P.cell ⊆ K
  K_subset_inverseBall : K ⊆ ball
    (euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
      (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
      (Q.P.R.A.allocation.anchored.center 0 : Plane)
      (Q.P.R.A.allocation.anchored.center 0 : Plane)) Q.inverseRadius

/-- Every C1-aligned cell has a same-allocation half-radius refinement with an
explicit compact coordinate sandwich. -/
theorem AffineC1AlignedFirstNormalTubeCell.exists_halfRadius_compactSandwich
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (Q : AffineC1AlignedFirstNormalTubeCell q hnonescape) :
    ∃ Q' : AffineC1AlignedFirstNormalTubeCell q hnonescape,
      Q'.P.R = Q.P.R ∧
      Q'.P.squareRadius = Q.P.squareRadius / 2 ∧
      Q'.P.cell ⊆ Q.P.cell ∧
      Nonempty (AffineC1CoordinateCompactSandwich Q') := by
  let x : Plane := Q.P.R.A.allocation.anchored.center 0
  let δ' := Q.P.squareRadius / 2
  have hδ' : 0 < δ' := half_pos Q.P.window.criterion.square_radius_pos
  have hδle : δ' ≤ Q.P.squareRadius := by
    dsimp only [δ']
    linarith [Q.P.window.criterion.square_radius_pos]
  have hcell : affineSquareAmbientPullback
      (affineSheetGlobalProductCoordinate x) δ' ⊆ Q.P.cell :=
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
  let cert' : AffineSameCrossImageAreaCertificate Q.P.R.A hnonescape
      affineSheet_zeroFibre_nonempty cell' 0 0 :=
    AffineSameCrossImageAreaCertificate.mono
      Q.P.areaCertificate hcell window'.footprint_measurable
  let P' : AffineAlignedFirstNormalTubeCell q hnonescape := {
    R := Q.P.R
    covRadius := Q.P.covRadius
    covShift := Q.P.covShift
    squareRadius := δ'
    window := window'
    areaCertificate := cert' }
  let Q' : AffineC1AlignedFirstNormalTubeCell q hnonescape := {
    P := P'
    inverseRadius := Q.inverseRadius
    inverseRadius_pos := Q.inverseRadius_pos
    chartImage_subset_inverseBall := by
      exact (image_mono hcell).trans Q.chartImage_subset_inverseBall
    inverseBall_subset_target := by
      exact Q.inverseBall_subset_target
    inverse_agreement_c1 := by
      exact Q.inverse_agreement_c1 }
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
  have hF : Continuous F := by
    exact (contDiff_euclideanRankSelectedProductCoordinate
      affineSheetNSRSSkeleton.forward hf x).continuous.comp
        continuous_affineSheetGlobalProductCoordinateInv
  have hKcompact : IsCompact K :=
    (isCompact_affineClosedCoordinateSquare _ _).image hF
  have himageK : chart '' Q'.P.cell ⊆ K := by
    rintro p ⟨z, hz, rfl⟩
    refine ⟨affineSheetGlobalProductCoordinate z, ?_, ?_⟩
    · change affineSheetGlobalProductCoordinate z ∈
        affineClosedCoordinateSquare
          (affineSheetGlobalProductCoordinate x) Q'.P.squareRadius
      change affineSheetGlobalProductCoordinate z ∈
        affineCoordinateSquare
          (affineSheetGlobalProductCoordinate x) Q'.P.squareRadius at hz
      exact ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩
    · change chart (affineSheetGlobalProductCoordinateInv
        (affineSheetGlobalProductCoordinate z)) = chart z
      rw [affineSheetGlobalProductCoordinate_left_inv]
  have hclosed_old : ∀ u ∈ C,
      affineSheetGlobalProductCoordinateInv u ∈ Q.P.cell := by
    intro u hu
    change affineSheetGlobalProductCoordinate
        (affineSheetGlobalProductCoordinateInv u) ∈
      affineCoordinateSquare
        (affineSheetGlobalProductCoordinate
          (Q.P.R.A.allocation.anchored.center 0 : Plane)) Q.P.squareRadius
    rw [affineSheetGlobalProductCoordinate_right_inv]
    have hu' : u ∈ affineClosedCoordinateSquare
        (affineSheetGlobalProductCoordinate
          (Q.P.R.A.allocation.anchored.center 0 : Plane))
        (Q.P.squareRadius / 2) := by
      simpa only [C, Q', P', δ', x] using hu
    exact affineClosedCoordinateSquare_half_subset_open _
      Q.P.window.criterion.square_radius_pos hu'
  have hKball : K ⊆ ball
      (euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward hf x x)
      Q'.inverseRadius := by
    rintro p ⟨u, hu, rfl⟩
    have hold := Q.chartImage_subset_inverseBall
      ⟨affineSheetGlobalProductCoordinateInv u, hclosed_old u hu, rfl⟩
    simpa only [F, Q', x, hf] using hold
  let S : AffineC1CoordinateCompactSandwich Q' := {
    K := K
    isCompact_K := hKcompact
    chartImage_subset_K := by simpa only [chart, x, hf] using himageK
    K_subset_inverseBall := by simpa only [Q', x, hf] using hKball }
  refine ⟨Q', ?_, ?_, ?_, ⟨S⟩⟩
  · rfl
  · rfl
  · simpa only [Q', P', cell', x] using hcell

/-- The returned half-radius refinement has coordinate Gaussian-COV
integrability without a caller-supplied coordinate-integrability premise. -/
theorem AffineC1AlignedFirstNormalTubeCell.exists_halfRadius_coordinateGaussianCOV_integrable
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (Q : AffineC1AlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ Q' : AffineC1AlignedFirstNormalTubeCell q hnonescape,
      Q'.P.R = Q.P.R ∧
      Q'.P.squareRadius = Q.P.squareRadius / 2 ∧
      Q'.P.cell ⊆ Q.P.cell ∧
      let x : Plane := Q'.P.R.A.allocation.anchored.center 0
      let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
      let Xi := euclideanRankSelectedProductCoordinateLocalInverse
        affineSheetNSRSSkeleton.forward hf x
      let e := euclideanRankSelectedProductDerivativeEquiv
        affineSheetNSRSSkeleton.forward hf x
      IntegrableOn (fun w => |(fderiv ℝ (fun v => Xi (e v)) w).det| *
        ((prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight (Xi (e w))) *
          residualGaussianLikelihood affineSheetNSRSSkeleton epsilon (Xi (e w))))
        (e ⁻¹' ((euclideanRankSelectedProductChart
          affineSheetNSRSSkeleton.forward hf x) '' Q'.P.cell)) volume := by
  obtain ⟨Q', hR, hradius, hcell, ⟨S⟩⟩ :=
    VPSP.G2_2AffineC1HalfRadiusCompactSandwich20260924.AffineC1AlignedFirstNormalTubeCell.exists_halfRadius_compactSandwich Q
  refine ⟨Q', hR, hradius, hcell, ?_⟩
  exact VPSP.G2_2AffineC1AlignedIntegrabilityMiddleware20260924.AffineC1AlignedFirstNormalTubeCell.integrableOn_coordinateGaussianCOV_of_compactContainment
    Q' prior epsilon hepsilon S.K S.isCompact_K
    S.chartImage_subset_K S.K_subset_inverseBall

end
end VPSP.G2_2AffineC1HalfRadiusCompactSandwich20260924

#print axioms VPSP.G2_2AffineC1HalfRadiusCompactSandwich20260924.AffineC1AlignedFirstNormalTubeCell.exists_halfRadius_compactSandwich
#print axioms VPSP.G2_2AffineC1HalfRadiusCompactSandwich20260924.AffineC1AlignedFirstNormalTubeCell.exists_halfRadius_coordinateGaussianCOV_integrable
