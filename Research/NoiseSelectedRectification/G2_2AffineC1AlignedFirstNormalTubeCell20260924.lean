import Research.NoiseSelectedRectification.G2_2AffineAlignedPhysicalInverseCOV20260924
import Research.NoiseSelectedRectification.G2_2RefinedC1WindowAllocation20260921

/-!
# C1-aligned affine first normal-tube cell

An arbitrary aligned first square need not fit inside the metric ball on
which the strict selected inverse agrees with the IFT inverse.  This module
shrinks only that square, retaining the literal allocation, anchored centre,
local-COV certificate, and same `(0,0)` area certificate.  The resulting
selected-chart image lies in one owned inverse-agreement/C1 ball.
-/

namespace VPSP.G2_2AffineC1AlignedFirstNormalTubeCell20260924

open Filter Set Topology Metric MeasureTheory
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSSourceLocalNormalSectionEstimate
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSelectedGlobalCoordinateBall20260924
open VPSP.G2_2AffineSelectedGlobalCoordinateBallMeasurable20260924
open VPSP.G2_2AffineSelectedGlobalCoordinateRectangle20260924
open VPSP.G2_2AffineSelectedSquareRawFrozenCOV20260924
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineRetainedRadiusAreaCertificate20260924
open VPSP.G1_2AffineSheetAnchoredAllocation20260923
open VPSP.G2_2AffineSelectedSquareAreaBallShrink20260924
open VPSP.G2_2AffineSelectedSquareAnchoredWindowCriterion20260924
open VPSP.G2_2AffineSameCrossImageAreaCertificate20260924
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineAlignedPhysicalInverseCOV20260924
open VPSP.G2_2RefinedC1WindowAllocation20260921
open VPSP.G2_2FrozenHaarGaussianDensityMatch20260923

noncomputable section

set_option maxHeartbeats 800000

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- Base footprints are monotone in the literal ambient cell.  This is the
minimal middleware needed to restrict a same-cross-image area certificate. -/
theorem affineBaseFootprint_mono
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    {cell cell' : Set Plane} {i : ℕ} (hsub : cell' ⊆ cell) :
    affineBaseFootprint A cell' i ⊆ affineBaseFootprint A cell i := by
  intro t ht
  exact ht.imp fun z hz => ⟨hsub hz.1, hz.2⟩

/-- Restrict a same-cross-image area certificate to a measurable smaller
footprint without changing the allocation, centre, slice map, or child
indices. -/
theorem AffineSameCrossImageAreaCertificate.mono
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {cell cell' : Set Plane} {i k : ℕ}
    (C : AffineSameCrossImageAreaCertificate A hnonescape hne cell i k)
    (hsub : cell' ⊆ cell)
    (hmeas : MeasurableSet (affineBaseFootprint A cell' i)) :
    AffineSameCrossImageAreaCertificate A hnonescape hne cell' i k where
  footprint_measurable := hmeas
  footprint_subset_jointCell :=
    (affineBaseFootprint_mono A hsub).trans C.footprint_subset_jointCell
  subcell_area := by
    intro s hs hsmeas
    exact C.subcell_area s
      (hs.trans (affineBaseFootprint_mono A hsub)) hsmeas

/-- An aligned first cell whose exact selected-chart image is contained in a
literal owned Euclidean inverse-agreement/C1 ball at the same anchored
centre. -/
structure AffineC1AlignedFirstNormalTubeCell
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership) where
  P : AffineAlignedFirstNormalTubeCell q hnonescape
  inverseRadius : ℝ
  inverseRadius_pos : 0 < inverseRadius
  chartImage_subset_inverseBall :
    euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (P.R.A.allocation.anchored.center 0 : Plane) '' P.cell ⊆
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

/-- Shrink any aligned first cell into an inverse-agreement/C1 ball while
retaining its exact allocation, centre, local-COV parameters, and same
canonical child `(0,0)`. -/
theorem AffineAlignedFirstNormalTubeCell.exists_c1_refinement
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    ∃ Q : AffineC1AlignedFirstNormalTubeCell q hnonescape,
      Q.P.R = P.R ∧ Q.P.squareRadius ≤ P.squareRadius ∧ Q.P.cell ⊆ P.cell := by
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
      (affineSheetGlobalProductCoordinate x) δ' ⊆ P.cell :=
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
  let cert' : AffineSameCrossImageAreaCertificate P.R.A hnonescape
      affineSheet_zeroFibre_nonempty cell' 0 0 :=
    AffineSameCrossImageAreaCertificate.mono
      P.areaCertificate hsub window'.footprint_measurable
  let P' : AffineAlignedFirstNormalTubeCell q hnonescape := {
    R := P.R
    covRadius := P.covRadius
    covShift := P.covShift
    squareRadius := δ'
    window := window'
    areaCertificate := cert' }
  have himage : euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        x '' P'.cell ⊆
      ball
        (euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          x x) r := by
    rintro z ⟨y, hy, rfl⟩
    apply hcoord
    apply hsubAmbient
    exact hy
  let Q : AffineC1AlignedFirstNormalTubeCell q hnonescape := {
    P := P'
    inverseRadius := r
    inverseRadius_pos := hr
    chartImage_subset_inverseBall := by simpa only [P', x] using himage
    inverseBall_subset_target := by
      simpa only [P', x] using htarget
    inverse_agreement_c1 := by
      simpa only [P', x] using hC1 }
  refine ⟨Q, ?_, ?_, ?_⟩
  · rfl
  · simpa [Q, P'] using hδle
  · simpa [Q, P', cell', x] using hsub

/-- The C1-aligned package directly supplies all four geometric window
arguments of the exact aligned physical inverse-COV theorem. -/
theorem AffineC1AlignedFirstNormalTubeCell.inverseCOV_window
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (Q : AffineC1AlignedFirstNormalTubeCell q hnonescape) :
    let x : Plane := Q.P.R.A.allocation.anchored.center 0
    let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
    let q0 := euclideanRankSelectedProductCoordinate
      affineSheetNSRSSkeleton.forward hf x x
    let window := ball q0 Q.inverseRadius
    (∀ z ∈ Q.P.cell,
      euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward hf x z ∈ window) ∧
    window ⊆ (euclideanRankSelectedProductChart
      affineSheetNSRSSkeleton.forward hf x).target ∧
    (∀ z ∈ window,
      euclideanRankSelectedProductCoordinateLocalInverse
          affineSheetNSRSSkeleton.forward hf x z =
        (euclideanRankSelectedProductChart
          affineSheetNSRSSkeleton.forward hf x).symm z) ∧
    (∀ z ∈ window, ContDiffAt ℝ 1
      (euclideanRankSelectedProductCoordinateLocalInverse
        affineSheetNSRSSkeleton.forward hf x) z) := by
  dsimp only
  refine ⟨?_, Q.inverseBall_subset_target, ?_, ?_⟩
  · intro z hz
    exact Q.chartImage_subset_inverseBall ⟨z, hz, rfl⟩
  · intro z hz
    exact (Q.inverse_agreement_c1 z hz).1
  · intro z hz
    exact (Q.inverse_agreement_c1 z hz).2

/-- Physical inverse-COV on the refined exact cell with all inverse-window
geometry discharged by the C1-aligned package.  Only integrability and
measurability inputs remain explicit. -/
theorem AffineC1AlignedFirstNormalTubeCell.lintegral_physicalWeight_eq_frozenHaar
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (Q : AffineC1AlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ)
    (hphysical_int : IntegrableOn (fun z =>
      (prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight z) *
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z) Q.P.cell volume)
    (hcoordinate_int :
      let x : Plane := Q.P.R.A.allocation.anchored.center 0
      let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
      let Xi := euclideanRankSelectedProductCoordinateLocalInverse
        affineSheetNSRSSkeleton.forward hf x
      let e := euclideanRankSelectedProductDerivativeEquiv
        affineSheetNSRSSkeleton.forward hf x
      IntegrableOn (fun w => |(fderiv ℝ (fun v => Xi (e v)) w).det| *
        ((prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight (Xi (e w))) *
          residualGaussianLikelihood affineSheetNSRSSkeleton epsilon (Xi (e w))))
        (e ⁻¹' ((euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward hf x) ''
          Q.P.cell)) volume)
    (hcoordinateCell :
      let x : Plane := Q.P.R.A.allocation.anchored.center 0
      let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
      let e := euclideanRankSelectedProductDerivativeEquiv
        affineSheetNSRSSkeleton.forward hf x
      MeasurableSet (e ⁻¹' ((euclideanRankSelectedProductChart
        affineSheetNSRSSkeleton.forward hf x) '' Q.P.cell)))
    (hproductMeasurable : Measurable
      (frozenHaarPulledProductDensity
        (euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (Q.P.R.A.allocation.anchored.center 0 : Plane))
        (affineAlignedLiveInverseCOVDensity Q.P prior epsilon))) :
    ∫⁻ y in Q.P.cell, affineAlignedPhysicalWeight Q.P prior epsilon y ∂volume =
      ∫⁻ p in canonicalOwnedCoordinateSubcell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (Q.P.R.A.allocation.anchored.center 0 : Plane) Q.P.cell,
        frozenHaarPulledProductDensity
          (euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward
            (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
            (Q.P.R.A.allocation.anchored.center 0 : Plane))
          (affineAlignedLiveInverseCOVDensity Q.P prior epsilon) p ∂
        ((volume : Measure (SourceNormal affineSheetNSRSSkeleton
          (Q.P.R.A.allocation.anchored.center 0 : Plane))).prod volume) := by
  rcases Q.inverseCOV_window with ⟨hwindow, htarget, hagree, hc1⟩
  exact
    VPSP.G2_2AffineAlignedPhysicalInverseCOV20260924.AffineAlignedFirstNormalTubeCell.lintegral_physicalWeight_eq_frozenHaar
      Q.P prior
    (ball
      (euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (Q.P.R.A.allocation.anchored.center 0 : Plane)
        (Q.P.R.A.allocation.anchored.center 0 : Plane)) Q.inverseRadius)
    hwindow htarget hagree hc1 epsilon hphysical_int hcoordinate_int
    hcoordinateCell hproductMeasurable

/-- Existential producer from the already established aligned first-cell
producer.  No new nonescape assumption or alternate allocation is used. -/
theorem exists_affineC1AlignedFirstNormalTubeCell
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership) :
    Nonempty (AffineC1AlignedFirstNormalTubeCell q hnonescape) := by
  obtain ⟨P⟩ := exists_affineAlignedFirstNormalTubeCell q hnonescape
  obtain ⟨Q, _hR, _hradius, _hcell⟩ :=
    AffineAlignedFirstNormalTubeCell.exists_c1_refinement P
  exact ⟨Q⟩

end
end VPSP.G2_2AffineC1AlignedFirstNormalTubeCell20260924

#print axioms VPSP.G2_2AffineC1AlignedFirstNormalTubeCell20260924.affineBaseFootprint_mono
#print axioms VPSP.G2_2AffineC1AlignedFirstNormalTubeCell20260924.AffineSameCrossImageAreaCertificate.mono
#print axioms VPSP.G2_2AffineC1AlignedFirstNormalTubeCell20260924.AffineAlignedFirstNormalTubeCell.exists_c1_refinement
#print axioms VPSP.G2_2AffineC1AlignedFirstNormalTubeCell20260924.AffineC1AlignedFirstNormalTubeCell.inverseCOV_window
#print axioms VPSP.G2_2AffineC1AlignedFirstNormalTubeCell20260924.AffineC1AlignedFirstNormalTubeCell.lintegral_physicalWeight_eq_frozenHaar
#print axioms VPSP.G2_2AffineC1AlignedFirstNormalTubeCell20260924.exists_affineC1AlignedFirstNormalTubeCell
