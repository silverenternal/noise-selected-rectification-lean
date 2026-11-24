import Research.NoiseSelectedRectification.G2_2AffineC1AlignedFirstNormalTubeCell20260924
import Research.NoiseSelectedRectification.G2_2AffineAlignedLiveDensityDeterminantEnvelope20260924

/-!
# Finite selected-inverse determinant bound on a C1-aligned refinement

The stored C1 cell is open, so its mere containment in an open agreement ball
does not imply a uniform derivative bound up to its boundary.  We shrink its
literal affine square radius by one half.  The corresponding closed affine
square then lies strictly inside the original cell and gives a compact domain
on which the determinant of the same selected local inverse is continuous.
-/

namespace VPSP.G2_2AffineC1AlignedDeterminantBound20260924

open Set Metric Topology MeasureTheory
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSSourceLocalNormalSectionEstimate
open VPSP.P2NSRSPhysicalBaseIncidence
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineSheetAnchoredAllocation20260923
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSelectedGlobalCoordinateRectangle20260924
open VPSP.G2_2AffineSelectedGlobalCoordinateBallMeasurable20260924
open VPSP.G2_2AffineSelectedSquareRawFrozenCOV20260924
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineRetainedRadiusAreaCertificate20260924
open VPSP.G2_2AffineSelectedSquareAnchoredWindowCriterion20260924
open VPSP.G2_2AffineSelectedSquareAreaBallShrink20260924
open VPSP.G2_2AffineSameCrossImageAreaCertificate20260924
open VPSP.G2_2CanonicalEuclideanCoordinateIdentification20260921
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineAlignedFirstCylinderSaturation20260924
open VPSP.G2_2AffineC1AlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineAlignedLiveDensityDeterminantEnvelope20260924

noncomputable section

set_option maxHeartbeats 1200000

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- The closed coordinate square used only as the compact envelope of the
half-radius open physical cell. -/
def affineClosedCoordinateSquare (p : ℝ × ℝ) (δ : ℝ) : Set (ℝ × ℝ) :=
  Icc (p.1 - δ) (p.1 + δ) ×ˢ Icc (p.2 - δ) (p.2 + δ)

theorem isCompact_affineClosedCoordinateSquare (p : ℝ × ℝ) (δ : ℝ) :
    IsCompact (affineClosedCoordinateSquare p δ) :=
  isCompact_Icc.prod isCompact_Icc

/-- The closed half-radius square is strictly contained in the old open
square.  The strict margin is the essential input missing from an arbitrary
open-cell containment certificate. -/
theorem affineClosedCoordinateSquare_half_subset_open
    (p : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ) :
    affineClosedCoordinateSquare p (δ / 2) ⊆ affineCoordinateSquare p δ := by
  rintro z ⟨hz₁, hz₂⟩
  exact ⟨⟨by linarith [hz₁.1], by linarith [hz₁.2]⟩,
    ⟨by linarith [hz₂.1], by linarith [hz₂.2]⟩⟩

/-- Every C1-aligned cell admits a same-object half-radius refinement whose
exact frozen-Haar product preimages carry a finite selected-local-inverse
determinant bound. -/
theorem AffineC1AlignedFirstNormalTubeCell.exists_halfRadius_finite_determinantBound
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (Q : AffineC1AlignedFirstNormalTubeCell q hnonescape) :
    ∃ Q' : AffineC1AlignedFirstNormalTubeCell q hnonescape,
      ∃ H : ℝ≥0∞,
        Q'.P.R = Q.P.R ∧
        Q'.P.squareRadius = Q.P.squareRadius / 2 ∧
        Q'.P.cell ⊆ Q.P.cell ∧ H ≠ ∞ ∧
        ∀ p ∈ alignedNormalWindow Q'.P ×ˢ
          canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
            affineSheetNSRSSkeleton_hasCleanStratumCompatibility
            (Q'.P.R.A.allocation.anchored.center 0 : Plane) Q'.P.cell,
          affineAlignedLiveInverseDeterminant Q'.P
            ((affineAlignedSelectedDerivativeEquiv Q'.P).symm
              (WithLp.toLp 2 p)) ≤ H := by
  let x : Plane := Q.P.R.A.allocation.anchored.center 0
  let δ' := Q.P.squareRadius / 2
  have hδ' : 0 < δ' := half_pos Q.P.window.criterion.square_radius_pos
  have hδle : δ' ≤ Q.P.squareRadius := by
    dsimp only [δ']
    linarith [Q.P.window.criterion.square_radius_pos]
  have hsub : affineSquareAmbientPullback
      (affineSheetGlobalProductCoordinate x) δ' ⊆ Q.P.cell :=
    affineSquareAmbientPullback_mono hδle
  let criterion' : AffineSelectedSquareAnchoredWindowCriterion Q.P.R.A 0
      (Q.P.R.commonInverseWindow 0) Q.P.covRadius Q.P.covShift δ' := {
    radius_pos := Q.P.window.criterion.radius_pos
    square_radius_pos := hδ'
    canonical := Q.P.window.criterion.canonical
    square_subset_local := hsub.trans Q.P.window.criterion.square_subset_local
    square_subset_selectedSource :=
      hsub.trans Q.P.window.criterion.square_subset_selectedSource
    selectedImage_subset_window :=
      (image_mono hsub).trans Q.P.window.criterion.selectedImage_subset_window
    squarePhysicalBase_subset_anchoredPhysicalBase := by
      intro z hz
      exact Q.P.window.criterion.squarePhysicalBase_subset_anchoredPhysicalBase
        ⟨hsub hz.1, hz.2⟩ }
  let window' : AffineSelectedSquareCommonCertifiedWindow Q.P.R.A 0
      (Q.P.R.commonInverseWindow 0)
      (Classical.choice (exists_affineAnchoredCertifiedAreaWindow Q.P.R.A 0))
      Q.P.covRadius Q.P.covShift δ' := {
    criterion := criterion'
    chartImage_subset_areaBall :=
      (image_mono hsub).trans Q.P.window.chartImage_subset_areaBall }
  let cell' : Set Plane := affineSquareAmbientPullback
    (affineSheetGlobalProductCoordinate x) δ'
  let cert' : AffineSameCrossImageAreaCertificate Q.P.R.A hnonescape
      affineSheet_zeroFibre_nonempty cell' 0 0 :=
    AffineSameCrossImageAreaCertificate.mono
      Q.P.areaCertificate hsub window'.footprint_measurable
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
    chartImage_subset_inverseBall :=
      (image_mono hsub).trans Q.chartImage_subset_inverseBall
    inverseBall_subset_target := Q.inverseBall_subset_target
    inverse_agreement_c1 := Q.inverse_agreement_c1 }
  let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
  let chart := euclideanRankSelectedProductChart
    affineSheetNSRSSkeleton.forward hf x
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse
    affineSheetNSRSSkeleton.forward hf x
  let e := euclideanRankSelectedProductDerivativeEquiv
    affineSheetNSRSSkeleton.forward hf x
  let C := affineClosedCoordinateSquare
    (affineSheetGlobalProductCoordinate x) δ'
  let F : ℝ × ℝ → Plane := fun u =>
    e.symm (chart (affineSheetGlobalProductCoordinateInv u))
  let K : Set Plane := F '' C
  have hF : Continuous F := by
    exact e.symm.continuous.comp
      ((contDiff_euclideanRankSelectedProductCoordinate
        affineSheetNSRSSkeleton.forward hf x).continuous.comp
          continuous_affineSheetGlobalProductCoordinateInv)
  have hK : IsCompact K :=
    (isCompact_affineClosedCoordinateSquare _ _).image hF
  have hclosed_old : ∀ u ∈ C,
      affineSheetGlobalProductCoordinateInv u ∈ Q.P.cell := by
    intro u hu
    change affineSheetGlobalProductCoordinate
        (affineSheetGlobalProductCoordinateInv u) ∈
      affineCoordinateSquare (affineSheetGlobalProductCoordinate x)
        Q.P.squareRadius
    rw [affineSheetGlobalProductCoordinate_right_inv]
    exact affineClosedCoordinateSquare_half_subset_open _
      Q.P.window.criterion.square_radius_pos hu
  let phi : Plane → Plane := fun w => Xi (e w)
  have hphi : ∀ w ∈ K, ContDiffAt ℝ 1 phi w := by
    rintro w ⟨u, hu, rfl⟩
    have hzold := hclosed_old u hu
    have hball := Q.chartImage_subset_inverseBall
      ⟨affineSheetGlobalProductCoordinateInv u, hzold, rfl⟩
    have hXi := (Q.inverse_agreement_c1 _ hball).2
    have heq : e (F u) = chart (affineSheetGlobalProductCoordinateInv u) := by
      simp [F]
    exact (heq ▸ hXi).comp (F u) e.contDiff.contDiffAt
  have hdetContinuous : ContinuousOn
      (fun w : Plane => |(fderiv ℝ phi w).det|) K := by
    intro w hw
    exact (ContinuousLinearMap.continuous_det.continuousAt.comp_continuousWithinAt
      ((hphi w hw).continuousAt_fderiv (by norm_num)).continuousWithinAt).abs
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hdetContinuous
  let H : ℝ≥0∞ := ENNReal.ofReal (max B 0)
  refine ⟨Q', H, rfl, rfl, ?_, ENNReal.ofReal_ne_top, ?_⟩
  · simpa [Q', P', cell', x] using hsub
  · intro p hp
    have htangent : p.2 ∈ alignedTangentWindow Q'.P := by
      refine ⟨derivativeRangeProjection
        (fderiv ℝ affineSheetNSRSSkeleton.forward
          (Q'.P.R.A.allocation.anchored.center 0 : Plane))
        (affineSheetNSRSSkeleton.forward
          (Q'.P.R.A.allocation.anchored.center 0 : Plane)), ?_⟩
      exact hp.2
    have hpcoord : p ∈ alignedCoordinateSubcell Q'.P :=
      VPSP.G2_2AffineAlignedFirstCylinderSaturation20260924.AffineAlignedFirstNormalTubeCell.hasAlignedCoordinateRectangularMixing
        Q'.P p.1 p.2 hp.1 htangent
    rw [alignedCoordinateSubcell,
      canonicalOwnedCoordinateSubcell_eq_rankSelectedChart_image] at hpcoord
    rcases hpcoord with ⟨z, hz, hraw⟩
    have hzC : affineSheetGlobalProductCoordinate z ∈ C := by
      change affineSheetGlobalProductCoordinate z ∈
        affineClosedCoordinateSquare (affineSheetGlobalProductCoordinate x) δ'
      change affineSheetGlobalProductCoordinate z ∈
        affineCoordinateSquare (affineSheetGlobalProductCoordinate x) δ' at hz
      exact ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩
    have hchart : chart z = WithLp.toLp 2 p := by
      rw [euclideanRankSelectedProductChart_apply]
      exact congrArg (WithLp.toLp 2) hraw
    have hwK : e.symm (WithLp.toLp 2 p) ∈ K := by
      refine ⟨affineSheetGlobalProductCoordinate z, hzC, ?_⟩
      change e.symm (chart (affineSheetGlobalProductCoordinateInv
        (affineSheetGlobalProductCoordinate z))) = e.symm (WithLp.toLp 2 p)
      rw [affineSheetGlobalProductCoordinate_left_inv, hchart]
    change ENNReal.ofReal |(fderiv ℝ phi
      (e.symm (WithLp.toLp 2 p))).det| ≤ H
    apply ENNReal.ofReal_le_ofReal
    calc
      |(fderiv ℝ phi (e.symm (WithLp.toLp 2 p))).det| =
          ‖|(fderiv ℝ phi (e.symm (WithLp.toLp 2 p))).det|‖ := by
            symm
            exact Real.norm_of_nonneg (abs_nonneg _)
      _ ≤ B := hB _ hwK
      _ ≤ max B 0 := le_max_left _ _

end
end VPSP.G2_2AffineC1AlignedDeterminantBound20260924

#print axioms VPSP.G2_2AffineC1AlignedDeterminantBound20260924.isCompact_affineClosedCoordinateSquare
#print axioms VPSP.G2_2AffineC1AlignedDeterminantBound20260924.affineClosedCoordinateSquare_half_subset_open
#print axioms VPSP.G2_2AffineC1AlignedDeterminantBound20260924.AffineC1AlignedFirstNormalTubeCell.exists_halfRadius_finite_determinantBound
