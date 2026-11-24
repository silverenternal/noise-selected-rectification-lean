import Research.NoiseSelectedRectification.G2_2AffineCanonicalCellTranslationMiddleware20260924
import Research.NoiseSelectedRectification.G2_2AffineActualTangentJacobian20260924

/-!
# Affine canonical-certificate source transport

For the literal affine sheet, every field of a reciprocal-grid canonical
owned-COV certificate except selected strict-IFT source containment follows
uniformly from the displayed affine formula.  This module reconstructs the
complete certificate from that one source field and therefore reduces full
certificate transport to exact transport of the opaque selected source.

The remaining premise mentions the actual
`rankSelectedOrthogonalProductChart ... .source`; no explicit global affine
chart is substituted for the selected strict-IFT chart.
-/

namespace VPSP.G2_2AffineCanonicalCertificateSourceTransport20260924

open Set Metric
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetTranslationAtom20260923
open VPSP.G2_2AffineCanonicalCellTranslationMiddleware20260924
open VPSP.G2_2AffineActualTangentJacobian20260924
open VPSP.P2AffineSheetGeometry
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1CleanStratumLocalRecognition
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1ProjectedFibreCompatibility
open VPSP.P1RankSelectedProductCoV
open VPSP.P1RankSelectedProductChartRegularity
open VPSP.P1RankSelectedInverseTubeDifferential
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSLocalCOVCell VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2NSRSCanonicalCellCover VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSCanonicalPhysicalRegion

noncomputable section

abbrev Plane := NSRSAmbient 2

private abbrev affineC1 : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
  affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)

/-- For the affine residual, the derivative of the actual canonically
ambientized local COV chart is the identity at every evaluation point, not
only at its centre. -/
theorem affineSheet_localCOVCellDerivative_eq_id
    (q z : Plane) :
    localCOVCellDerivative affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility q
      (canonicalTargetToAmbient affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility q) z =
      ContinuousLinearMap.id ℝ Plane := by
  let e := rankSelectedOrthogonalProductDerivativeEquiv
    affineSheetNSRSSkeleton.forward affineC1 q
  have hcoordinate :
      fderiv ℝ (rankSelectedProductCoordinate
        affineSheetNSRSSkeleton.forward affineC1 q) z =
        e.toContinuousLinearMap := by
    rw [fderiv_rankSelectedProductCoordinate]
    have hres : fderiv ℝ
        (derivativeRangeResidual affineSheetNSRSSkeleton.forward q) z =
        fderiv ℝ
          (derivativeRangeResidual affineSheetNSRSSkeleton.forward q) q := by
      change fderiv ℝ (derivativeRangeResidual affineSheetPlaneForward q) z =
        fderiv ℝ (derivativeRangeResidual affineSheetPlaneForward q) q
      exact fderiv_affineSheet_derivativeRangeResidual_eq_base q z
    rw [hres]
    exact coe_rankSelectedOrthogonalProductDerivativeEquiv
      affineSheetNSRSSkeleton.forward affineC1 q |>.symm
  unfold localCOVCellDerivative localCOVCellChart
  rw [show ambientizedRankSelectedProductChart affineSheetNSRSSkeleton.forward
      affineC1 q
        (canonicalTargetToAmbient affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility q) =
      fun w => (canonicalTargetToAmbient affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility q)
          (rankSelectedProductCoordinate affineSheetNSRSSkeleton.forward affineC1 q w) by
      funext w
      simp only [ambientizedRankSelectedProductChart]
      rw [rankSelectedProductCoordinate_eq_chart]]
  have hcomp := (canonicalTargetToAmbient affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility q).hasFDerivAt.comp z
      ((contDiff_rankSelectedProductCoordinate
        affineSheetNSRSSkeleton.forward affineC1 q).differentiable
          one_ne_zero z).hasFDerivAt
  have hcomp' := hcomp.fderiv
  change fderiv ℝ (fun w =>
    (canonicalTargetToAmbient affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility q)
        (rankSelectedProductCoordinate affineSheetNSRSSkeleton.forward affineC1 q w)) z = _
    at hcomp'
  rw [hcomp']
  rw [hcoordinate]
  apply ContinuousLinearMap.ext
  intro w
  exact (e.symm_apply_apply w)

/-- The formula-controlled part of the full canonical certificate is uniform:
once the literal reciprocal-grid ball lies in the actual selected strict-IFT
source, all remaining certificate fields follow at that same centre and grid
index. -/
theorem affineSheet_isReciprocalGridCanonicalOwnedCOVCell_of_source_subset
    (q : affineSheetPlaneStratum ()) (n : ℕ)
    (hsource : localCOVCellSource (q : Plane) (1 / ((n : ℝ) + 1)) ⊆
      (rankSelectedOrthogonalProductChart affineSheetNSRSSkeleton.forward
        affineC1 (q : Plane)).source) :
    IsReciprocalGridCanonicalOwnedCOVCell affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility () q n := by
  let r : ℝ := 1 / ((n : ℝ) + 1)
  have hr : 0 < r := by dsimp [r]; positivity
  have hr_le_one : r ≤ 1 := by
    dsimp [r]
    calc
      1 / ((n : ℝ) + 1) ≤ 1 / 1 :=
        one_div_le_one_div_of_le (by norm_num) (by norm_num)
      _ = 1 := by norm_num
  have hcompat : ProjectedFibreCompatibilityOn affineSheetNSRSSkeleton.forward
      (q : Plane) Set.univ := by
    intro z hz hprojected
    exact derivativeRangeProjection_injective_of_range_eq_top
      (fderiv ℝ affineSheetNSRSSkeleton.forward (q : Plane)) (by
        change (fderiv ℝ affineSheetPlaneForward (q : Plane)).toLinearMap.range = ⊤
        rw [fderiv_affineSheetPlaneForward]
        exact affineSheetPlaneForwardLinear_range_eq_top) hprojected
  change IsCanonicalOwnedCOVCell affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility () q r r
  refine ⟨hr, hr, hsource, localCOVCellSource_measurable _ _, ?_,
    localCOVCellChart_measurable _ _ _ _, ?_, ?_, ?_, ?_, ?_⟩
  · exact localCOVCellChart_injOn_of_source_subset _ _ _ _ _ hsource
  · intro z hz
    exact localCOVCell_hasFDerivWithinAt _ _ _ z _ _
  · intro z hz
    rw [affineSheet_localCOVCellDerivative_eq_id]
    change r ≤ |(LinearMap.id : Plane →ₗ[ℝ] Plane).det|
    rw [LinearMap.det_id, abs_one]
    exact hr_le_one
  · intro z hz
    rw [affineSheet_localCOVCellDerivative_eq_id,
      affineSheet_localCOVCellDerivative_eq_id]
    norm_num
  · intro z hz
    have hzsource := hsource hz
    have hfibre :=
      mem_rankSelectedOrthogonalProductChart_originalFibre_iff_of_compatibility
        affineSheetNSRSSkeleton.forward affineC1 (q : Plane) z Set.univ
        hzsource (Set.mem_univ z) hcompat
    have hqtarget : affineSheetNSRSSkeleton.forward (q : Plane) =
        affineSheetNSRSSkeleton.target :=
      (affineSheetPlaneForward_eq_target_iff (q : Plane)).2 q.property
    rw [← hfibre]
    change z ∈ affineSheetPlaneStratum () ↔
      affineSheetNSRSSkeleton.forward z = affineSheetNSRSSkeleton.forward (q : Plane)
    rw [hqtarget]
    change (planeToPair z).2 = 0 ↔
      affineSheetPlaneForward z = affineSheetPlaneTarget
    exact (affineSheetPlaneForward_eq_target_iff z).symm
  · intro z hz
    change affineSheetPlaneForward z = affineSheetPlaneTarget ↔
      z ∈ affineSheetPlaneStratum ()
    exact affineSheetPlaneForward_eq_target_iff z

/-- The exact opaque field still needed for horizontal transport: a selected
source ball at one centre is sent to a selected source ball at the translated
centre, with the same reciprocal-grid radius. -/
def HasAffineSelectedSourceBallTransport : Prop :=
  ∀ (n : ℕ) (q : affineSheetPlaneStratum ()) (a : ℝ),
    localCOVCellSource (q : Plane) (1 / ((n : ℝ) + 1)) ⊆
        (rankSelectedOrthogonalProductChart affineSheetNSRSSkeleton.forward
          affineC1 (q : Plane)).source →
      localCOVCellSource
          (affineSheetStratumTranslation a q : Plane) (1 / ((n : ℝ) + 1)) ⊆
        (rankSelectedOrthogonalProductChart affineSheetNSRSSkeleton.forward
          affineC1 (affineSheetStratumTranslation a q : Plane)).source

/-- Source-ball transport is sufficient for transport of the complete actual
reciprocal-grid certificate.  All non-source fields are reconstructed from
the affine formulas by the preceding theorem. -/
theorem hasAffineReciprocalGridCertificateTransport_of_sourceBallTransport
    (hsource : HasAffineSelectedSourceBallTransport) :
    HasAffineReciprocalGridCertificateTransport := by
  intro n q a hcert
  apply affineSheet_isReciprocalGridCanonicalOwnedCOVCell_of_source_subset
  exact hsource n q a hcert.2.2.1

/-- For the literal affine sheet, full reciprocal-grid certificate transport
is equivalent to transport of its selected-source containment field.  Thus no
other hidden certificate field remains in the Phase-01 obstruction. -/
theorem hasAffineReciprocalGridCertificateTransport_iff_sourceBallTransport :
    HasAffineReciprocalGridCertificateTransport ↔
      HasAffineSelectedSourceBallTransport := by
  constructor
  · intro htransport n q a hsource
    have hcert :=
      affineSheet_isReciprocalGridCanonicalOwnedCOVCell_of_source_subset q n hsource
    exact (htransport n q a hcert).2.2.1
  · exact hasAffineReciprocalGridCertificateTransport_of_sourceBallTransport

/-- Consequently the only remaining selector-naturality premise closes the
actual affine canonical near-level nonescape statement. -/
theorem affineSheet_hasCanonicalNearLevelNonescape_of_sourceBallTransport
    (hsource : HasAffineSelectedSourceBallTransport) :
    HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership := by
  exact affineSheet_hasCanonicalNearLevelNonescape_of_certificateTransport
    (hasAffineReciprocalGridCertificateTransport_of_sourceBallTransport hsource)

end
end VPSP.G2_2AffineCanonicalCertificateSourceTransport20260924

#print axioms VPSP.G2_2AffineCanonicalCertificateSourceTransport20260924.affineSheet_localCOVCellDerivative_eq_id
#print axioms VPSP.G2_2AffineCanonicalCertificateSourceTransport20260924.affineSheet_isReciprocalGridCanonicalOwnedCOVCell_of_source_subset
#print axioms VPSP.G2_2AffineCanonicalCertificateSourceTransport20260924.hasAffineReciprocalGridCertificateTransport_of_sourceBallTransport
#print axioms VPSP.G2_2AffineCanonicalCertificateSourceTransport20260924.hasAffineReciprocalGridCertificateTransport_iff_sourceBallTransport
#print axioms VPSP.G2_2AffineCanonicalCertificateSourceTransport20260924.affineSheet_hasCanonicalNearLevelNonescape_of_sourceBallTransport
