import Research.NoiseSelectedRectification.G2_2AffineAlignedFirstCylinderSaturation20260924

/-!
# Finite normal integral on the literal aligned projection window

The cylinder middleware fixes its normal window as the normal projection of
the exact canonical coordinate subcell.  This module proves that same window
is open and lies in the certified finite area ball.  It then bounds the exact
transported coupled-Gaussian normal envelope on that window by a finite,
directly consumable constant.
-/

namespace VPSP.G2_2AffineAlignedNormalWindowIntegral20260924

open Set Topology MeasureTheory Metric
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSCanonicalPhysicalRegion VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSSourceLocalNormalSectionEstimate
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSelectedGlobalCoordinateRectangle20260924
open VPSP.G2_2AffineSelectedSquareRawFrozenCOV20260924
open VPSP.G2_2AffineExplicitRawCoordinateBridge20260924
open VPSP.G2_2AffineRetainedRadiusAreaCertificate20260924
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineAlignedFirstCylinderSaturation20260924
open VPSP.G2_2AffineCoupledNormalEnvelope20260923
open VPSP.G2_2CanonicalEuclideanCoordinateIdentification20260921

noncomputable section

set_option maxHeartbeats 1200000

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- The exact base normal coordinate used by the cylinder definition. -/
def affineAlignedNormalCenter
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    SourceNormal affineSheetNSRSSkeleton
      (P.R.A.allocation.anchored.center 0 : Plane) :=
  derivativeRangeProjection
    (fderiv ℝ affineSheetNSRSSkeleton.forward
      (P.R.A.allocation.anchored.center 0 : Plane))
    (affineSheetNSRSSkeleton.forward
      (P.R.A.allocation.anchored.center 0 : Plane))

/-- The finite closed normal ball inherited from the exact certified
selected-chart area ball stored in `P.window`. -/
def alignedNormalBoundingBall
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    Set (SourceNormal affineSheetNSRSSkeleton
      (P.R.A.allocation.anchored.center 0 : Plane)) :=
  Metric.closedBall (affineAlignedNormalCenter P)
    (Classical.choice (exists_affineAnchoredCertifiedAreaWindow P.R.A 0)).radius

private theorem isOpen_affineAlignedCell
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    IsOpen P.cell := by
  exact ((isOpen_Ioo.prod isOpen_Ioo).preimage
    continuous_affineSheetGlobalProductCoordinate)

private theorem isOpen_alignedCoordinateSubcell
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    IsOpen (alignedCoordinateSubcell P) := by
  let x : Plane := P.R.A.allocation.anchored.center 0
  let chart := euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
    (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)) x
  have himage : IsOpen (chart '' P.cell) :=
    chart.isOpen_image_of_subset_source (isOpen_affineAlignedCell P)
      P.window.criterion.square_subset_selectedSource
  have hident : chart '' P.cell =
      WithLp.toLp 2 '' alignedCoordinateSubcell P := by
    exact euclideanRankSelectedChart_image_eq_toLp_canonicalOwnedCoordinateSubcell
      affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      x P.cell
  have hopen_image : IsOpen
      ((WithLp.homeomorphProd 2
        (SourceNormal affineSheetNSRSSkeleton x)
        (SourceTangent affineSheetNSRSSkeleton x)) '' (chart '' P.cell)) :=
    (WithLp.homeomorphProd 2
      (SourceNormal affineSheetNSRSSkeleton x)
      (SourceTangent affineSheetNSRSSkeleton x)).isOpen_image.mpr himage
  have heq : (WithLp.homeomorphProd 2
      (SourceNormal affineSheetNSRSSkeleton x)
      (SourceTangent affineSheetNSRSSkeleton x)) '' (chart '' P.cell) =
      alignedCoordinateSubcell P := by
    rw [hident]
    ext p
    constructor
    · rintro ⟨w, ⟨p', hp', rfl⟩, rfl⟩
      change WithLp.ofLp (WithLp.toLp 2 p') ∈ alignedCoordinateSubcell P
      rw [WithLp.ofLp_toLp]
      exact hp'
    · intro hp
      refine ⟨WithLp.toLp 2 p, ⟨p, hp, rfl⟩, ?_⟩
      change WithLp.ofLp (WithLp.toLp 2 p) = p
      exact WithLp.ofLp_toLp 2 p
  rwa [heq] at hopen_image

/-- The cylinder's literal normal projection is open, hence Borel.  This uses
openness of the selected physical square and the actual partial-homeomorphism
chart; it does not appeal to measurability of arbitrary projections. -/
theorem isOpen_alignedNormalWindow
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    IsOpen (alignedNormalWindow P) := by
  have hopen := isOpenMap_fst (alignedCoordinateSubcell P)
    (isOpen_alignedCoordinateSubcell P)
  have heq : Prod.fst '' alignedCoordinateSubcell P = alignedNormalWindow P := by
    ext a
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.2, hp⟩
    · rintro ⟨t, ht⟩
      exact ⟨(a, t), ht, rfl⟩
  rwa [heq] at hopen

theorem measurableSet_alignedNormalWindow
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    MeasurableSet (alignedNormalWindow P) :=
  (isOpen_alignedNormalWindow P).measurableSet

/-- The literal projection window stays inside the normal projection of the
same certified selected-chart area ball. -/
theorem alignedNormalWindow_subset_boundingBall
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    alignedNormalWindow P ⊆ alignedNormalBoundingBall P := by
  let x : Plane := P.R.A.allocation.anchored.center 0
  let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
  let chart := euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward hf x
  let q0 := euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward hf x x
  intro a ha
  rcases ha with ⟨t, hat⟩
  have hident : chart '' P.cell =
      WithLp.toLp 2 '' alignedCoordinateSubcell P := by
    exact euclideanRankSelectedChart_image_eq_toLp_canonicalOwnedCoordinateSubcell
      affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      x P.cell
  have hcoord : WithLp.toLp 2 (a, t) ∈ chart '' P.cell := by
    rw [hident]
    exact ⟨(a, t), hat, rfl⟩
  have hball := P.window.chartImage_subset_areaBall hcoord
  change dist a (affineAlignedNormalCenter P) ≤
    (Classical.choice (exists_affineAnchoredCertifiedAreaWindow P.R.A 0)).radius
  have hbase : q0.fst = affineAlignedNormalCenter P := by
    rfl
  rw [← hbase]
  exact (WithLp.dist_fst_le (WithLp.toLp 2 (a, t)) q0).trans hball

/-- The intrinsic centred Gaussian envelope used to align the scalar coupled
envelope with the exact dependent normal subtype. -/
def affineAlignedNormalEnvelope
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    (a : SourceNormal affineSheetNSRSSkeleton
      (P.R.A.allocation.anchored.center 0 : Plane)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp
    (-(‖a - affineAlignedNormalCenter P‖ ^ 2 / 2)))

theorem measurable_affineAlignedNormalEnvelope
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    Measurable (affineAlignedNormalEnvelope P) := by
  unfold affineAlignedNormalEnvelope
  fun_prop

theorem affineAlignedNormalEnvelope_le_one
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    (a : SourceNormal affineSheetNSRSSkeleton
      (P.R.A.allocation.anchored.center 0 : Plane)) :
    affineAlignedNormalEnvelope P a ≤ 1 := by
  unfold affineAlignedNormalEnvelope
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  have hsq : 0 ≤ ‖a - affineAlignedNormalCenter P‖ ^ 2 := sq_nonneg _
  linarith

/-- A finite constant for the exact intrinsic normal envelope on the exact
cylinder projection window. -/
def alignedNormalIntegralConstant
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) : ℝ≥0∞ :=
  volume (alignedNormalBoundingBall P)

theorem alignedNormalIntegralConstant_lt_top
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    alignedNormalIntegralConstant P < ∞ := by
  unfold alignedNormalIntegralConstant alignedNormalBoundingBall
  exact measure_closedBall_lt_top

/-- The exact normal envelope already selected by the coupled-envelope
middleware has finite integral on the exact projected cylinder window. -/
theorem lintegral_affineAlignedNormalEnvelope_alignedNormalWindow_le
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    (∫⁻ a in alignedNormalWindow P,
      affineAlignedNormalEnvelope P a ∂volume) ≤
        alignedNormalIntegralConstant P := by
  calc
    (∫⁻ a in alignedNormalWindow P,
      affineAlignedNormalEnvelope P a ∂volume) ≤
        ∫⁻ _a in alignedNormalWindow P, (1 : ℝ≥0∞) ∂volume := by
      apply setLIntegral_mono measurable_const
      intro a _ha
      exact affineAlignedNormalEnvelope_le_one P a
    _ = volume (alignedNormalWindow P) := by simp
    _ ≤ volume (alignedNormalBoundingBall P) := by
      exact measure_mono (alignedNormalWindow_subset_boundingBall P)
    _ = alignedNormalIntegralConstant P := rfl

/-- Any constant rescaling of the same intrinsic envelope inherits the same
literal-window bound.  This is the typed handoff used by the downstream
coupled-envelope module for its reciprocal base-scale factor. -/
theorem lintegral_const_mul_affineAlignedNormalEnvelope_alignedNormalWindow_le
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) (c : ℝ≥0∞) :
    (∫⁻ a in alignedNormalWindow P,
      c * affineAlignedNormalEnvelope P a ∂volume) ≤
        c * alignedNormalIntegralConstant P := by
  rw [lintegral_const_mul c (measurable_affineAlignedNormalEnvelope P)]
  exact mul_le_mul_right
    (lintegral_affineAlignedNormalEnvelope_alignedNormalWindow_le P) c

end
end VPSP.G2_2AffineAlignedNormalWindowIntegral20260924

#print axioms VPSP.G2_2AffineAlignedNormalWindowIntegral20260924.measurableSet_alignedNormalWindow
#print axioms VPSP.G2_2AffineAlignedNormalWindowIntegral20260924.alignedNormalWindow_subset_boundingBall
#print axioms VPSP.G2_2AffineAlignedNormalWindowIntegral20260924.measurable_affineAlignedNormalEnvelope
#print axioms VPSP.G2_2AffineAlignedNormalWindowIntegral20260924.alignedNormalIntegralConstant_lt_top
#print axioms VPSP.G2_2AffineAlignedNormalWindowIntegral20260924.lintegral_affineAlignedNormalEnvelope_alignedNormalWindow_le
#print axioms VPSP.G2_2AffineAlignedNormalWindowIntegral20260924.lintegral_const_mul_affineAlignedNormalEnvelope_alignedNormalWindow_le
