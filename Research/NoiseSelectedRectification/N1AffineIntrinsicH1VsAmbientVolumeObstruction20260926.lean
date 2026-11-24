import Research.NoiseSelectedRectification.N1AffineRestrictedZeroFibreCOVObstruction20260926
import Research.NoiseSelectedRectification.N1AffineJointImageTangentBaseProducer20260924

/-!
# Intrinsic H¹ versus ambient corrected-volume obstruction

The literal affine horizontal fibre contains finite segments with strictly
positive intrinsic Euclidean `H¹` mass.  The corrected live cell measure is an
ambient two-dimensional volume-with-density measure and vanishes on the same
fibre.  Thus an ambient COV identity cannot be used as a replacement for the
intrinsic H¹ identity, even on a compact positive-mass fibre piece.
-/
namespace VPSP.N1AffineIntrinsicH1VsAmbientVolumeObstruction20260926

open Set MeasureTheory
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1AffineHorizontalGaussianTransport20260924
open VPSP.N1AffineJointImageTangentBaseProducer20260924
open VPSP.N1AffineRelativeBallZeroFibreMeasureObstruction20260926
open VPSP.N1AffineRestrictedZeroFibreCOVObstruction20260926
open VPSP.N1AffineAllChildLiveMeasureCOV20260924
open VPSP.P2NSRSGaussianPriorCompatibility

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

def horizontalSegment (a b : ℝ) : Set Plane :=
  affineSheetHorizontalParam '' Set.Icc a b

theorem measurableSet_horizontalSegment (a b : ℝ) :
    MeasurableSet (horizontalSegment a b) := by
  apply (isCompact_Icc.image affineSheetHorizontalParam_isometry.continuous).measurableSet

theorem horizontalSegment_subset_zeroFibre (a b : ℝ) :
    horizontalSegment a b ⊆ affineSheetNSRSSkeleton.zeroFibre := by
  intro x hx
  rcases hx with ⟨s, hs, rfl⟩
  rw [← range_affineSheetHorizontalParam_eq_zeroFibre]
  exact ⟨s, rfl⟩

theorem horizontalSegment_preimage_eq_Icc (a b : ℝ) :
    affineSheetHorizontalParam ⁻¹' horizontalSegment a b = Set.Icc a b := by
  unfold horizontalSegment
  exact Set.preimage_image_eq _ affineSheetHorizontalParam_isometry.injective

theorem horizontalSegment_h1_eq_interval_volume (a b : ℝ) :
    Measure.euclideanHausdorffMeasure (1 : ℕ) (horizontalSegment a b) =
      volume (Set.Icc a b) := by
  have h := volume_horizontalParam_preimage_eq_H1 (horizontalSegment a b)
    (measurableSet_horizontalSegment a b)
    (horizontalSegment_subset_zeroFibre a b)
  rw [horizontalSegment_preimage_eq_Icc] at h
  exact h.symm

theorem horizontalSegment_h1_pos {a b : ℝ} (hab : a < b) :
    0 < Measure.euclideanHausdorffMeasure (1 : ℕ) (horizontalSegment a b) := by
  rw [horizontalSegment_h1_eq_interval_volume]
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

/-- The same positive-H¹ segment is invisible to every corrected ambient cell
measure.  This is the precise finite-piece obstruction to identifying the two
measure interfaces. -/
theorem correctedExplicitCellMeasure_horizontalSegment_zero
    {q : ℕ} (P : AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (a b : ℝ) :
    P.correctedExplicitCellMeasure prior epsilon
      (horizontalSegment a b) = 0 := by
  exact Measure.mono_null (horizontalSegment_subset_zeroFibre a b)
    (correctedExplicitCellMeasure_zeroFibre P prior epsilon)

/-- For a nondegenerate compact fibre segment, intrinsic H¹ is positive while
ambient corrected volume is zero.  No equality of these two measures can hold
on the fibre without an additional dimensional/coarea transport theorem. -/
theorem positive_intrinsic_h1_zero_corrected_volume
    {q : ℕ} (P : AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) {a b : ℝ} (hab : a < b) :
    0 < Measure.euclideanHausdorffMeasure (1 : ℕ) (horizontalSegment a b) ∧
      P.correctedExplicitCellMeasure prior epsilon
        (horizontalSegment a b) = 0 := by
  exact ⟨horizontalSegment_h1_pos hab,
    correctedExplicitCellMeasure_horizontalSegment_zero P prior epsilon a b⟩

/-- No corrected ambient cell measure can equal intrinsic H¹ as a measure on
`Plane`: evaluation on any nondegenerate horizontal segment contradicts the
previous two conclusions. -/
theorem no_correctedExplicitCellMeasure_eq_intrinsicH1
    {q : ℕ} (P : AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) {a b : ℝ} (hab : a < b)
    (hEq : P.correctedExplicitCellMeasure prior epsilon =
      Measure.euclideanHausdorffMeasure (1 : ℕ)) : False := by
  have hmass : (0 : ENNReal) =
      Measure.euclideanHausdorffMeasure (1 : ℕ) (horizontalSegment a b) := by
    calc
      0 = P.correctedExplicitCellMeasure prior epsilon
          (horizontalSegment a b) :=
        (correctedExplicitCellMeasure_horizontalSegment_zero P prior epsilon a b).symm
      _ = Measure.euclideanHausdorffMeasure (1 : ℕ) (horizontalSegment a b) := by
        rw [hEq]
  exact (ne_of_gt (horizontalSegment_h1_pos hab)) hmass.symm

end
end VPSP.N1AffineIntrinsicH1VsAmbientVolumeObstruction20260926

#print axioms VPSP.N1AffineIntrinsicH1VsAmbientVolumeObstruction20260926.horizontalSegment_h1_pos
#print axioms VPSP.N1AffineIntrinsicH1VsAmbientVolumeObstruction20260926.positive_intrinsic_h1_zero_corrected_volume
#print axioms VPSP.N1AffineIntrinsicH1VsAmbientVolumeObstruction20260926.no_correctedExplicitCellMeasure_eq_intrinsicH1
