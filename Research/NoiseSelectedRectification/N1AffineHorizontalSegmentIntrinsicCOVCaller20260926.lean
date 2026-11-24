import Research.NoiseSelectedRectification.N1AffineIntrinsicH1VsAmbientVolumeObstruction20260926

/-!
# Affine horizontal segment: intrinsic `H¹` COV caller

This atom packages the one-dimensional affine slice as an honest positive
Hausdorff-measure instance.  The resulting restricted pushforward is exact;
it is deliberately only a caller for a later physical/coarea transport
theorem and does not identify ambient corrected volume with intrinsic `H¹`.
-/
namespace VPSP.N1AffineHorizontalSegmentIntrinsicCOVCaller20260926

open Set MeasureTheory
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1AffineHorizontalGaussianTransport20260924
open VPSP.N1AffineJointImageTangentBaseProducer20260924
open VPSP.N1AffineIntrinsicH1VsAmbientVolumeObstruction20260926

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

theorem map_restrict_horizontalSegment
    {a b : ℝ} :
    Measure.map affineSheetHorizontalParam (volume.restrict (Set.Icc a b)) =
      (Measure.euclideanHausdorffMeasure (1 : ℕ) : Measure Plane).restrict
        (horizontalSegment a b) := by
  apply Measure.ext
  intro S hS
  have hpre : affineSheetHorizontalParam ⁻¹' horizontalSegment a b = Set.Icc a b :=
    horizontalSegment_preimage_eq_Icc a b
  have hmap := Measure.map_apply_of_aemeasurable
    (μ := volume.restrict (Set.Icc a b))
    affineSheetHorizontalParam_isometry.continuous.measurable.aemeasurable hS
  have hpreS : MeasurableSet (affineSheetHorizontalParam ⁻¹' S) :=
    affineSheetHorizontalParam_isometry.continuous.measurable hS
  rw [hmap, Measure.restrict_apply hpreS, Measure.restrict_apply hS]
  have hSI : MeasurableSet (S ∩ horizontalSegment a b) :=
    hS.inter (measurableSet_horizontalSegment a b)
  have hSZ : S ∩ horizontalSegment a b ⊆ affineSheetNSRSSkeleton.zeroFibre := by
    intro x hx
    exact horizontalSegment_subset_zeroFibre a b hx.2
  have hH := volume_horizontalParam_preimage_eq_H1 (S ∩ horizontalSegment a b) hSI hSZ
  have hset : affineSheetHorizontalParam ⁻¹' S ∩ Set.Icc a b =
      affineSheetHorizontalParam ⁻¹' (S ∩ horizontalSegment a b) := by
    rw [← hpre, ← Set.preimage_inter]
  rw [hset, hH]

theorem intrinsic_h1_segment_pos
    {a b : ℝ} (hab : a < b) :
    0 < Measure.euclideanHausdorffMeasure (1 : ℕ) (horizontalSegment a b) :=
  horizontalSegment_h1_pos hab

theorem intrinsic_h1_segment_caller
    {a b : ℝ} (hab : a < b) :
    ∃ μ : Measure ℝ, Measure.map affineSheetHorizontalParam μ =
      (Measure.euclideanHausdorffMeasure (1 : ℕ) : Measure Plane).restrict
        (horizontalSegment a b) ∧ 0 < μ Set.univ := by
  refine ⟨volume.restrict (Set.Icc a b), map_restrict_horizontalSegment, ?_⟩
  rw [Measure.restrict_apply MeasurableSet.univ]
  simpa using (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))

end
end VPSP.N1AffineHorizontalSegmentIntrinsicCOVCaller20260926

#print axioms VPSP.N1AffineHorizontalSegmentIntrinsicCOVCaller20260926.map_restrict_horizontalSegment
#print axioms VPSP.N1AffineHorizontalSegmentIntrinsicCOVCaller20260926.intrinsic_h1_segment_caller
