import Research.NoiseSelectedRectification.N1AffineHorizontalSegmentIntrinsicCOVCaller20260926

/-!
# Affine horizontal segment: observable and integrability transport

This is the finite-segment strengthening of the intrinsic `H¹` caller.  It
transports arbitrary Bochner observables through the exact restricted map,
and separately transports integrability.  The result remains an affine,
one-dimensional caller: it does not identify ambient corrected volume with
Hausdorff measure and does not assert a nonlinear coarea theorem.
-/
namespace VPSP.N1AffineHorizontalSegmentObservableTransport20260926

open Set MeasureTheory
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1AffineHorizontalGaussianTransport20260924
open VPSP.N1AffineIntrinsicH1VsAmbientVolumeObstruction20260926
open VPSP.N1AffineHorizontalSegmentIntrinsicCOVCaller20260926

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- Bochner observables on an affine horizontal segment can be pulled back to
its interval parameter exactly. -/
theorem integral_restrict_horizontalSegment
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a b : ℝ} (hab : a ≤ b) (f : Plane → G)
    (hf : AEStronglyMeasurable f
      ((Measure.euclideanHausdorffMeasure (1 : ℕ) : Measure Plane).restrict
        (horizontalSegment a b))) :
    (∫ x, f x ∂((Measure.euclideanHausdorffMeasure (1 : ℕ) : Measure Plane).restrict
      (horizontalSegment a b))) =
      ∫ t in Set.Icc a b, f (affineSheetHorizontalParam t) := by
  have hmap := map_restrict_horizontalSegment (a := a) (b := b)
  have hfmap : AEStronglyMeasurable f
      (Measure.map affineSheetHorizontalParam (volume.restrict (Set.Icc a b))) := by
    rw [hmap]
    exact hf
  rw [← hmap]
  exact MeasureTheory.integral_map
    affineSheetHorizontalParam_isometry.continuous.measurable.aemeasurable hfmap

/-- Integrability is equivalent before and after the affine restricted map,
provided the observable is strongly measurable on the target measure. -/
theorem integrable_restrict_horizontalSegment_iff
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a b : ℝ} (hab : a ≤ b) (f : Plane → G)
    (hf : AEStronglyMeasurable f
      ((Measure.euclideanHausdorffMeasure (1 : ℕ) : Measure Plane).restrict
        (horizontalSegment a b))) :
    Integrable f
        ((Measure.euclideanHausdorffMeasure (1 : ℕ) : Measure Plane).restrict
          (horizontalSegment a b)) ↔
      Integrable (fun t => f (affineSheetHorizontalParam t))
        (volume.restrict (Set.Icc a b)) := by
  have hmap := map_restrict_horizontalSegment (a := a) (b := b)
  have hfmap : AEStronglyMeasurable f
      (Measure.map affineSheetHorizontalParam (volume.restrict (Set.Icc a b))) := by
    rw [hmap]
    exact hf
  rw [← hmap]
  exact MeasureTheory.integrable_map_measure hfmap
    affineSheetHorizontalParam_isometry.continuous.measurable.aemeasurable

end
end VPSP.N1AffineHorizontalSegmentObservableTransport20260926

#print axioms VPSP.N1AffineHorizontalSegmentObservableTransport20260926.integral_restrict_horizontalSegment
#print axioms VPSP.N1AffineHorizontalSegmentObservableTransport20260926.integrable_restrict_horizontalSegment_iff
