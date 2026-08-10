import Research.NoiseSelectedRectification.P2NSRSFixedLevelSlice

/-!
# Fixed-level Hausdorff mass bounds before the nonlinear area identity

Mathlib does not currently expose the nonlinear fixed-level Euclidean area
formula required for the exact NSR-S `dH / J` density.  It does, however,
provide the Lipschitz Hausdorff-image inequality.  This file transfers that
inequality to the project's *Euclidean-normalized* Hausdorff convention for
the actual inverse tangent slice.

The result is deliberately one-sided.  It certifies finite local Hausdorff
mass and the correct normalization for later tightness/dominance work; it is
not a surrogate coarea theorem and does not identify an area density.
-/

namespace VPSP.P2NSRSFixedLevelHausdorffBounds

open Filter MeasureTheory Module Set Topology
open scoped ENNReal MeasureTheory NNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSFixedLevelSlice

noncomputable section

/-- A Lipschitz restriction of the actual fixed-level inverse slice controls
the Euclidean Hausdorff mass of its image by the corresponding intrinsic
tangent-space volume.  The proof first invokes Mathlib's raw Hausdorff
inequality and then carries its scalar normalization through explicitly, so
the statement cannot silently change the project's Hausdorff convention. -/
theorem euclideanHausdorffMeasure_inverseTangentSlice_image_le_of_lipschitz
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (K : ℝ≥0)
    (cell : Set (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
    (hlip : LipschitzOnWith K (inverseTangentSlice data hclean x) cell) :
    Measure.euclideanHausdorffMeasure
        (finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
        ((inverseTangentSlice data hclean x) '' cell) ≤
      (K : ℝ≥0∞) ^
          (finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker : ℝ) *
        Measure.euclideanHausdorffMeasure
          (finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) cell := by
  let tangent := (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
  let n := finrank ℝ tangent
  have hraw := hlip.hausdorffMeasure_image_le (d := (n : ℝ)) (by positivity)
  change Measure.euclideanHausdorffMeasure n ((inverseTangentSlice data hclean x) '' cell) ≤
    (K : ℝ≥0∞) ^ (n : ℝ) * Measure.euclideanHausdorffMeasure n cell
  rw [Measure.euclideanHausdorffMeasure_def, Measure.euclideanHausdorffMeasure_def]
  simp only [Measure.smul_apply]
  calc
    Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin n))) μH[(n : ℝ)] *
        μH[(n : ℝ)] ((inverseTangentSlice data hclean x) '' cell) ≤
      Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin n))) μH[(n : ℝ)] *
        ((K : ℝ≥0∞) ^ (n : ℝ) * μH[(n : ℝ)] cell) := by
          gcongr
    _ = (K : ℝ≥0∞) ^ (n : ℝ) *
        (Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin n))) μH[(n : ℝ)] *
          μH[(n : ℝ)] cell) := by ac_rfl

end

end VPSP.P2NSRSFixedLevelHausdorffBounds

#print axioms VPSP.P2NSRSFixedLevelHausdorffBounds.euclideanHausdorffMeasure_inverseTangentSlice_image_le_of_lipschitz
