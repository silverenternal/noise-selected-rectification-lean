import Research.NoiseSelectedRectification.R7NormalizedFiniteWindowTransport20260923
import Research.NoiseSelectedRectification.R7DiagonalDoubleExhaustion20260923
import Research.NoiseSelectedRectification.R7NormalizedTaggedMeasureExhaustion20260923

namespace VPSP.R7FullPosteriorCoordinateBridge20260923
open MeasureTheory Set
open VPSP.R7NormalizedFiniteWindowTransport20260923
open VPSP.R7PhysicalSourceBindBridge20260923
open VPSP.R7DiagonalDoubleExhaustion20260923
open VPSP.R7TaggedMeasureExhaustion20260923
open VPSP.R7NormalizedTaggedMeasureExhaustion20260923
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7SkewBindConditionalTransport20260923
open VPSP.R7PhysicalRawSquareBranchInterchange20260923
open VPSP.R7TargetBindDensityBridge20260923
open VPSP.R7FiniteJointWeightedTaggedSquareTransport20260923
noncomputable section

/-- The explicit normalized full tagged target measure. -/
noncomputable def r7NormalizedFullTaggedTargetMeasure (L beta : ℝ) :
    Measure ((ℝ × ℝ) × ℝ) :=
  r7PhysicalNormalizerInv L beta • r7FullTaggedTargetMeasure L beta

/-- This full-target definition agrees with the previous fixed-window target
specialized to `J = univ`. -/
theorem r7NormalizedFullTaggedTargetMeasure_eq_fixedWindowUniv
    (L beta : ℝ) :
    r7NormalizedFullTaggedTargetMeasure L beta =
      r7NormalizedTaggedTargetMeasure L beta Set.univ := by
  rfl

/-- Exact full posterior tagged-coordinate law. -/
theorem map_squareSignJointMap_map_r7NormalSkew_posterior_eq_normalizedFullTaggedTarget
    (L beta : ℝ) :
    Measure.map squareSignJointMap
      (Measure.map (r7NormalSkewMap L beta) (scalarPhysicalPosteriorMeasure L beta)) =
      r7NormalizedFullTaggedTargetMeasure L beta := by
  have h := map_r7Normalized_normalWindow_eq_normalizerInv_smul_targetDensity
    L beta Set.univ MeasurableSet.univ
  have h' : Measure.map (r7NormalSkewMap L beta) (scalarPhysicalPosteriorMeasure L beta) =
      r7PhysicalNormalizerInv L beta •
        ((volume.prod volume).withDensity (r7TargetJointDensity L beta Set.univ)) := by
    simpa only [show r7SourceNormalWindow L beta Set.univ = Set.univ by
      simp [r7SourceNormalWindow], Measure.restrict_univ] using h
  rw [h', Measure.map_smul]
  rfl

/-- The explicit normalized full tagged target is a probability measure. -/
theorem r7NormalizedFullTaggedTargetMeasure_univ
    (L beta : ℝ) :
    r7NormalizedFullTaggedTargetMeasure L beta Set.univ = 1 := by
  rw [← map_squareSignJointMap_map_r7NormalSkew_posterior_eq_normalizedFullTaggedTarget L beta]
  rw [Measure.map_apply measurable_squareSignJointMap MeasurableSet.univ]
  simp only [Set.preimage_univ]
  rw [Measure.map_apply (measurable_r7NormalSkewMap L beta) MeasurableSet.univ]
  simp only [Set.preimage_univ]
  exact scalarPhysicalPosteriorMeasure_univ L beta
end
end VPSP.R7FullPosteriorCoordinateBridge20260923
#print axioms VPSP.R7FullPosteriorCoordinateBridge20260923.r7NormalizedFullTaggedTargetMeasure_eq_fixedWindowUniv
#print axioms VPSP.R7FullPosteriorCoordinateBridge20260923.map_squareSignJointMap_map_r7NormalSkew_posterior_eq_normalizedFullTaggedTarget
#print axioms VPSP.R7FullPosteriorCoordinateBridge20260923.r7NormalizedFullTaggedTargetMeasure_univ
