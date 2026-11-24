import Research.NoiseSelectedRectification.R7FullPosteriorCoordinateBridge20260923

/-!
# R7 tagged manuscript-coordinate common reference

The square/sign target is singular with respect to ambient Lebesgue measure on
its real-valued sign coordinate.  This module uses the correct pushed-forward
reference and gives the normalized full tagged posterior an explicit density
thereon.
-/
namespace VPSP.R7TaggedTargetCommonReference20260923
open MeasureTheory Set
open scoped ENNReal
open VPSP.R7FiniteJointWeightedTaggedSquareTransport20260923
open VPSP.R7TargetBindDensityBridge20260923
open VPSP.R7DiagonalDoubleExhaustion20260923
open VPSP.R7TargetSquareAnnulusExhaustion20260923
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7SkewBindConditionalTransport20260923
open VPSP.R7PhysicalRawSquareBranchInterchange20260923
open VPSP.R7FiniteWeightedSquareTransport20260923
open VPSP.R7FullPosteriorCoordinateBridge20260923
open VPSP.R7NormalizedFiniteWindowTransport20260923
noncomputable section

def r7TaggedTargetReference : Measure ((ℝ × ℝ) × ℝ) :=
  Measure.map squareSignJointMap (volume.prod volume)

def r7TaggedTargetDensity (L beta : ℝ) (a : (ℝ × ℝ) × ℝ) : ENNReal :=
  r7TargetJointSquareDensity L beta Set.univ a.1.1 a.2

lemma measurable_r7TaggedTargetDensity (L beta : ℝ) :
    Measurable (r7TaggedTargetDensity L beta) := by
  unfold r7TaggedTargetDensity
  exact (measurable_r7TargetJointSquareDensity L beta Set.univ MeasurableSet.univ).comp
    (measurable_fst.comp measurable_fst |>.prodMk measurable_snd)

/-- Exact raw tagged target density on its natural pushed-forward reference. -/
theorem r7FullTaggedTargetMeasure_eq_withDensity_taggedReference (L beta : ℝ) :
    r7FullTaggedTargetMeasure L beta =
      r7TaggedTargetReference.withDensity (r7TaggedTargetDensity L beta) := by
  unfold r7FullTaggedTargetMeasure r7FullTargetMeasure r7TargetJointMeasure
    r7TaggedTargetReference
  have h := map_withDensity_comp (volume.prod volume) squareSignJointMap
    (r7TaggedTargetDensity L beta) measurable_squareSignJointMap
    (measurable_r7TaggedTargetDensity L beta)
  calc
    Measure.map squareSignJointMap
        ((volume.prod volume).withDensity (r7TargetJointDensity L beta Set.univ)) =
      Measure.map squareSignJointMap
        ((volume.prod volume).withDensity
          (fun z => r7TaggedTargetDensity L beta (squareSignJointMap z))) := by
        congr 2
    _ = _ := h

/-- The actual full physical posterior pushed through normal skew and tagged
square/sign coordinates is a density on the natural tagged reference. -/
theorem map_squareSignJointMap_map_r7NormalSkew_posterior_eq_withDensity_taggedReference
    (L beta : ℝ) :
    Measure.map squareSignJointMap
      (Measure.map (r7NormalSkewMap L beta) (scalarPhysicalPosteriorMeasure L beta)) =
      r7TaggedTargetReference.withDensity
        (r7PhysicalNormalizerInv L beta • r7TaggedTargetDensity L beta) := by
  rw [map_squareSignJointMap_map_r7NormalSkew_posterior_eq_normalizedFullTaggedTarget,
    r7NormalizedFullTaggedTargetMeasure,
    r7FullTaggedTargetMeasure_eq_withDensity_taggedReference]
  rw [← MeasureTheory.withDensity_smul _ (measurable_r7TaggedTargetDensity L beta)]

end
end VPSP.R7TaggedTargetCommonReference20260923
#print axioms VPSP.R7TaggedTargetCommonReference20260923.r7FullTaggedTargetMeasure_eq_withDensity_taggedReference
#print axioms VPSP.R7TaggedTargetCommonReference20260923.map_squareSignJointMap_map_r7NormalSkew_posterior_eq_withDensity_taggedReference
