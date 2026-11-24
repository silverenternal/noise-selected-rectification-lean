import Research.NoiseSelectedRectification.R7SelectedRootTaggedRestrictionTransport20260923
import Research.NoiseSelectedRectification.R7TaggedTargetCommonReference20260923
namespace VPSP.R7SelectedRootTaggedCandidateDensity20260923
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
open VPSP.R7TaggedTargetCommonReference20260923 VPSP.R7SelectedRootTaggedRestrictionTransport20260923 VPSP.R7SelectedRootTaggedHeadPreimage20260923 VPSP.R7SelectedRootPhysicalHeadCandidate20260923 VPSP.R7NormalizedFiniteWindowTransport20260923 VPSP.R7FullPosteriorCoordinateBridge20260923
noncomputable section
def D (L beta:ℝ) : ((ℝ×ℝ)×ℝ)→ENNReal := r7PhysicalNormalizerInv L beta • r7TaggedTargetDensity L beta
def Q (L beta:ℝ)(T:ℕ→ℝ)(n:ℕ) : ((ℝ×ℝ)×ℝ)→ENNReal := (r7NormalizedFullTaggedTargetMeasure L beta (r7TaggedSelectedRootHead T n))⁻¹ • (r7TaggedSelectedRootHead T n).indicator (D L beta)
lemma measD (L beta:ℝ): Measurable (D L beta) := by
 unfold D
 exact (measurable_r7TaggedTargetDensity L beta).const_smul (r7PhysicalNormalizerInv L beta)
theorem full (L beta:ℝ): r7NormalizedFullTaggedTargetMeasure L beta = r7TaggedTargetReference.withDensity (D L beta) := by
 rw [r7NormalizedFullTaggedTargetMeasure,r7FullTaggedTargetMeasure_eq_withDensity_taggedReference]
 change r7PhysicalNormalizerInv L beta • r7TaggedTargetReference.withDensity (r7TaggedTargetDensity L beta) = r7TaggedTargetReference.withDensity (r7PhysicalNormalizerInv L beta • r7TaggedTargetDensity L beta)
 rw [← MeasureTheory.withDensity_smul (r7PhysicalNormalizerInv L beta) (measurable_r7TaggedTargetDensity L beta)]
theorem cand (L beta:ℝ)(T:ℕ→ℝ)(n:ℕ)(h:0<r7SelectedRootPhysicalRawHeadMass L beta T n): Measure.map (r7PhysicalToTaggedMap L beta) (r7SelectedRootPhysicalCandidateMeasure L beta T n)=r7TaggedTargetReference.withDensity (Q L beta T n) := by
 rw [map_r7SelectedRootPhysicalCandidate_eq_cond_normalizedFullTaggedTarget L beta T n h]
 unfold ProbabilityTheory.cond
 rw [full]
 rw [restrict_withDensity (measurableSet_r7TaggedSelectedRootHead T n),← withDensity_indicator (measurableSet_r7TaggedSelectedRootHead T n)]
 rw [← MeasureTheory.withDensity_smul ((r7TaggedTargetReference.withDensity (D L beta)) (r7TaggedSelectedRootHead T n))⁻¹ ((measD L beta).indicator (measurableSet_r7TaggedSelectedRootHead T n))]
 unfold Q
 rw [full]
#print axioms VPSP.R7SelectedRootTaggedCandidateDensity20260923.full
#print axioms VPSP.R7SelectedRootTaggedCandidateDensity20260923.cand
