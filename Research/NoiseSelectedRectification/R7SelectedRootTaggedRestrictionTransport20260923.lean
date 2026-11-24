import Research.NoiseSelectedRectification.R7SelectedRootTaggedHeadPreimage20260923
import Research.NoiseSelectedRectification.R7SelectedRootConditionalCandidateTV20260923

/-!
# R7 selected-head restriction transport to tagged coordinates
-/
namespace VPSP.R7SelectedRootTaggedRestrictionTransport20260923

open MeasureTheory Set ProbabilityTheory
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7PhysicalRawSquareBranchInterchange20260923
open VPSP.R7FiniteJointWeightedTaggedSquareTransport20260923
open VPSP.R7FullPosteriorCoordinateBridge20260923
open VPSP.R7SelectedRootPhysicalHeadCandidate20260923
open VPSP.R7SelectedRootTaggedHeadPreimage20260923
open VPSP.R7SelectedRootConditionalCandidateTV20260923
noncomputable section

abbrev r7PhysicalToTaggedMap (L beta : ℝ) : (ℝ × ℝ) → ((ℝ × ℝ) × ℝ) :=
  squareSignJointMap ∘ r7NormalSkewMap L beta

lemma measurable_r7PhysicalToTaggedMap (L beta : ℝ) :
    Measurable (r7PhysicalToTaggedMap L beta) :=
  measurable_squareSignJointMap.comp (measurable_r7NormalSkewMap L beta)

/-- Pushing the full physical posterior through normal skew then tagged
square/sign and restricting to the tagged selected head is exactly the
pushforward of the literal physical selected-head restriction. -/
theorem restrict_map_r7PhysicalToTagged_posterior_selectedHead
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    (Measure.map (r7PhysicalToTaggedMap L beta)
      (scalarPhysicalPosteriorMeasure L beta)).restrict
        (r7TaggedSelectedRootHead T n) =
      Measure.map (r7PhysicalToTaggedMap L beta)
        ((scalarPhysicalPosteriorMeasure L beta).restrict
          (r7SelectedRootPhysicalHead T n)) := by
  rw [Measure.restrict_map (measurable_r7PhysicalToTaggedMap L beta)
    (measurableSet_r7TaggedSelectedRootHead T n)]
  rw [preimage_r7TaggedSelectedRootHead_squareSignJoint_r7NormalSkew]

/-- The unrestricted one-step physical-to-tagged map agrees with the already
registered two-map full posterior coordinate law. -/
theorem map_r7PhysicalToTagged_posterior_eq_normalizedFullTaggedTarget
    (L beta : ℝ) :
    Measure.map (r7PhysicalToTaggedMap L beta)
      (scalarPhysicalPosteriorMeasure L beta) =
      r7NormalizedFullTaggedTargetMeasure L beta := by
  unfold r7PhysicalToTaggedMap
  rw [← Measure.map_map measurable_squareSignJointMap (measurable_r7NormalSkewMap L beta)]
  exact map_squareSignJointMap_map_r7NormalSkew_posterior_eq_normalizedFullTaggedTarget L beta

/-- In target notation, the physical selected-head restriction transports to
the corresponding restriction of the full tagged posterior. -/
theorem map_restrict_r7PhysicalPosterior_selectedHead_eq_restrict_normalizedFullTaggedTarget
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    Measure.map (r7PhysicalToTaggedMap L beta)
      ((scalarPhysicalPosteriorMeasure L beta).restrict
        (r7SelectedRootPhysicalHead T n)) =
      (r7NormalizedFullTaggedTargetMeasure L beta).restrict
        (r7TaggedSelectedRootHead T n) := by
  rw [← restrict_map_r7PhysicalToTagged_posterior_selectedHead]
  rw [map_r7PhysicalToTagged_posterior_eq_normalizedFullTaggedTarget]

/-- Conditioning commutes with this physical-to-tagged pushforward because
its literal selected-head preimage is exactly the tagged selected head. -/
theorem map_cond_r7PhysicalPosterior_selectedHead_eq_cond_normalizedFullTaggedTarget
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    Measure.map (r7PhysicalToTaggedMap L beta)
      ((scalarPhysicalPosteriorMeasure L beta)[|r7SelectedRootPhysicalHead T n]) =
      (r7NormalizedFullTaggedTargetMeasure L beta)[|r7TaggedSelectedRootHead T n] := by
  let μ := scalarPhysicalPosteriorMeasure L beta
  let F := r7PhysicalToTaggedMap L beta
  let H := r7SelectedRootPhysicalHead T n
  let K := r7TaggedSelectedRootHead T n
  have hmass : Measure.map F μ K = μ H := by
    rw [Measure.map_apply (measurable_r7PhysicalToTaggedMap L beta)
      (measurableSet_r7TaggedSelectedRootHead T n)]
    exact congrArg μ
      (preimage_r7TaggedSelectedRootHead_squareSignJoint_r7NormalSkew L beta T n)
  have hrestrict : (Measure.map F μ).restrict K = Measure.map F (μ.restrict H) := by
    exact restrict_map_r7PhysicalToTagged_posterior_selectedHead L beta T n
  rw [← map_r7PhysicalToTagged_posterior_eq_normalizedFullTaggedTarget L beta]
  unfold ProbabilityTheory.cond
  rw [Measure.map_smul, hmass, ← hrestrict]

/-- At positive raw selected-head mass, the actual candidate pushforward is
literally the full tagged posterior conditioned on the tagged selected head. -/
theorem map_r7SelectedRootPhysicalCandidate_eq_cond_normalizedFullTaggedTarget
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (hmass : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n) :
    Measure.map (r7PhysicalToTaggedMap L beta)
      (r7SelectedRootPhysicalCandidateMeasure L beta T n) =
      (r7NormalizedFullTaggedTargetMeasure L beta)[|r7TaggedSelectedRootHead T n] := by
  rw [r7SelectedRootPhysicalCandidateMeasure_eq_scalarPhysicalPosterior_cond L beta T n hmass]
  exact map_cond_r7PhysicalPosterior_selectedHead_eq_cond_normalizedFullTaggedTarget L beta T n

end
end VPSP.R7SelectedRootTaggedRestrictionTransport20260923

#print axioms VPSP.R7SelectedRootTaggedRestrictionTransport20260923.restrict_map_r7PhysicalToTagged_posterior_selectedHead
#print axioms VPSP.R7SelectedRootTaggedRestrictionTransport20260923.map_r7PhysicalToTagged_posterior_eq_normalizedFullTaggedTarget
#print axioms VPSP.R7SelectedRootTaggedRestrictionTransport20260923.map_restrict_r7PhysicalPosterior_selectedHead_eq_restrict_normalizedFullTaggedTarget
#print axioms VPSP.R7SelectedRootTaggedRestrictionTransport20260923.map_cond_r7PhysicalPosterior_selectedHead_eq_cond_normalizedFullTaggedTarget
#print axioms VPSP.R7SelectedRootTaggedRestrictionTransport20260923.map_r7SelectedRootPhysicalCandidate_eq_cond_normalizedFullTaggedTarget
