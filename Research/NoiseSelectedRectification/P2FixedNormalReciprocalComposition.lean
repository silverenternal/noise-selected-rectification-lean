import Research.NoiseSelectedRectification.P2NSRSFixedNormalGram
namespace VPSP.P2FixedNormalReciprocalComposition
open Topology
open VPSP.P2NSRSFixedNormalGram
open VPSP.P1RectangularNormalGram
noncomputable section

/-- Existing fixed-normal Gram continuity and positivity compose to a genuine
continuous reciprocal field. -/
theorem continuous_fixedNormalGramFactor_reciprocal
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    ∃ r > 0, ContinuousOn (fun z => (fixedNormalGramFactor f x z)⁻¹)
      (Metric.ball x r) := by
  obtain ⟨r, hr, hpos⟩ := exists_pos_radius_fixedNormalGramFactor_pos_on_ball f hf x
  refine ⟨r, hr, ?_⟩
  apply ContinuousOn.inv₀ (continuous_fixedNormalGramFactor f hf x).continuousOn
  intro z hz
  exact ne_of_gt (hpos z hz)

end
end VPSP.P2FixedNormalReciprocalComposition
#print axioms VPSP.P2FixedNormalReciprocalComposition.continuous_fixedNormalGramFactor_reciprocal
