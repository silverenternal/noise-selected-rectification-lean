import Research.NoiseSelectedRectification.G2_3CountableDisjointFullBLConvergence20260919

/-!
# G2-3 sequence-to-parameter bounded-Lipschitz bridge

A countable exhaustion theorem is naturally indexed by a truncation number
`n`.  This atom supplies the exact adapter needed when a parameter
`epsilon → 0+` chooses truncation `index epsilon`: it assumes only that the
chosen indices tend to infinity.  The result is a genuine
`BoundedLipschitzConverges` statement, while all geometric identification
obligations remain external.
-/
namespace VPSP.G2_3SequenceParametricBLBridge20260919

open Filter MeasureTheory Set Topology
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.G2_3CountableDisjointFullBLConvergence20260919

noncomputable section

theorem boundedLipschitzConverges_of_sequence_index_tendsto_atTop
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    {limitLaw : Measure X} {head : ℕ → Measure X}
    (hseq : SequenceBoundedLipschitzConverges limitLaw head)
    (index : ℝ → ℕ)
    (hindex : Tendsto index (𝓝[>] (0 : ℝ)) atTop) :
    BoundedLipschitzConverges (fun epsilon : ℝ => head (index epsilon)) limitLaw := by
  intro test htest
  have hdiff : Tendsto
      (fun n => (∫ x, test x ∂limitLaw) - (∫ x, test x ∂head n))
      atTop (𝓝 0) := hseq test htest
  have hdiff' : Tendsto
      (fun epsilon : ℝ =>
        (∫ x, test x ∂limitLaw) -
          (∫ x, test x ∂head (index epsilon)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := hdiff.comp hindex
  have hconst : Tendsto
      (fun _ : ℝ => (∫ x, test x ∂limitLaw))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, test x ∂limitLaw)) :=
    tendsto_const_nhds
  have hsum := hconst.sub hdiff'
  -- Keep the parameter binder outside the measure notation.  Writing the
  -- target explicitly avoids Lean parsing `∂head (index ε)` as a family of
  -- measures under the outer binder.
  have htarget : Tendsto
      (fun epsilon : ℝ => (∫ x, test x ∂(head (index epsilon))))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, test x ∂limitLaw)) := by
    simpa only [sub_sub_cancel, sub_zero] using hsum
  exact htarget

end
end VPSP.G2_3SequenceParametricBLBridge20260919

#print axioms VPSP.G2_3SequenceParametricBLBridge20260919.boundedLipschitzConverges_of_sequence_index_tendsto_atTop
