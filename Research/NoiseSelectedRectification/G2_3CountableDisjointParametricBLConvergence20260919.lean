import Research.NoiseSelectedRectification.G2_3SequenceParametricBLBridge20260919

/-!
# G2-3 countable-disjoint exhaustion with a parameterized truncation

This is the final measure-level composition of the countable disjoint full
bounded-Lipschitz convergence atom with the parameter-index bridge.  The
parameter `epsilon → 0+` is allowed to select any truncation index tending to
infinity; all measurability, disjointness, and exhaustion assumptions remain
explicit.  No NSR-S allocation identification is asserted here.
-/
namespace VPSP.G2_3CountableDisjointParametricBLConvergence20260919

open Filter MeasureTheory Set Topology
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.G2_3CountableDisjointFullBLConvergence20260919
open VPSP.G2_3SequenceParametricBLBridge20260919

noncomputable section

theorem boundedLipschitzConverges_of_countable_disjoint_exhaustion_parametric_index
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    {law : Measure X} [IsFiniteMeasure law]
    {piece : ℕ → Set X}
    (hdisj : Pairwise (Function.onFun Disjoint piece))
    (hmeas : ∀ i, MeasurableSet (piece i))
    (hexhaust : law (⋃ i, piece i) = law Set.univ)
    (hlaw_probability : law Set.univ = 1)
    (index : ℝ → ℕ)
    (hindex : Tendsto index (𝓝[>] (0 : ℝ)) atTop) :
    BoundedLipschitzConverges
      (fun epsilon : ℝ =>
        Measure.sum (fun i : (Finset.range (index epsilon)) =>
          law.restrict (piece i.1))) law := by
  let head : ℕ → Measure X := fun n =>
    Measure.sum (fun i : (Finset.range n) => law.restrict (piece i.1))
  have hseq : SequenceBoundedLipschitzConverges law head :=
    sequenceBoundedLipschitzConverges_of_countable_disjoint_exhaustion
      hdisj hmeas hexhaust hlaw_probability
  have hparam :=
    boundedLipschitzConverges_of_sequence_index_tendsto_atTop
      (limitLaw := law) (head := head) hseq index hindex
  simpa [head] using hparam

end
end VPSP.G2_3CountableDisjointParametricBLConvergence20260919

#print axioms VPSP.G2_3CountableDisjointParametricBLConvergence20260919.boundedLipschitzConverges_of_countable_disjoint_exhaustion_parametric_index
