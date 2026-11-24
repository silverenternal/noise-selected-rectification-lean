import Research.NoiseSelectedRectification.G2_3CountableDisjointFiniteBLConvergence20260919

/-!
# G2-3 full bounded-Lipschitz test-class convergence for countable exhaustion

The preceding finite-truncation atom is pointwise in a chosen observable.  This
file packages the result with the complete unit bounded-Lipschitz test-class
quantifier.  Thus no observable needs to be selected in advance.  The result
is still pointwise (weak bounded-Lipschitz convergence), rather than a uniform
supremum over all tests, and remains a measure-level abstraction.
-/

namespace VPSP.G2_3CountableDisjointFullBLConvergence20260919

open Filter MeasureTheory Set Topology
open VPSP.P1StratifiedTaggedPosteriorLaw

noncomputable section

def SequenceBoundedLipschitzConverges
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (law : Measure X) (head : ℕ → Measure X) : Prop :=
  ∀ test : X → ℝ, IsUnitBoundedLipschitz test →
    Tendsto (fun n =>
      (∫ x, test x ∂law) - (∫ x, test x ∂head n))
      atTop (𝓝 0)

theorem sequenceBoundedLipschitzConverges_of_countable_disjoint_exhaustion
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    {law : Measure X} [IsFiniteMeasure law]
    {piece : ℕ → Set X}
    (hdisj : Pairwise (Function.onFun Disjoint piece))
    (hmeas : ∀ i, MeasurableSet (piece i))
    (hexhaust : law (⋃ i, piece i) = law Set.univ)
    (hlaw_probability : law Set.univ = 1) :
    SequenceBoundedLipschitzConverges law
      (fun n => Measure.sum
        (fun i : (Finset.range n) => law.restrict (piece i.1))) := by
  intro test htest
  exact VPSP.G2_3CountableDisjointFiniteBLConvergence20260919.tendsto_countable_disjoint_finite_restricted_sum_observable_difference
    hdisj hmeas hexhaust hlaw_probability test htest

end
end VPSP.G2_3CountableDisjointFullBLConvergence20260919

#print axioms VPSP.G2_3CountableDisjointFullBLConvergence20260919.sequenceBoundedLipschitzConverges_of_countable_disjoint_exhaustion
