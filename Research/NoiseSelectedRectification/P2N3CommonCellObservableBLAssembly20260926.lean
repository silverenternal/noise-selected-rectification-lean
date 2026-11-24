import Research.NoiseSelectedRectification.N2FiniteHeadCellAssembly20260925
import Research.NoiseSelectedRectification.P2BoundedLipschitzWeakTopology

/-!
# N3 common-cell observable assembly

This is the direct global analytic consumer for a finite-head/local-cell
calculation.  For each unit bounded-Lipschitz test, cellwise limits and one
common finite-head tail estimate imply convergence of the literal posterior
observable.  The cell limits, head estimate, and the target-side comparison
are caller obligations; no allocation image, physical majorant, or coarea
statement is inferred here.
-/

namespace VPSP.P2N3CommonCellObservableBLAssembly20260926

open Filter MeasureTheory Topology
open scoped BigOperators
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.N2FiniteHeadCellAssembly20260925

noncomputable section

/-- Assemble the genuine posterior law from cellwise observable limits and a
common finite-head tail.  This theorem is deliberately test-wise: a caller
must provide the same physical head/tail mechanism for every unit BL test.
It is the exact N3 endpoint after N1/N2 have supplied those premises. -/
theorem boundedLipschitzConverges_of_common_cell_observable_tail
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (law : ℝ → Measure X) (limitLaw : Measure X)
    (cell : (X → ℝ) → ℕ → ℝ → ℝ)
    (cellLimit : (X → ℝ) → ℕ → ℝ)
    (hcell : ∀ (test : X → ℝ), IsUnitBoundedLipschitz test → ∀ i,
      Tendsto (cell test i) (𝓝[>] (0 : ℝ)) (𝓝 (cellLimit test i)))
    (htail : ∀ (test : X → ℝ), IsUnitBoundedLipschitz test → ∀ ε : ℝ, 0 < ε →
      ∃ head : Finset ℕ,
        (∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ),
          dist (∫ x, test x ∂law e)
            (head.sum (fun i => cell test i e)) < ε) ∧
        dist (∫ x, test x ∂limitLaw)
          (head.sum (fun i => cellLimit test i)) < ε) :
    BoundedLipschitzConverges law limitLaw := by
  intro test htest
  exact tendsto_of_finset_cell_tendsto_of_common_uniform_tail
    (cell test) (cellLimit test)
    (fun e : ℝ => ∫ x, test x ∂law e)
    (∫ x, test x ∂limitLaw)
    (fun i => hcell test htest i)
    (htail test htest)

end
end VPSP.P2N3CommonCellObservableBLAssembly20260926

#print axioms VPSP.P2N3CommonCellObservableBLAssembly20260926.boundedLipschitzConverges_of_common_cell_observable_tail
