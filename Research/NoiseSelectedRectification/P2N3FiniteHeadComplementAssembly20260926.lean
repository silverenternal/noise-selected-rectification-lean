import Research.NoiseSelectedRectification.P2N3CommonCellObservableBLAssembly20260926

/-!
# N3 finite-head plus cemetery complement assembly

This file isolates a caller-facing route which does not require a single-cell
complement to lie in the promoted cemetery.  A finite head is retained and
its omitted-head bound is combined with a separate cemetery bound.  The two
bounds are hypotheses: no allocation or image identification is inferred.
-/
namespace VPSP.P2N3FiniteHeadComplementAssembly20260926

open Filter MeasureTheory Topology
open scoped BigOperators
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.P2N3CommonCellObservableBLAssembly20260926

noncomputable section

/-- Cellwise limits together with a finite-head remainder estimate.  The
remainder is controlled by two terms: `omitted`, representing all cells not in
the selected finite head, and `cemetery`, representing the literal promoted
cemetery.  The target law is supplied with the same head, so no cell-level
`univ \ cell` inclusion is needed.

All quantities are test-wise because the bounded-Lipschitz metric is tested
one observable at a time. -/
theorem boundedLipschitzConverges_of_finite_head_omitted_and_cemetery
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (law : ℝ → Measure X) (limitLaw : Measure X)
    (cell : (X → ℝ) → ℕ → ℝ → ℝ)
    (cellLimit : (X → ℝ) → ℕ → ℝ)
    (omitted : (X → ℝ) → Finset ℕ → ℝ → ℝ)
    (cemetery : (X → ℝ) → ℝ → ℝ)
    (hcell : ∀ (test : X → ℝ), IsUnitBoundedLipschitz test → ∀ i,
      Tendsto (cell test i) (𝓝[>] (0 : ℝ)) (𝓝 (cellLimit test i)))
    (hrem : ∀ (test : X → ℝ), IsUnitBoundedLipschitz test → ∀ H : Finset ℕ,
      ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ),
        dist (∫ x, test x ∂law e) (H.sum (fun i => cell test i e))
          ≤ omitted test H e + cemetery test e)
    (homitted : ∀ (test : X → ℝ), IsUnitBoundedLipschitz test →
      ∀ ε : ℝ, 0 < ε → ∃ H : Finset ℕ,
        (∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), omitted test H e < ε) ∧
        dist (∫ x, test x ∂limitLaw)
          (H.sum (fun i => cellLimit test i)) < ε)
    (hcemetery : ∀ (test : X → ℝ), IsUnitBoundedLipschitz test →
      Tendsto (cemetery test) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hcem_nonneg : ∀ (test : X → ℝ), IsUnitBoundedLipschitz test →
      ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ cemetery test e) :
    BoundedLipschitzConverges law limitLaw := by
  apply boundedLipschitzConverges_of_common_cell_observable_tail
    law limitLaw cell cellLimit hcell
  intro test htest ε hε
  obtain ⟨H, hHomit, hHtarget⟩ := homitted test htest (ε / 2) (by linarith)
  have hHcem : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), cemetery test e < ε / 2 := by
    have hcem := (Metric.tendsto_nhds.mp (hcemetery test htest))
      (ε / 2) (by linarith)
    filter_upwards [hcem] with e he
    exact (abs_lt.mp (by simpa [dist_zero_right] using he)).2
  have hHrem := hrem test htest H
  have hHnonneg := hcem_nonneg test htest
  have hfull : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ),
      dist (∫ x, test x ∂law e) (H.sum (fun i => cell test i e)) < ε := by
    filter_upwards [hHrem, hHomit, hHcem, hHnonneg] with e her heo hec hnonneg
    linarith [her]
  exact ⟨H, hfull, by linarith⟩

end
end VPSP.P2N3FiniteHeadComplementAssembly20260926

#print axioms VPSP.P2N3FiniteHeadComplementAssembly20260926.boundedLipschitzConverges_of_finite_head_omitted_and_cemetery
