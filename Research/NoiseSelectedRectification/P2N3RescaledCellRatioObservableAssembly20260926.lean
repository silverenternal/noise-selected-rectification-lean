import Research.NoiseSelectedRectification.P2N3CommonCellObservableBLAssembly20260926

/-!
# N3 assembly from rescaled physical cell ratios

This caller specializes the common-cell bounded--Lipschitz assembly to the
normalized cell ratios produced by the fixed-cell bridge.  The physical
subcell/image and tail contracts remain explicit: this theorem does not infer
them from a normal-coordinate allocation.
-/

namespace VPSP.P2N3RescaledCellRatioObservableAssembly20260926

open Filter MeasureTheory Topology Set
open scoped BigOperators
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.P2N3CommonCellObservableBLAssembly20260926

noncomputable section

theorem boundedLipschitzConverges_of_rescaled_physical_cell_ratios
    {X α : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    [MeasurableSpace α] (μ : Measure α)
    (law : ℝ → Measure X) (limitLaw : Measure X)
    (cellSet : (X → ℝ) → ℕ → Set α)
    (num den : (X → ℝ) → ℕ → ℝ → α → ℝ)
    (cellLimit : (X → ℝ) → ℕ → ℝ)
    (hcellRatio : ∀ (test : X → ℝ), IsUnitBoundedLipschitz test → ∀ i,
      Tendsto (fun e =>
        (∫ x in cellSet test i, num test i e x ∂μ) /
          (∫ x in cellSet test i, den test i e x ∂μ))
        (𝓝[>] (0 : ℝ)) (𝓝 (cellLimit test i)))
    (htail : ∀ (test : X → ℝ), IsUnitBoundedLipschitz test → ∀ ε : ℝ, 0 < ε →
      ∃ head : Finset ℕ,
        (∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ),
          dist (∫ x, test x ∂law e)
            (head.sum (fun i =>
              (∫ x in cellSet test i, num test i e x ∂μ) /
                (∫ x in cellSet test i, den test i e x ∂μ))) < ε) ∧
        dist (∫ x, test x ∂limitLaw)
          (head.sum (fun i => cellLimit test i)) < ε) :
    BoundedLipschitzConverges law limitLaw := by
  apply boundedLipschitzConverges_of_common_cell_observable_tail
      law limitLaw
      (fun test i e =>
        (∫ x in cellSet test i, num test i e x ∂μ) /
          (∫ x in cellSet test i, den test i e x ∂μ))
      cellLimit
  · intro test htest i
    exact hcellRatio test htest i
  · intro test htest ε hε
    exact htail test htest ε hε

end
end VPSP.P2N3RescaledCellRatioObservableAssembly20260926

#print axioms VPSP.P2N3RescaledCellRatioObservableAssembly20260926.boundedLipschitzConverges_of_rescaled_physical_cell_ratios
