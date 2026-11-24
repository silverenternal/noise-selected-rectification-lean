import Research.NoiseSelectedRectification.P2NSRSPhysicalMajorant
import Research.NoiseSelectedRectification.P1ActualPosteriorAssembly

namespace VPSP.P2NSRSScalarNumeratorMajorantBridge20250925

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal
open VPSP.P1ActualPosteriorAssembly
open VPSP.P2NSRSPhysicalMajorant

noncomputable section

/-- The ENNReal common physical majorant can be converted into the real
cellwise domination required by the literal scalar numerator assembler.  The
cell family may vary with noise, but every member remains a subcell of the
same fixed physical cell.  This is only an adapter: local limits and literal
full/complement reassembly remain explicit caller inputs. -/
theorem actualCountableNumerator_tendsto_of_spec_restricted_cells
    {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {S : Set X} {g : ℝ → X → ℝ≥0∞}
    {ownerMass : ℕ → ℝ≥0∞} {profileScale : ℝ → ℝ≥0∞}
    (P : Spec μ S g ownerMass profileScale)
    (E : ℝ → ℕ → Set X)
    (hE : ∀ ε, 0 < ε → ε < P.epsilonMax → ∀ i : ℕ, E ε i ⊆ P.cell i)
    (full complement : ℝ → ℝ)
    (chartLimit : ℕ → ℝ)
    (chart : ℝ → ℕ → ℝ)
    (hchart : ∀ i : ℕ, Tendsto (fun ε : ℝ => chart ε i)
      (𝓝[>] (0 : ℝ)) (𝓝 (chartLimit i)))
    (hchart_eq : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ i : ℕ,
      chart ε i =
        (∫⁻ x, g ε x / profileScale ε ∂μ.restrict (E ε i)).toReal)
    (hcomplement : Tendsto complement (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hreassemble : ActualCountableReassembly full complement chart) :
    Tendsto full (𝓝[>] (0 : ℝ))
      (𝓝 (∑' i, chartLimit i)) := by
  let majorant : ℕ → ℝ := fun i =>
    (∫⁻ x, P.majorant i x ∂μ.restrict (P.cell i)).toReal
  have hmajorant : Summable majorant := by
    exact ENNReal.summable_toReal P.summable
  have hdom : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
      ‖chart ε i‖ ≤ majorant i := by
    have hsmall_event : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < P.epsilonMax :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (eventually_lt_nhds P.epsilonMax_pos)
    have hε_event : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    filter_upwards [hchart_eq, hsmall_event, hε_event] with ε heq hsmall hε
    intro i
    rw [heq i]
    have hsub : E ε i ⊆ P.cell i := hE ε hε hsmall i
    have hpoint := (P.dominates ε hε hsmall i).filter_mono
      (MeasureTheory.ae_mono
        (MeasureTheory.Measure.restrict_mono hsub le_rfl))
    have hlin :
        (∫⁻ x, g ε x / profileScale ε ∂μ.restrict (E ε i)) ≤
          ∫⁻ x, P.majorant i x ∂μ.restrict (P.cell i) := by
      calc
        (∫⁻ x, g ε x / profileScale ε ∂μ.restrict (E ε i)) ≤
            ∫⁻ x, P.majorant i x ∂μ.restrict (E ε i) :=
          MeasureTheory.lintegral_mono_ae hpoint
        _ ≤ ∫⁻ x, P.majorant i x ∂μ.restrict (P.cell i) := by
          exact MeasureTheory.lintegral_mono'
            (MeasureTheory.Measure.restrict_mono hsub le_rfl) le_rfl
    have hfinite_majorant : (∫⁻ x, P.majorant i x ∂μ.restrict (P.cell i)) ≠ ∞ := by
      intro htop
      apply P.summable
      exact top_unique (by
        simpa [htop] using
          (ENNReal.le_tsum (f := fun j : ℕ =>
            ∫⁻ x, P.majorant j x ∂μ.restrict (P.cell j)) i))
    have hnonneg : 0 ≤
        (∫⁻ x, g ε x / profileScale ε ∂μ.restrict (E ε i)).toReal :=
      ENNReal.toReal_nonneg
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact ENNReal.toReal_mono hfinite_majorant hlin
  exact actualCountableNumerator_tendsto full complement chart chartLimit
    majorant hmajorant hchart hdom hcomplement hreassemble

end
end VPSP.P2NSRSScalarNumeratorMajorantBridge20250925

#print axioms VPSP.P2NSRSScalarNumeratorMajorantBridge20250925.actualCountableNumerator_tendsto_of_spec_restricted_cells
