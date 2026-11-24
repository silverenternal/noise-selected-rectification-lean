import Research.NoiseSelectedRectification.P2NSRSPhysicalMajorant

/-!
# Minimal adapter from a physical subcell family to `PhysicalMajorant.Spec`

The adapter makes the common-majorant gap explicit: a caller supplies one
`Spec` (including `cellBound`, `dominates`, and the finite `summable` budget)
and proves only that each noise-dependent physical cell is a subcell of the
corresponding fixed Spec cell.  The existing uniform-tail theorem then applies
without changing the index family or repeating owner masses.
-/
namespace VPSP.P2NSRSPhysicalMajorantSpecAdapter20260925

open Set MeasureTheory
open scoped ENNReal BigOperators
open VPSP.P2NSRSPhysicalMajorant

noncomputable section

variable {X ι : Type*} [MeasurableSpace X] [Countable ι]
variable {μ : Measure X} {S : Set X} {g : ℝ → X → ℝ≥0∞}
variable {ownerMass : ι → ℝ≥0∞} {profileScale : ℝ → ℝ≥0∞}

/-- A physical family is admissible for one common `Spec` exactly when every
noise-dependent cell is contained in its fixed Spec cell.  All analytic
majorant fields remain in `P`; they are not silently inferred from inclusion. -/
structure SubcellAdapter
    (P : Spec μ S g ownerMass profileScale)
    (E : ℝ → ι → Set X) : Prop where
  subset_cell : ∀ ε, 0 < ε → ε < P.epsilonMax → ∀ i, E ε i ⊆ P.cell i

/-- One finite head controls the normalized tails of every physical subcell
family accepted by the adapter, uniformly over the positive noise window. -/
theorem exists_finset_uniform_normalized_tail_lt_of_adapter
    (P : Spec μ S g ownerMass profileScale)
    (E : ℝ → ι → Set X)
    (adapter : SubcellAdapter P E)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ head : Finset ι, ∀ ε, 0 < ε → ε < P.epsilonMax →
      (∑' i : {i // i ∉ head},
        ∫⁻ x, g ε x / profileScale ε ∂μ.restrict (E ε i)) < δ := by
  exact exists_finset_uniform_normalized_tail_lt P E
    adapter.subset_cell hδ

/-- The same adapter supplies the finite common majorant budget for arbitrary
fixed subcells, with no further geometric assumptions. -/
theorem adapter_subcell_majorant_tsum_ne_top
    (P : Spec μ S g ownerMass profileScale)
    (E : ι → Set X) (hE : ∀ i, E i ⊆ P.cell i) :
    (∑' i, ∫⁻ x, P.majorant i x ∂μ.restrict (E i)) ≠ ∞ := by
  exact restricted_majorant_tsum_ne_top P.summable hE

end
end VPSP.P2NSRSPhysicalMajorantSpecAdapter20260925

#print axioms VPSP.P2NSRSPhysicalMajorantSpecAdapter20260925.exists_finset_uniform_normalized_tail_lt_of_adapter
#print axioms VPSP.P2NSRSPhysicalMajorantSpecAdapter20260925.adapter_subcell_majorant_tsum_ne_top
