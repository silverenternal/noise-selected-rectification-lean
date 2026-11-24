import Research.NoiseSelectedRectification.N1IntrinsicGqFiniteFamilyTailConsumer20260927
import Research.NoiseSelectedRectification.N2AffineCommonFrameOwnerGqFiniteHead20260927

/-!
# Conditional affine caller for the intrinsic `G_q` finite-family consumer

The exact affine owner-budget theorem controls finite heads, while the intrinsic
finite-family consumer needs a cellwise comparison with restricted `G_q` mass.
This module supplies the affine `Unit`-family caller under that explicit
comparison.  It deliberately records the missing geometric hypothesis instead
of manufacturing it from the global owner-budget bound.
-/
namespace VPSP.N2AffineCommonFrameOwnerGqTailCaller20260927

open Set MeasureTheory
open scoped ENNReal BigOperators
open VPSP.N1IntrinsicGqFiniteFamilyTailConsumer20260927
open VPSP.P1GqIntrinsicCellTail
open VPSP.N2AffineCommonFrameOwnerGqFiniteHead20260927
open VPSP.N2AffineCertifiedPhysicalCoefficient20260927
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.G2_2AffineSheetSkeleton20260923

noncomputable section

abbrev Allocation := VPSP.N2AffineCommonFrameOwnerGqFiniteHead20260927.Allocation
abbrev Plane := NSRSAmbient 2

/-- The affine coefficient family has a uniform intrinsic-cell tail whenever
its actual cellwise coefficients are bounded by one integrable restricted
`G_q` field.  The comparison is an explicit caller premise. -/
theorem exists_affine_uniform_intrinsicGq_tail_of_cellwise_comparison
    (A : Allocation) (mu : Measure Plane) (gq : Plane → ℝ)
    (cell : ℕ → Set Plane)
    (hcell_measurable : ∀ i, MeasurableSet (cell i))
    (hcell_disjoint : Pairwise (Function.onFun Disjoint cell))
    (hgq_integrable : Integrable gq mu)
    (hgq_nonneg : ∀ᵐ x ∂mu, 0 ≤ gq x)
    (hcoeff_le : ∀ i,
      (affineCertifiedPhysicalCoefficient A i).toReal ≤
        (4 * Real.sqrt (2 * Real.pi)) *
          intrinsicGqCellMass mu gq cell i)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∑' i : ℕ,
      (affineCertifiedPhysicalCoefficient A (i + N)).toReal < eta := by
  let contribution : Unit → ℕ → ℝ := fun _ i =>
    (affineCertifiedPhysicalCoefficient A i).toReal
  have hconstant : 0 ≤ (4 * Real.sqrt (2 * Real.pi) : ℝ) := by positivity
  have hcontribution_nonneg : ∀ k i, 0 ≤ contribution k i := by
    intro k i
    exact ENNReal.toReal_nonneg
  have haggregate_le : ∀ i,
      (∑ k : Unit, contribution k i) ≤
        (4 * Real.sqrt (2 * Real.pi)) * intrinsicGqCellMass mu gq cell i := by
    intro i
    simpa [contribution] using hcoeff_le i
  obtain ⟨N, hN⟩ :=
    exists_uniform_finite_family_intrinsicGq_tail
      (mu := mu) (gq := gq) (cell := cell)
      hcell_measurable hcell_disjoint hgq_integrable hgq_nonneg
      contribution (4 * Real.sqrt (2 * Real.pi)) hconstant
      hcontribution_nonneg haggregate_le heta
  refine ⟨N, ?_⟩
  simpa [contribution] using hN ()

/-- The existing affine owner-budget theorem only controls finite heads and is
therefore logically separate from the cellwise premise required above. -/
theorem affine_finite_head_budget_does_not_supply_cellwise_comparison
    (A : Allocation) (s : Finset ℕ) :
    (∑ i ∈ s, (affineCertifiedPhysicalCoefficient A i).toReal) ≤
      4 * Real.sqrt (2 * Real.pi) := by
  exact affine_finset_physical_coefficient_toReal_le_ownerGq_budget A s

/-- Concrete affine split certificate: the same allocation simultaneously
provides the uniform finite-head owner budget and, under the explicit
cellwise intrinsic comparison, a uniformly small coefficient tail.  This is
the usable N2→N1 middleware interface; no physical comparison is inferred
from the head budget itself. -/
theorem affine_head_and_intrinsic_tail_split
    (A : Allocation) (mu : Measure Plane) (gq : Plane → ℝ)
    (cell : ℕ → Set Plane)
    (hcell_measurable : ∀ i, MeasurableSet (cell i))
    (hcell_disjoint : Pairwise (Function.onFun Disjoint cell))
    (hgq_integrable : Integrable gq mu)
    (hgq_nonneg : ∀ᵐ x ∂mu, 0 ≤ gq x)
    (hcoeff_le : ∀ i,
      (affineCertifiedPhysicalCoefficient A i).toReal ≤
        (4 * Real.sqrt (2 * Real.pi)) *
          intrinsicGqCellMass mu gq cell i)
    {eta : ℝ} (heta : 0 < eta) :
    (∀ s : Finset ℕ,
      (∑ i ∈ s, (affineCertifiedPhysicalCoefficient A i).toReal) ≤
        4 * Real.sqrt (2 * Real.pi)) ∧
      ∃ N : ℕ, ∑' i : ℕ,
        (affineCertifiedPhysicalCoefficient A (i + N)).toReal < eta := by
  constructor
  · intro s
    exact affine_finset_physical_coefficient_toReal_le_ownerGq_budget A s
  · exact exists_affine_uniform_intrinsicGq_tail_of_cellwise_comparison
      A mu gq cell hcell_measurable hcell_disjoint hgq_integrable hgq_nonneg
      hcoeff_le heta

end
end VPSP.N2AffineCommonFrameOwnerGqTailCaller20260927

#print axioms VPSP.N2AffineCommonFrameOwnerGqTailCaller20260927.exists_affine_uniform_intrinsicGq_tail_of_cellwise_comparison
#print axioms VPSP.N2AffineCommonFrameOwnerGqTailCaller20260927.affine_finite_head_budget_does_not_supply_cellwise_comparison
#print axioms VPSP.N2AffineCommonFrameOwnerGqTailCaller20260927.affine_head_and_intrinsic_tail_split
