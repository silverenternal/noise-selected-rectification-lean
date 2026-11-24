import Research.NoiseSelectedRectification.P2G1_2PhysicalTubeReassemblySufficient

/-!
# ENNReal physical-tube reassembly without an integrability gate

The signed-integral reassembly bridge needs a global `IntegrableOn` premise.
For nonnegative finite-noise densities the natural object is a `lintegral`.
This file proves the corresponding G1-2 aggregation directly: literal
measurable disjoint reassembly and pointwise local ENNReal bounds suffice.
Neither global integrability nor prior summability is needed; an infinite
right-hand side remains a valid certificate.
-/

namespace VPSP.P2G1_2ENNRealPhysicalTubeReassembly

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- A literal measurable, disjoint refinement transports any ENNReal local
budget to the physical-tube union.  This is a countable additivity theorem,
not an a.e. replacement: `hcover` is equality of the two physical unions. -/
theorem lintegralOn_iUnion_physicalTube_le_tsum_sectionBudgets
    {X : Type*} [MeasurableSpace X] (mu : Measure X)
    (physicalTube refinedPiece : ℕ → Set X)
    (hrefined_measurable : ∀ i, MeasurableSet (refinedPiece i))
    (hrefined_pairwise_disjoint : Pairwise (Function.onFun Disjoint refinedPiece))
    (hcover : (⋃ i, refinedPiece i) = ⋃ i, physicalTube i)
    (density : X → ℝ≥0∞) (budget : ℕ → ℝ≥0∞)
    (hsection : ∀ i, ∫⁻ x in refinedPiece i, density x ∂mu ≤ budget i) :
    ∫⁻ x in (⋃ i, physicalTube i), density x ∂mu ≤ ∑' i, budget i := by
  rw [← hcover, MeasureTheory.lintegral_iUnion hrefined_measurable
    hrefined_pairwise_disjoint]
  exact ENNReal.tsum_le_tsum hsection

/-- The common Gaussian-scale form of ENNReal physical-tube reassembly.  It
removes the signed bridge's global integrability and real-series summability
requirements.  To obtain a finite asymptotic bound later, finiteness of the
remaining charge series is still an independent analytic obligation. -/
theorem lintegralOn_iUnion_physicalTube_le_scale_tsum_assignedCharges
    {X : Type*} [MeasurableSpace X] (mu : Measure X)
    (physicalTube refinedPiece : ℕ → Set X)
    (hrefined_measurable : ∀ i, MeasurableSet (refinedPiece i))
    (hrefined_pairwise_disjoint : Pairwise (Function.onFun Disjoint refinedPiece))
    (hcover : (⋃ i, refinedPiece i) = ⋃ i, physicalTube i)
    (density : X → ℝ≥0∞) (scale : ℝ≥0∞) (multiplicity baseCharge : ℕ → ℝ≥0∞)
    (owner : ℕ → ℕ)
    (hsection : ∀ i, ∫⁻ x in refinedPiece i, density x ∂mu ≤
      scale * (multiplicity i * baseCharge (owner i))) :
    ∫⁻ x in (⋃ i, physicalTube i), density x ∂mu ≤
      scale * ∑' i, multiplicity i * baseCharge (owner i) := by
  calc
    ∫⁻ x in (⋃ i, physicalTube i), density x ∂mu ≤
        ∑' i, scale * (multiplicity i * baseCharge (owner i)) :=
      lintegralOn_iUnion_physicalTube_le_tsum_sectionBudgets mu physicalTube
        refinedPiece hrefined_measurable hrefined_pairwise_disjoint hcover density _ hsection
    _ = scale * ∑' i, multiplicity i * baseCharge (owner i) :=
      ENNReal.tsum_mul_left

end
end VPSP.P2G1_2ENNRealPhysicalTubeReassembly

#print axioms VPSP.P2G1_2ENNRealPhysicalTubeReassembly.lintegralOn_iUnion_physicalTube_le_tsum_sectionBudgets
#print axioms VPSP.P2G1_2ENNRealPhysicalTubeReassembly.lintegralOn_iUnion_physicalTube_le_scale_tsum_assignedCharges
