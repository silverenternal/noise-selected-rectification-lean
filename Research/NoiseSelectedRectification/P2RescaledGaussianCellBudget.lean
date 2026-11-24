import Research.NoiseSelectedRectification.P1SmallRadiusIncidenceBudget

namespace VPSP.P2RescaledGaussianCellBudget
open MeasureTheory Set
noncomputable section

/-- Conditional rescaled Gaussian cell estimate.  The hypotheses expose the
literal localization and intrinsic `Gq` comparison needed by N2; geometry is
not inferred from the name of `cell`. -/
theorem integralOn_cell_le_rescaled_intrinsic_budget
    {X : Type*} [MeasurableSpace X]
    (mu : Measure X) (cell : Set X) (g0 gq rho : X → ℝ)
    (q : ℕ) (c epsilon : ℝ)
    (_hcell : MeasurableSet cell) (hrho_measurable : Measurable rho)
    (hcell_localized : cell ⊆ P1SmallRadiusIncidenceBudget.smallRadiusSet rho c epsilon)
    (hg0_measurable : AEStronglyMeasurable g0 mu)
    (hg0_integrable : Integrable g0 mu)
    (hc : 0 ≤ c) (hepsilon : 0 ≤ epsilon)
    (hg0_nonneg : ∀ᵐ x ∂mu, 0 ≤ g0 x)
    (hrho_nonneg : ∀ᵐ x ∂mu, 0 ≤ rho x)
    (hgq_nonneg : ∀ᵐ x ∂mu, 0 ≤ gq x)
    (hgq_integrable : Integrable gq mu)
    (hbase_le : ∀ᵐ x ∂mu, g0 x ≤ rho x ^ q * gq x) :
    ∫ x in cell, g0 x ∂mu ≤ (c * epsilon) ^ q * ∫ x, gq x ∂mu := by
  have hg0_integrable_on : IntegrableOn g0
      (P1SmallRadiusIncidenceBudget.smallRadiusSet rho c epsilon) mu :=
    hg0_integrable.integrableOn
  have hnonneg_local : 0 ≤ᵐ[mu.restrict
      (P1SmallRadiusIncidenceBudget.smallRadiusSet rho c epsilon)] g0 :=
    ae_restrict_of_ae hg0_nonneg
  apply le_trans (setIntegral_mono_set hg0_integrable_on hnonneg_local
    (Filter.Eventually.of_forall hcell_localized))
  exact P1SmallRadiusIncidenceBudget.integralOn_smallRadiusSet_le_budget
    mu g0 gq rho q c epsilon hrho_measurable hg0_measurable hc hepsilon
    hg0_nonneg hrho_nonneg hgq_nonneg hgq_integrable hbase_le

#print axioms integralOn_cell_le_rescaled_intrinsic_budget
end
end VPSP.P2RescaledGaussianCellBudget
