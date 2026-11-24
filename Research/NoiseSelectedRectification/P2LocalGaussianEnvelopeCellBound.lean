import Research.NoiseSelectedRectification.P2NSRSNormalizedPosteriorTailTransport
import Research.NoiseSelectedRectification.P1SmallRadiusIncidenceBudget

/-!
# Same-cell small-radius Gaussian-envelope bounds

This module supplies the exact local analytic interface used by normalized
physical-tail transport.  A radius-weighted density bound, together with a
literal containment of each physical cell in one small-radius region, is
converted into a bound by the *same cell's* restricted intrinsic `G_q` mass.
The final theorem makes the coefficient uniform on a specified noise window.

It intentionally does not construct a radius, a physical allocation, or a
pointwise Gaussian envelope from an NSR-S skeleton.  Those remain geometric
inputs.  The result prevents the common invalid replacement of a cell charge
by the whole-space `G_q` integral.
-/

namespace VPSP.P2LocalGaussianEnvelopeCellBound

open Filter MeasureTheory Set
open VPSP.P1GqIntrinsicCellTail
open VPSP.P1SmallRadiusIncidenceBudget

noncomputable section

variable {X : Type*} [MeasurableSpace X]

/-- A radius-weighted envelope on a literal cell is bounded by the restricted
`G_q` mass of that same cell. -/
theorem integralOn_cell_le_rescaled_intrinsic_cellMass
    (mu : Measure X) (cell : Set X) (g0 gq rho : X → ℝ)
    (q : ℕ) (c epsilon : ℝ)
    (hrho_measurable : Measurable rho)
    (hcell_localized : cell ⊆ smallRadiusSet rho c epsilon)
    (hg0_measurable : AEStronglyMeasurable g0 mu)
    (hc : 0 ≤ c) (hepsilon : 0 ≤ epsilon)
    (hg0_nonneg : ∀ᵐ x ∂mu, 0 ≤ g0 x)
    (hrho_nonneg : ∀ᵐ x ∂mu, 0 ≤ rho x)
    (hgq_nonneg : ∀ᵐ x ∂mu, 0 ≤ gq x)
    (hgq_integrable : Integrable gq mu)
    (hbase_le : ∀ᵐ x ∂mu, g0 x ≤ rho x ^ q * gq x) :
    ∫ x in cell, g0 x ∂mu ≤
      (c * epsilon) ^ q * ∫ x in cell, gq x ∂mu := by
  let s : Set X := smallRadiusSet rho c epsilon
  let k : ℝ := (c * epsilon) ^ q
  have hs : MeasurableSet s := measurableSet_smallRadiusSet rho hrho_measurable c epsilon
  have hk_nonneg : 0 ≤ k := pow_nonneg (mul_nonneg hc hepsilon) q
  have hsmall : g0 ≤ᵐ[mu.restrict s] fun x => k * gq x := by
    simpa only [s, k] using ae_restrict_baseDensity_le_smallRadiusBudget
      mu g0 gq rho q c epsilon hrho_measurable hc hepsilon
        hrho_nonneg hgq_nonneg hbase_le
  have hbound : g0 ≤ᵐ[mu.restrict cell] fun x => k * gq x :=
    hsmall.filter_mono (MeasureTheory.ae_mono (Measure.restrict_mono hcell_localized le_rfl))
  have hscaled_integrable : Integrable (fun x => k * gq x) (mu.restrict cell) :=
    (hgq_integrable.const_mul k).integrableOn
  have hg0_integrable : Integrable g0 (mu.restrict cell) := by
    apply hscaled_integrable.mono' hg0_measurable.restrict
    filter_upwards [ae_restrict_of_ae hg0_nonneg, hbound] with x hg0 hbound
    rw [Real.norm_eq_abs, abs_of_nonneg hg0]
    exact hbound
  have hfirst : (∫ x in cell, g0 x ∂mu) ≤ ∫ x in cell, k * gq x ∂mu :=
    setIntegral_mono_ae_restrict hg0_integrable hscaled_integrable hbound
  calc
    ∫ x in cell, g0 x ∂mu ≤ ∫ x in cell, k * gq x ∂mu := hfirst
    _ = k * ∫ x in cell, gq x ∂mu := integral_const_mul k _

/-- On one fixed noise window, the preceding local bound has a coefficient
independent of the noise.  This is in precisely the cellwise form required by
`P2NSRSNormalizedPosteriorTailTransport`. -/
theorem integralOn_cell_le_uniform_intrinsic_cellMass
    (mu : Measure X) (cell : Set X) (g0 gq rho : X → ℝ)
    (q : ℕ) (c epsilon epsilonMax : ℝ)
    (hrho_measurable : Measurable rho)
    (hcell_localized : cell ⊆ smallRadiusSet rho c epsilon)
    (hg0_measurable : AEStronglyMeasurable g0 mu)
    (hc : 0 ≤ c) (hepsilon : 0 ≤ epsilon) (hepsilon_le : epsilon ≤ epsilonMax)
    (hg0_nonneg : ∀ᵐ x ∂mu, 0 ≤ g0 x)
    (hrho_nonneg : ∀ᵐ x ∂mu, 0 ≤ rho x)
    (hgq_nonneg : ∀ᵐ x ∂mu, 0 ≤ gq x)
    (hgq_integrable : Integrable gq mu)
    (hbase_le : ∀ᵐ x ∂mu, g0 x ≤ rho x ^ q * gq x) :
    ∫ x in cell, g0 x ∂mu ≤
      (c * epsilonMax) ^ q * ∫ x in cell, gq x ∂mu := by
  have hepsilonMax : 0 ≤ epsilonMax := hepsilon.trans hepsilon_le
  have hpow : (c * epsilon) ^ q ≤ (c * epsilonMax) ^ q := by
    apply pow_le_pow_left₀ (mul_nonneg hc hepsilon)
    exact mul_le_mul_of_nonneg_left hepsilon_le hc
  have hmass_nonneg : 0 ≤ ∫ x in cell, gq x ∂mu :=
    integral_nonneg_of_ae (ae_restrict_of_ae hgq_nonneg)
  exact (integralOn_cell_le_rescaled_intrinsic_cellMass mu cell g0 gq rho q c epsilon
    hrho_measurable hcell_localized hg0_measurable hc hepsilon hg0_nonneg
    hrho_nonneg hgq_nonneg hgq_integrable hbase_le).trans
      (mul_le_mul_of_nonneg_right hpow hmass_nonneg)

/-- Family form of the uniform same-cell envelope.  Its conclusion is exactly
an `hcell_bound` suitable for normalized posterior-tail transport. -/
theorem uniform_intrinsicGqCellMass_bound_of_smallRadius_envelope
    (mu : Measure X) (cell : ℕ → Set X) (g0 gq rho : X → ℝ)
    (q : ℕ) (c epsilon epsilonMax : ℝ)
    (hrho_measurable : Measurable rho)
    (hcell_localized : ∀ i, cell i ⊆ smallRadiusSet rho c epsilon)
    (hg0_measurable : AEStronglyMeasurable g0 mu)
    (hc : 0 ≤ c) (hepsilon : 0 ≤ epsilon) (hepsilon_le : epsilon ≤ epsilonMax)
    (hg0_nonneg : ∀ᵐ x ∂mu, 0 ≤ g0 x)
    (hrho_nonneg : ∀ᵐ x ∂mu, 0 ≤ rho x)
    (hgq_nonneg : ∀ᵐ x ∂mu, 0 ≤ gq x)
    (hgq_integrable : Integrable gq mu)
    (hbase_le : ∀ᵐ x ∂mu, g0 x ≤ rho x ^ q * gq x) :
    ∀ i, ∫ x in cell i, g0 x ∂mu ≤
      (c * epsilonMax) ^ q * intrinsicGqCellMass mu gq cell i := by
  intro i
  simpa only [intrinsicGqCellMass] using
    integralOn_cell_le_uniform_intrinsic_cellMass mu (cell i) g0 gq rho q c epsilon epsilonMax
      hrho_measurable (hcell_localized i) hg0_measurable hc hepsilon hepsilon_le
      hg0_nonneg hrho_nonneg hgq_nonneg hgq_integrable hbase_le

end
end VPSP.P2LocalGaussianEnvelopeCellBound

#print axioms VPSP.P2LocalGaussianEnvelopeCellBound.integralOn_cell_le_rescaled_intrinsic_cellMass
#print axioms VPSP.P2LocalGaussianEnvelopeCellBound.integralOn_cell_le_uniform_intrinsic_cellMass
#print axioms VPSP.P2LocalGaussianEnvelopeCellBound.uniform_intrinsicGqCellMass_bound_of_smallRadius_envelope
