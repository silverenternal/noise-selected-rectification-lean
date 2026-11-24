import Research.NoiseSelectedRectification.P2LocalGaussianEnvelopeCellBound

/-!
# G2-2/G2-3 normalized tail bridge from a cellwise Gaussian envelope

This is the shortest bridge from the local normal-envelope atom to the
normalized physical-tail transport atom.  It derives the summable budget from
one integrable intrinsic `G_q` field, rather than postulating a branchwise
majorant.  The physical allocation is still represented by literal disjoint
cells and an explicit reassembly equality; these are the geometric inputs
which a general NSR-S construction must supply.
-/

namespace VPSP.P2G2NormalizedPosteriorTailFromEnvelope

open Filter MeasureTheory Set Topology
open VPSP.P2NSRSNormalizedPosteriorTailTransport
open VPSP.P2LocalGaussianEnvelopeCellBound
open VPSP.P1SmallRadiusIncidenceBudget
open VPSP.P1GqIntrinsicCellTail

noncomputable section

variable {X : Type*} [MeasurableSpace X]

/-- A uniform small-radius cellwise Gaussian envelope, exact shifted physical
reassembly, and positive normalization imply vanishing normalized posterior
mass of the physical tail.  All summability is derived from the one
integrable `gq` field. -/
theorem tendsto_normalized_physicalTail_mass_zero_of_smallRadius_envelope
    (mu : Measure X) (density posterior gq rho : X → ℝ)
    (cell : ℕ → Set X) (physicalTail : ℕ → Set X)
    (g0 : X → ℝ) (q : ℕ) (c epsilon epsilonMax : ℝ)
    (hphysical_reassembly : ∀ N, physicalTail N = ⋃ i : ℕ, cell (i + N))
    (hcell_measurable : ∀ i, MeasurableSet (cell i))
    (hcell_disjoint : Pairwise (Function.onFun Disjoint cell))
    (hrho_measurable : Measurable rho)
    (hcell_localized : ∀ i, cell i ⊆ smallRadiusSet rho c epsilon)
    (hg0_measurable : AEStronglyMeasurable g0 mu)
    (hc : 0 ≤ c) (hepsilon : 0 ≤ epsilon) (hepsilon_le : epsilon ≤ epsilonMax)
    (hg0_nonneg : ∀ᵐ x ∂mu, 0 ≤ g0 x)
    (hrho_nonneg : ∀ᵐ x ∂mu, 0 ≤ rho x)
    (hdensity_integrable : Integrable density mu)
    (hdensity_nonneg : ∀ x, 0 ≤ density x)
    (hgq_nonneg : ∀ᵐ x ∂mu, 0 ≤ gq x)
    (hgq_integrable : Integrable gq mu)
    (hbase_le : ∀ᵐ x ∂mu, g0 x ≤ rho x ^ q * gq x)
    (hdensity_eq : ∀ x, density x = g0 x)
    (normalizer : ℝ)
    (hposterior_normalized : ∀ x, posterior x = density x / normalizer) :
    Tendsto (fun N : ℕ => ∫ x in physicalTail N, posterior x ∂mu)
      atTop (𝓝 0) := by
  have hbound : ∀ i, ∫ x in cell i, density x ∂mu ≤
      (c * epsilonMax) ^ q * intrinsicGqCellMass mu gq cell i := by
    intro i
    rw [show (∫ x in cell i, density x ∂mu) = ∫ x in cell i, g0 x ∂mu by
      apply integral_congr_ae
      filter_upwards [] with x
      exact hdensity_eq x]
    exact uniform_intrinsicGqCellMass_bound_of_smallRadius_envelope
      mu cell g0 gq rho q c epsilon epsilonMax hrho_measurable hcell_localized
      hg0_measurable hc hepsilon hepsilon_le hg0_nonneg hrho_nonneg hgq_nonneg
      hgq_integrable hbase_le i
  exact tendsto_normalized_physicalTail_mass_zero_of_exact_reassembly
    mu density posterior gq cell physicalTail hphysical_reassembly hcell_measurable
    hcell_disjoint hdensity_integrable hdensity_nonneg
    hgq_integrable ((c * epsilonMax) ^ q) hbound normalizer hposterior_normalized

end
end VPSP.P2G2NormalizedPosteriorTailFromEnvelope

#print axioms VPSP.P2G2NormalizedPosteriorTailFromEnvelope.tendsto_normalized_physicalTail_mass_zero_of_smallRadius_envelope
