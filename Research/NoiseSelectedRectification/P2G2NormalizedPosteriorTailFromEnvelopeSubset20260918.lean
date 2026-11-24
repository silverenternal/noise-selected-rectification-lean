import Research.NoiseSelectedRectification.P2G2NormalizedPosteriorTailFromEnvelope20260918

/-!
# G2-2 subset tail transport (without a physical-base partition)

The exact-reassembly theorem is stronger than needed for many posterior tail
applications.  This file records the weaker interface that is actually used
by monotonicity: a named physical tail only has to be contained in the shifted
union of measurable disjoint allocation cells.  No measurable partition of a
separately named physical-base space, and no equality of those spaces, is
required.  The price is the explicit nonnegativity/integrability hypothesis
for the normalized posterior used in the subset comparison.
-/

namespace VPSP.P2G2NormalizedPosteriorTailFromEnvelopeSubset

open Filter MeasureTheory Set Topology
open VPSP.P2G2NormalizedPosteriorTailFromEnvelope
open VPSP.P2NSRSNormalizedPosteriorTailTransport
open VPSP.P2LocalGaussianEnvelopeCellBound
open VPSP.P1SmallRadiusIncidenceBudget
open VPSP.P1GqIntrinsicCellTail

noncomputable section

variable {X : Type*} [MeasurableSpace X]

/-- A physical tail contained in the shifted allocation union has vanishing
normalized posterior mass.  The containment interface removes the need for a
physical-base partition or an exact ambient/base reassembly equality. -/
theorem tendsto_normalized_physicalTail_mass_zero_of_smallRadius_envelope_subset
    (mu : Measure X) (density posterior gq rho : X → ℝ)
    (cell : ℕ → Set X) (physicalTail : ℕ → Set X)
    (g0 : X → ℝ) (q : ℕ) (c epsilon epsilonMax : ℝ)
    (hphysical_subset : ∀ N, physicalTail N ⊆ ⋃ i : ℕ, cell (i + N))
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
    (hposterior_normalized : ∀ x, posterior x = density x / normalizer)
    (hposterior_integrable : Integrable posterior mu)
    (hposterior_nonneg : ∀ x, 0 ≤ posterior x) :
    Tendsto (fun N : ℕ => ∫ x in physicalTail N, posterior x ∂mu)
      atTop (𝓝 0) := by
  have hunion_tendsto :=
    tendsto_normalized_physicalTail_mass_zero_of_smallRadius_envelope
      mu density posterior gq rho cell (fun N : ℕ => ⋃ i : ℕ, cell (i + N))
      g0 q c epsilon epsilonMax (fun N => rfl) hcell_measurable hcell_disjoint
      hrho_measurable hcell_localized hg0_measurable hc hepsilon hepsilon_le
      hg0_nonneg hrho_nonneg hdensity_integrable hdensity_nonneg hgq_nonneg
      hgq_integrable hbase_le hdensity_eq normalizer hposterior_normalized
  apply squeeze_zero' ?_ (Filter.Eventually.of_forall (fun N => ?_)) hunion_tendsto
  · exact Filter.Eventually.of_forall (fun N => integral_nonneg
      (fun x => hposterior_nonneg x))
  · apply integral_mono_measure
    · exact Measure.restrict_mono (hphysical_subset N) le_rfl
    · exact ae_restrict_of_ae (ae_of_all mu (fun x => hposterior_nonneg x))
    · exact hposterior_integrable.integrableOn

end
end VPSP.P2G2NormalizedPosteriorTailFromEnvelopeSubset

#print axioms VPSP.P2G2NormalizedPosteriorTailFromEnvelopeSubset.tendsto_normalized_physicalTail_mass_zero_of_smallRadius_envelope_subset
