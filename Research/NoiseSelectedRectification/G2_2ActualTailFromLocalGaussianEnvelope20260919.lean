import Research.NoiseSelectedRectification.G2_2ActualTailMassTransport20260919
import Research.NoiseSelectedRectification.P2LocalGaussianEnvelopeCellBound
import Research.NoiseSelectedRectification.P2NSRSNormalizedPosteriorTailTransport

/-!
# G2-2 actual-tail transport from the local Gaussian envelope

This composes the same-cell local Gaussian-envelope estimate with the
canonical countable intrinsic-mass transport and the literal-tail subset
bridge.  The result reaches the actual near-level residual tail without
assuming exact tail reassembly.  The pointwise envelope, localization,
integrability, and normalization hypotheses remain explicit.
-/

namespace VPSP.G2_2ActualTailFromLocalGaussianEnvelope20260919

open Filter MeasureTheory Set Topology
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.G2_2CanonicalResidualTailShiftedSubset
open VPSP.G2_2ActualResidualNearLevelTailBridge20260918
open VPSP.G2_2ActualTailMassTransport20260919
open VPSP.P2NSRSNormalizedPosteriorTailTransport
open VPSP.P2LocalGaussianEnvelopeCellBound
open VPSP.P1GqIntrinsicCellTail

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

theorem tendsto_actualResidualNearLevelTail_mass_zero_of_localGaussianEnvelope
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (mu : Measure (NSRSAmbient d))
    (density posterior gq g0 rho : NSRSAmbient d → ℝ)
    (q : ℕ) (c epsilon epsilonMax : ℝ)
    (hrho_measurable : Measurable rho)
    (hcell_localized : ∀ i, nearLevelCanonicalAllocatedCell data hclean howner
      hnonescape hne i ⊆ P1SmallRadiusIncidenceBudget.smallRadiusSet rho c epsilon)
    (hg0_measurable : AEStronglyMeasurable g0 mu)
    (hdensity_integrable : Integrable density mu)
    (hc : 0 ≤ c) (hepsilon : 0 ≤ epsilon)
    (hepsilon_le : epsilon ≤ epsilonMax)
    (hg0_nonneg : ∀ᵐ x ∂mu, 0 ≤ g0 x)
    (hdensity_nonneg : ∀ x, 0 ≤ density x)
    (hrho_nonneg : ∀ᵐ x ∂mu, 0 ≤ rho x)
    (hgq_nonneg : ∀ᵐ x ∂mu, 0 ≤ gq x)
    (hgq_integrable : Integrable gq mu)
    (hbase_le : ∀ᵐ x ∂mu, g0 x ≤ rho x ^ q * gq x)
    (hdensity_eq : ∀ x, density x = g0 x)
    (hposterior_integrable : Integrable posterior mu)
    (hposterior_nonneg : ∀ x, 0 ≤ posterior x)
    (normalizer : ℝ)
    (hposterior_normalized : ∀ x, posterior x = density x / normalizer) :
    Tendsto
      (fun N : ℕ => ∫ x in actualResidualNearLevelTail data hclean howner
        hnonescape hne N, posterior x ∂mu) atTop (𝓝 0) := by
  let cell : ℕ → Set (NSRSAmbient d) :=
    nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne
  have hcell_measurable : ∀ i, MeasurableSet (cell i) := by
    intro i
    exact measurableSet_nearLevelCanonicalAllocatedCell data hclean howner
      hnonescape hne i
  have hcell_disjoint : Pairwise (Function.onFun Disjoint cell) := by
    exact pairwiseDisjoint_nearLevelCanonicalAllocatedCell data hclean howner
      hnonescape hne
  have hcell_bound : ∀ i, ∫ x in cell i, density x ∂mu ≤
      (c * epsilonMax) ^ q * intrinsicGqCellMass mu gq cell i := by
    intro i
    have hbound := uniform_intrinsicGqCellMass_bound_of_smallRadius_envelope
      mu cell g0 gq rho q c epsilon epsilonMax hrho_measurable hcell_localized
      hg0_measurable hc hepsilon hepsilon_le hg0_nonneg hrho_nonneg
      hgq_nonneg hgq_integrable hbase_le i
    simpa only [cell, hdensity_eq] using hbound
  have hdensity_tail := tendsto_density_iUnion_shifted_cell_mass_zero_of_intrinsicGq
    mu density gq cell hcell_measurable hcell_disjoint hdensity_integrable
      hdensity_nonneg hgq_integrable ((c * epsilonMax) ^ q) hcell_bound
  have hcanonical : Tendsto
      (fun N : ℕ => ∫ x in canonicalAllocatedResidualTail data hclean howner
        hnonescape hne N, posterior x ∂mu) atTop (𝓝 0) := by
    have hdiv : Tendsto
        (fun N : ℕ => (∫ x in (⋃ i : ℕ, cell (i + N)), density x ∂mu) /
          normalizer) atTop (𝓝 0) := by
      simpa using hdensity_tail.div_const normalizer
    apply hdiv.congr'
    filter_upwards with N
    rw [canonicalAllocatedResidualTail_eq_shiftedAllocatedUnion
      data hclean howner hnonescape hne N]
    simp_rw [hposterior_normalized]
    rw [integral_div]
  exact tendsto_actualResidualNearLevelTail_mass_zero_of_canonicalResidualTail_decay
    data hclean howner hnonescape hne mu posterior hposterior_integrable
      hposterior_nonneg hcanonical

end
end VPSP.G2_2ActualTailFromLocalGaussianEnvelope20260919

#print axioms VPSP.G2_2ActualTailFromLocalGaussianEnvelope20260919.tendsto_actualResidualNearLevelTail_mass_zero_of_localGaussianEnvelope
