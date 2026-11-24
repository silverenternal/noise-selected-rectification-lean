import Research.NoiseSelectedRectification.G2_2CanonicalResidualTailShiftedSubset20260918
import Research.NoiseSelectedRectification.P2G2NormalizedPosteriorTailFromEnvelopeSubset20260918
import Research.NoiseSelectedRectification.P2NSRSCanonicalPhysicalRegion
import Research.NoiseSelectedRectification.P1SmallRadiusIncidenceBudget

/-!
# Canonical residual-tail envelope bridge

The generic G2-2 subset transport theorem leaves the physical-tail
containment as an explicit hypothesis.  For the canonical NSR-S allocation
that hypothesis is a theorem: the residual after removing a finite head is
contained in the shifted union of the promoted allocation cells.  This file
instantiates the analytic transport atom at that canonical residual tail.

The result still exposes the local Gaussian-envelope hypotheses.  It therefore
closes the combinatorial tail-definition bridge without claiming the missing
geometric image-realisation or local envelope itself.
-/

namespace VPSP.G2_2CanonicalResidualTailEnvelopeBridge20260918

open Filter MeasureTheory Set Topology
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P1SmallRadiusIncidenceBudget
open VPSP.G2_2CanonicalResidualTailShiftedSubset
open VPSP.P2G2NormalizedPosteriorTailFromEnvelopeSubset

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- The canonical finite-head residual tail has vanishing normalized posterior
mass whenever the already-proved local Gaussian envelope applies to every
canonical allocated cell. -/
theorem tendsto_normalized_canonicalAllocatedResidualTail_mass_zero_of_smallRadius_envelope
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (mu : Measure (NSRSAmbient d))
    (density posterior gq rho : NSRSAmbient d → ℝ)
    (g0 : NSRSAmbient d → ℝ) (q : ℕ) (c epsilon epsilonMax : ℝ)
    (hcell_localized : ∀ i,
      nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne i ⊆
        smallRadiusSet rho c epsilon)
    (hrho_measurable : Measurable rho)
    (hg0_measurable : AEStronglyMeasurable g0 mu)
    (hc : 0 ≤ c) (hepsilon : 0 ≤ epsilon)
    (hepsilon_le : epsilon ≤ epsilonMax)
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
    Tendsto
      (fun N : ℕ =>
        ∫ x in canonicalAllocatedResidualTail data hclean howner hnonescape hne N,
          posterior x ∂mu)
      atTop (𝓝 0) := by
  exact tendsto_normalized_physicalTail_mass_zero_of_smallRadius_envelope_subset
    mu density posterior gq rho
    (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne)
    (canonicalAllocatedResidualTail data hclean howner hnonescape hne)
    g0 q c epsilon epsilonMax
    (hphysical_subset := fun N =>
      canonicalAllocatedResidualTail_subset_shiftedAllocatedUnion
        data hclean howner hnonescape hne N)
    (hcell_measurable := fun i =>
      measurableSet_nearLevelCanonicalAllocatedCell
        data hclean howner hnonescape hne i)
    (hcell_disjoint := pairwiseDisjoint_nearLevelCanonicalAllocatedCell
      data hclean howner hnonescape hne)
    (hrho_measurable := hrho_measurable)
    (hcell_localized := hcell_localized)
    (hg0_measurable := hg0_measurable)
    (hc := hc) (hepsilon := hepsilon) (hepsilon_le := hepsilon_le)
    (hg0_nonneg := hg0_nonneg) (hrho_nonneg := hrho_nonneg)
    (hdensity_integrable := hdensity_integrable)
    (hdensity_nonneg := hdensity_nonneg) (hgq_nonneg := hgq_nonneg)
    (hgq_integrable := hgq_integrable) (hbase_le := hbase_le)
    (hdensity_eq := hdensity_eq) (normalizer := normalizer)
    (hposterior_normalized := hposterior_normalized)
    (hposterior_integrable := hposterior_integrable)
    (hposterior_nonneg := hposterior_nonneg)

end
end VPSP.G2_2CanonicalResidualTailEnvelopeBridge20260918

#print axioms VPSP.G2_2CanonicalResidualTailEnvelopeBridge20260918.tendsto_normalized_canonicalAllocatedResidualTail_mass_zero_of_smallRadius_envelope
