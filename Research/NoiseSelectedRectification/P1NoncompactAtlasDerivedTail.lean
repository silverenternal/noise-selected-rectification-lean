import Research.NoiseSelectedRectification.P1SingleIntegralEnergyAtlasBridge

/-!
# Derived small-noise tail for a noncompact geometric atlas

This file packages the exact `N`-then-`epsilon` conclusion used by a
noncompact normal/coarea proof.  The certificate has one integrable geometric
density and actual small-noise chart contributions.  It has no `Summable`
field, no stored branch envelope, and no field for the complement mass.

The chart inequality is deliberately a field: deriving it is the nonlinear
normal-coordinate/coarea work, and cannot be recovered merely from abstract
countable reassembly.  In contrast, once it has been established from the
actual chart geometry, this module derives the required uniform tail and the
literal near-level-complement decay.
-/

namespace VPSP.P1NoncompactAtlasDerivedTail

open Filter Topology MeasureTheory Set
open scoped BigOperators
open VPSP.P1SingleIntegralEnergyAtlasBridge
open VPSP.P1SingleIntegralEnergyAtlasBridge.SingleIntegralEnergyAtlasCertificate
open VPSP.P1ActualEnergyAtlasReassembly
open VPSP.P1EnergyGapComplement
open VPSP.P1EnergyGapPosteriorTail

noncomputable section

variable {X Y : Type*} [MeasurableSpace X]
  [NormedAddCommGroup Y] [MeasurableSpace Y]
  {mu : Measure X}

/-- A usable noncompact-atlas package after the local coarea calculation.
`geometry` provides one actual integrable geometric density and the literal
low-energy cover.  The remaining fields are the **real** local chart masses
and their chart-derived bound on one positive small-noise window. -/
structure NoncompactAtlasDerivedTailCertificate (mu : Measure X) where
  geometry : SingleIntegralEnergyAtlasCertificate (Y := Y) mu
  epsilon_max : ℝ
  epsilon_max_pos : 0 < epsilon_max
  chart_likelihood_mass : ℝ → ℕ → ℝ
  local_coarea_constant : ℝ
  local_coarea_constant_nonneg : 0 ≤ local_coarea_constant
  chart_likelihood_mass_nonneg : ∀ epsilon i,
    epsilon ∈ Set.Ioc (0 : ℝ) epsilon_max →
      0 ≤ chart_likelihood_mass epsilon i
  /-- This is the actual local nonlinear/COV obligation.  It must be proved
  from the normal chart and the single `geometry.geometric_density`; it is
  not an externally named summable majorant. -/
  local_coarea_bound : ∀ epsilon i,
    epsilon ∈ Set.Ioc (0 : ℝ) epsilon_max →
      chart_likelihood_mass epsilon i ≤
        local_coarea_constant * geometry.allocatedGeometricMass i

namespace NoncompactAtlasDerivedTailCertificate

/-- For a fixed accuracy, choose the chart head first.  The resulting tail
is then controlled for **every** noise level in the certified small positive
window.  The order of quantifiers is intentional and is the usable form for
the fixed-head/local-limit plus adaptive-tail argument. -/
theorem exists_head_uniform_tail_on_smallNoiseWindow
    (certificate : NoncompactAtlasDerivedTailCertificate (Y := Y) mu)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ epsilon ∈ Set.Ioc (0 : ℝ) certificate.epsilon_max,
      ∑' i : ℕ, certificate.chart_likelihood_mass epsilon (i + N) < eta := by
  let Parameter : Type := {epsilon : ℝ // epsilon ∈ Set.Ioc (0 : ℝ) certificate.epsilon_max}
  let contribution : Parameter → ℕ → ℝ :=
    fun epsilon i => certificate.chart_likelihood_mass epsilon.1 i
  have hnonneg : ∀ parameter i, 0 ≤ contribution parameter i := by
    intro parameter i
    exact certificate.chart_likelihood_mass_nonneg parameter.1 i parameter.2
  have hbound : ∀ parameter i,
      contribution parameter i ≤ certificate.local_coarea_constant *
        certificate.geometry.allocatedGeometricMass i := by
    intro parameter i
    exact certificate.local_coarea_bound parameter.1 i parameter.2
  obtain ⟨N, hN⟩ := certificate.geometry.uniformTail_of_local_coarea_bound
    contribution certificate.local_coarea_constant
      certificate.local_coarea_constant_nonneg hnonneg hbound heta
  refine ⟨N, ?_⟩
  intro epsilon hepsilon
  simpa only [contribution] using hN ⟨epsilon, hepsilon⟩

/-- Quantitative form of the certified small-noise chart tail.  For every
chosen finite head and every noise level in the verified small positive
window, the actual finite-noise chart tail is bounded by the same geometric
tail derived from the single intrinsic `G_q` field.  This is the form passed
to full-numerator error estimates; it keeps the selected head visible rather
than hiding it in an existential `eta` statement. -/
theorem chart_likelihood_tail_le_geometric_tail_on_smallNoiseWindow
    (certificate : NoncompactAtlasDerivedTailCertificate (Y := Y) mu)
    {epsilon : ℝ} (hepsilon : epsilon ∈ Set.Ioc (0 : ℝ) certificate.epsilon_max)
    (N : ℕ) :
    ∑' i : ℕ, certificate.chart_likelihood_mass epsilon (i + N) ≤
      certificate.local_coarea_constant *
        ∑' i : ℕ, certificate.geometry.allocatedGeometricMass (i + N) := by
  let Parameter : Type := {epsilon : ℝ // epsilon ∈ Set.Ioc (0 : ℝ) certificate.epsilon_max}
  let contribution : Parameter → ℕ → ℝ :=
    fun epsilon i => certificate.chart_likelihood_mass epsilon.1 i
  have hnonneg : ∀ parameter i, 0 ≤ contribution parameter i := by
    intro parameter i
    exact certificate.chart_likelihood_mass_nonneg parameter.1 i parameter.2
  have hbound : ∀ parameter i,
      contribution parameter i ≤ certificate.local_coarea_constant *
        certificate.geometry.allocatedGeometricMass i := by
    intro parameter i
    exact certificate.local_coarea_bound parameter.1 i parameter.2
  have htail :=
    certificate.geometry.tail_le_allocatedGeometricMassTail_of_local_coarea_bound
      contribution certificate.local_coarea_constant certificate.local_coarea_constant_nonneg
      hnonneg hbound ⟨epsilon, hepsilon⟩ N
  simpa only [contribution] using htail

/-- The actual chart likelihood series is summable on the certified small
positive noise window.  This is derived from the same local coarea bound and
single geometric integral as the tail theorem, not assumed for all noise
levels. -/
theorem chart_likelihood_mass_summable_on_smallNoiseWindow
    (certificate : NoncompactAtlasDerivedTailCertificate (Y := Y) mu)
    {epsilon : ℝ} (hepsilon : epsilon ∈ Set.Ioc (0 : ℝ) certificate.epsilon_max) :
    Summable (fun i : ℕ => certificate.chart_likelihood_mass epsilon i) := by
  have hmass : Summable certificate.geometry.allocatedGeometricMass :=
    certificate.geometry.allocatedGeometricMass_summable
  have hscaled : Summable
      (fun i : ℕ => certificate.local_coarea_constant *
        certificate.geometry.allocatedGeometricMass i) :=
    hmass.mul_left certificate.local_coarea_constant
  exact hscaled.of_nonneg_of_le
    (fun i => certificate.chart_likelihood_mass_nonneg epsilon i hepsilon)
    (fun i => certificate.local_coarea_bound epsilon i hepsilon)

/-- Filter form of
`chart_likelihood_tail_le_geometric_tail_on_smallNoiseWindow`.  The geometric
tail bound is therefore available eventually at positive small noise for any
fixed head. -/
theorem eventually_chart_likelihood_tail_le_geometric_tail
    (certificate : NoncompactAtlasDerivedTailCertificate (Y := Y) mu)
    (N : ℕ) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∑' i : ℕ, certificate.chart_likelihood_mass epsilon (i + N) ≤
        certificate.local_coarea_constant *
          ∑' i : ℕ, certificate.geometry.allocatedGeometricMass (i + N) := by
  filter_upwards [Ioc_mem_nhdsGT certificate.epsilon_max_pos] with epsilon hepsilon
  exact certificate.chart_likelihood_tail_le_geometric_tail_on_smallNoiseWindow hepsilon N

/-- Eventually-at-small-noise summability of the actual chart likelihood
series.  This is the exact summability hypothesis expected by
`actualCountableHeadTailReassembly_eventuallySummable`. -/
theorem eventually_chart_likelihood_mass_summable
    (certificate : NoncompactAtlasDerivedTailCertificate (Y := Y) mu) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      Summable (fun i : ℕ => certificate.chart_likelihood_mass epsilon i) := by
  filter_upwards [Ioc_mem_nhdsGT certificate.epsilon_max_pos] with epsilon hepsilon
  exact certificate.chart_likelihood_mass_summable_on_smallNoiseWindow hepsilon

/-- The same tail statement in genuine small-noise filter form.  No new
analytic estimate is needed: `Ioc (0, epsilon_max]` is a neighbourhood of
zero from the right, so the uniform chart calculation above is automatically
eventual at positive small noise. -/
theorem exists_head_then_eventually_tail_small
    (certificate : NoncompactAtlasDerivedTailCertificate (Y := Y) mu)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∑' i : ℕ, certificate.chart_likelihood_mass epsilon (i + N) < eta := by
  obtain ⟨N, hN⟩ := certificate.exists_head_uniform_tail_on_smallNoiseWindow heta
  refine ⟨N, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT certificate.epsilon_max_pos] with epsilon hepsilon
  exact hN epsilon hepsilon

/-- The literal complement comes from the same certificate's actual forward
map and low-energy cover.  It is therefore independent of how the charts are
enumerated and of the finite head selected for the tail. -/
theorem rescaled_literalComplement_tendsto_zero
    (certificate : NoncompactAtlasDerivedTailCertificate (Y := Y) mu)
    [BorelSpace Y] [IsProbabilityMeasure mu] (normal_dimension : ℕ) :
    Tendsto
      (rescaledAtlasOutsideLikelihoodMass mu certificate.geometry.forward
        certificate.geometry.target certificate.geometry.atlas normal_dimension)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  exact certificate.geometry.rescaled_literalComplement_tendsto_zero normal_dimension

/-- The literal atlas exterior has vanishing **normalized posterior** mass
once a genuine local normal calculation has supplied an eventual lower bound
for the full evidence.  This is deliberately separate from the unnormalised
rescaled estimate above: a Gaussian energy gap alone never licenses division
by the evidence.  In particular, the theorem introduces neither a proxy
complement mass nor a global denominator field; its only new hypothesis is
the actual eventual evidence inequality needed for posterior normalization. -/
theorem literalComplement_posteriorWeight_tendsto_zero_of_eventual_evidence
    (certificate : NoncompactAtlasDerivedTailCertificate (Y := Y) mu)
    [BorelSpace Y] [IsProbabilityMeasure mu]
    {evidenceFloor : ℝ} (hevidenceFloor : 0 < evidenceFloor) (normal_dimension : ℕ)
    (hevidence : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      evidenceFloor * epsilon ^ normal_dimension ≤
        energyGapEvidence mu
          (residualEnergy certificate.geometry.forward certificate.geometry.target) epsilon) :
    Tendsto
      (fun epsilon : ℝ => energyGapPosteriorRegionWeight mu
        (residualEnergy certificate.geometry.forward certificate.geometry.target) epsilon
        (atlasOutside certificate.geometry.atlas))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  exact energyGapPosteriorRegionWeight_tendsto_zero_of_eventual_evidence mu
    (measurable_residualEnergy certificate.geometry.forward_measurable
      certificate.geometry.target)
    (residualEnergy_nonneg certificate.geometry.forward certificate.geometry.target)
    certificate.geometry.energy_radius_pos hevidenceFloor normal_dimension
    (atlasOutside certificate.geometry.atlas)
    (measurableSet_atlasOutside certificate.geometry.atlas certificate.geometry.atlas_measurable)
    certificate.geometry.energy_radius_le_on_atlasOutside hevidence

/-- Final noncompact bookkeeping package: derive an `N`-then-`epsilon`
chart tail from one geometric integral and, separately, decay of the real
uncovered likelihood.  It intentionally does not claim the fixed-head
limits, evidence lower bound, or posterior-law normalization. -/
theorem headTail_and_literalComplement_decay
    (certificate : NoncompactAtlasDerivedTailCertificate (Y := Y) mu)
    [BorelSpace Y] [IsProbabilityMeasure mu] (normal_dimension : ℕ)
    {eta : ℝ} (heta : 0 < eta) :
    (∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∑' i : ℕ, certificate.chart_likelihood_mass epsilon (i + N) < eta) ∧
      Tendsto
        (rescaledAtlasOutsideLikelihoodMass mu certificate.geometry.forward
          certificate.geometry.target certificate.geometry.atlas normal_dimension)
        (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  ⟨certificate.exists_head_then_eventually_tail_small heta,
    certificate.rescaled_literalComplement_tendsto_zero normal_dimension⟩

/-- Global posterior-tightness bookkeeping for a countable noncompact atlas.
The first component is the uniform `N`-then-small-noise tail obtained from
one integrable geometric field.  The second is the real posterior mass of
the literal exterior.  The two conclusions have distinct inputs: local COV
provides the chart bound, low-level coverage provides the energy gap, and a
finite-head calculation provides the evidence lower bound.  Keeping all
three visible prevents a summable atlas envelope from being mistaken for a
posterior-law proof. -/
theorem headTail_and_posteriorLiteralComplement_decay_of_eventual_evidence
    (certificate : NoncompactAtlasDerivedTailCertificate (Y := Y) mu)
    [BorelSpace Y] [IsProbabilityMeasure mu]
    {eta evidenceFloor : ℝ} (heta : 0 < eta) (hevidenceFloor : 0 < evidenceFloor)
    (normal_dimension : ℕ)
    (hevidence : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      evidenceFloor * epsilon ^ normal_dimension ≤
        energyGapEvidence mu
          (residualEnergy certificate.geometry.forward certificate.geometry.target) epsilon) :
    (∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∑' i : ℕ, certificate.chart_likelihood_mass epsilon (i + N) < eta) ∧
      Tendsto
        (fun epsilon : ℝ => energyGapPosteriorRegionWeight mu
          (residualEnergy certificate.geometry.forward certificate.geometry.target) epsilon
          (atlasOutside certificate.geometry.atlas))
        (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  ⟨certificate.exists_head_then_eventually_tail_small heta,
    certificate.literalComplement_posteriorWeight_tendsto_zero_of_eventual_evidence
      hevidenceFloor normal_dimension hevidence⟩

/-- Exact evidence reassembly is retained alongside the tail result.  This
prevents a later theorem from silently discarding the uncovered region before
the preceding literal-complement theorem has been applied. -/
theorem evidence_eq_tsum_allocated_add_literalComplement
    (certificate : NoncompactAtlasDerivedTailCertificate (Y := Y) mu)
    [BorelSpace Y] [IsProbabilityMeasure mu] {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    energyGapEvidence mu
      (residualEnergy certificate.geometry.forward certificate.geometry.target) epsilon =
      (∑' i, ∫ x in certificate.geometry.allocatedCell i,
        energyGapLikelihood
          (residualEnergy certificate.geometry.forward certificate.geometry.target) epsilon x ∂mu) +
      ∫ x in atlasOutside certificate.geometry.atlas,
        energyGapLikelihood
          (residualEnergy certificate.geometry.forward certificate.geometry.target) epsilon x ∂mu := by
  exact certificate.geometry.evidence_eq_tsum_allocated_add_literalComplement hepsilon

end NoncompactAtlasDerivedTailCertificate

end

end VPSP.P1NoncompactAtlasDerivedTail

namespace VPSP.P1NoncompactAtlasDerivedTail.NoncompactAtlasDerivedTailCertificate

#print axioms exists_head_uniform_tail_on_smallNoiseWindow
#print axioms chart_likelihood_tail_le_geometric_tail_on_smallNoiseWindow
#print axioms chart_likelihood_mass_summable_on_smallNoiseWindow
#print axioms eventually_chart_likelihood_tail_le_geometric_tail
#print axioms eventually_chart_likelihood_mass_summable
#print axioms exists_head_then_eventually_tail_small
#print axioms rescaled_literalComplement_tendsto_zero
#print axioms literalComplement_posteriorWeight_tendsto_zero_of_eventual_evidence
#print axioms headTail_and_literalComplement_decay
#print axioms headTail_and_posteriorLiteralComplement_decay_of_eventual_evidence
#print axioms evidence_eq_tsum_allocated_add_literalComplement

end VPSP.P1NoncompactAtlasDerivedTail.NoncompactAtlasDerivedTailCertificate
