import Research.NoiseSelectedRectification.P1ActualEnergyAtlasReassembly
import Research.NoiseSelectedRectification.P1GqIntrinsicCellTail

/-!
# One-integral countable tail and literal-complement bridge

This is the global bookkeeping layer needed after local coarea/normal-chart
estimates have been proved.  It accepts one nonnegative integrable geometric
field on the **allocated** atlas cells; it never accepts a `Summable`
branch-envelope or a stored complement mass.

The local analytic theorem must provide the `local_coarea_bound` below from
the actual chart map, its normal Jacobian, and the displayed geometric field.
The low-energy coverage condition is independent: it is what turns the
literal complement into an energy-gap tail.  Thus a finite geometric
integral cannot silently substitute for near-level coverage.
-/

namespace VPSP.P1SingleIntegralEnergyAtlasBridge

open Filter Topology MeasureTheory Set
open scoped BigOperators
open VPSP.P1ActualEnergyAtlasReassembly
open VPSP.P1EnergyGapComplement
open VPSP.P1EnergyGapPosteriorTail
open VPSP.P1GqIntrinsicCellTail

noncomputable section

variable {X Y : Type*} [MeasurableSpace X]
  [NormedAddCommGroup Y] [MeasurableSpace Y]
  {mu : Measure X}

/-- The global hypotheses that are genuinely independent after local
normal/coarea analysis.  `geometric_density` is one displayed `G_q`-type
integrand on the allocated cells.  In particular, this structure contains no
field of type `Summable _` and no complement-mass field. -/
structure SingleIntegralEnergyAtlasCertificate (mu : Measure X) where
  atlas : ℕ → Set X
  atlas_measurable : ∀ i, MeasurableSet (atlas i)
  geometric_density : X → ℝ
  geometric_density_nonneg : ∀ᵐ x ∂mu, 0 ≤ geometric_density x
  geometric_density_integrable : Integrable geometric_density mu
  forward : X → Y
  target : Y
  forward_measurable : Measurable forward
  energy_radius : ℝ
  energy_radius_pos : 0 < energy_radius
  /-- A literal residual-sublevel cover, not a phrase such as “tails are
  negligible”.  It is the independently verifiable no-escaped-near-level
  condition for this particular atlas. -/
  low_energy_covered : ∀ x,
    residualEnergy forward target x ≤ energy_radius → x ∈ atlasUnion atlas

namespace SingleIntegralEnergyAtlasCertificate

/-- The true disjoint cells used to allocate an overlapping atlas. -/
def allocatedCell (certificate : SingleIntegralEnergyAtlasCertificate (Y := Y) mu) (i : ℕ) :
    Set X :=
  allocatedAtlasCell certificate.atlas i

/-- The actual geometric mass assigned to one allocated chart.  This is an
integral of one field, rather than a branchwise majorant supplied by a caller. -/
def allocatedGeometricMass
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Y) mu) (i : ℕ) : ℝ :=
  intrinsicGqCellMass mu certificate.geometric_density certificate.allocatedCell i

theorem allocatedCell_measurable
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Y) mu) (i : ℕ) :
    MeasurableSet (certificate.allocatedCell i) := by
  exact measurableSet_allocatedAtlasCell certificate.atlas certificate.atlas_measurable i

theorem allocatedCell_pairwise_disjoint
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Y) mu) :
    Pairwise (Function.onFun Disjoint certificate.allocatedCell) := by
  exact allocatedAtlasCell_pairwise_disjoint certificate.atlas

/-- Finite mass of one integrable geometric field derives the countable chart
summability needed later.  There is no branchwise `Summable` premise. -/
theorem allocatedGeometricMass_summable
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Y) mu) :
    Summable certificate.allocatedGeometricMass := by
  exact summable_intrinsicGqCellMass mu certificate.geometric_density
    certificate.allocatedCell certificate.allocatedCell_measurable
      certificate.allocatedCell_pairwise_disjoint certificate.geometric_density_integrable

theorem allocatedGeometricMass_nonneg
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Y) mu) (i : ℕ) :
    0 ≤ certificate.allocatedGeometricMass i := by
  exact intrinsicGqCellMass_nonneg mu certificate.geometric_density
    certificate.allocatedCell i certificate.geometric_density_nonneg

/-- The derived geometric tail goes to zero.  This is the exact replacement
for adding a free `Summable envelope` hypothesis to a posterior-law theorem. -/
theorem allocatedGeometricMass_tail_tendsto_zero
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Y) mu) :
    Tendsto (fun N : ℕ => ∑' i : ℕ, certificate.allocatedGeometricMass (i + N))
      atTop (𝓝 0) := by
  exact tendsto_intrinsicGqCellMass_tail_zero mu certificate.geometric_density
    certificate.allocatedCell certificate.allocatedCell_measurable
      certificate.allocatedCell_pairwise_disjoint certificate.geometric_density_integrable

/-- A local normal/coarea estimate converts the one geometric integral into
a uniform countable tail for the actual chart contributions.  The local bound
is an explicit argument because it must be proved from the chart map; this
bridge never fabricates it. -/
theorem uniformTail_of_local_coarea_bound
    {Parameter : Type*}
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Y) mu)
    (contribution : Parameter → ℕ → ℝ) (constant : ℝ)
    (hconstant_nonneg : 0 ≤ constant)
    (hcontribution_nonneg : ∀ parameter i, 0 ≤ contribution parameter i)
    (local_coarea_bound : ∀ parameter i,
      contribution parameter i ≤ constant * certificate.allocatedGeometricMass i)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ parameter,
      ∑' i : ℕ, contribution parameter (i + N) < eta := by
  exact uniformTail_of_intrinsicGqCellMass_bound mu certificate.geometric_density
    certificate.allocatedCell certificate.allocatedCell_measurable
      certificate.allocatedCell_pairwise_disjoint certificate.geometric_density_integrable
      certificate.geometric_density_nonneg contribution constant hconstant_nonneg
      hcontribution_nonneg local_coarea_bound heta

/-- Quantitative tail form of `uniformTail_of_local_coarea_bound`.  For any
chosen head, the actual chart tail is bounded by the same single geometric
tail used by the eventual `N`-then-`epsilon` argument.  This theorem is the
form needed by numerator error estimates: it keeps the selected `N` visible
instead of hiding it inside an existential tolerance statement. -/
theorem tail_le_allocatedGeometricMassTail_of_local_coarea_bound
    {Parameter : Type*}
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Y) mu)
    (contribution : Parameter → ℕ → ℝ) (constant : ℝ)
    (_hconstant_nonneg : 0 ≤ constant)
    (hcontribution_nonneg : ∀ parameter i, 0 ≤ contribution parameter i)
    (local_coarea_bound : ∀ parameter i,
      contribution parameter i ≤ constant * certificate.allocatedGeometricMass i)
    (parameter : Parameter) (N : ℕ) :
    ∑' i : ℕ, contribution parameter (i + N) ≤
      constant * ∑' i : ℕ, certificate.allocatedGeometricMass (i + N) := by
  have hmass : Summable certificate.allocatedGeometricMass :=
    certificate.allocatedGeometricMass_summable
  have hmass_tail : Summable
      (fun i : ℕ => certificate.allocatedGeometricMass (i + N)) :=
    (summable_nat_add_iff N).2 hmass
  have hscaled_mass_tail : Summable
      (fun i : ℕ => constant * certificate.allocatedGeometricMass (i + N)) :=
    hmass_tail.mul_left constant
  have hcontribution_tail : Summable (fun i : ℕ => contribution parameter (i + N)) :=
    hscaled_mass_tail.of_nonneg_of_le
      (fun i => hcontribution_nonneg parameter (i + N))
      (fun i => local_coarea_bound parameter (i + N))
  calc
    ∑' i : ℕ, contribution parameter (i + N) ≤
        ∑' i : ℕ, constant * certificate.allocatedGeometricMass (i + N) :=
      hcontribution_tail.tsum_le_tsum
        (fun i => local_coarea_bound parameter (i + N)) hscaled_mass_tail
    _ = constant * ∑' i : ℕ, certificate.allocatedGeometricMass (i + N) := by
      exact hmass_tail.tsum_mul_left constant

/-- The literal complement has a genuine residual-energy gap, derived from
the certificate's near-level cover. -/
theorem energy_radius_le_on_atlasOutside
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Y) mu) :
    ∀ x ∈ atlasOutside certificate.atlas,
      certificate.energy_radius ≤ residualEnergy certificate.forward certificate.target x := by
  exact residualEnergy_ge_of_lowEnergyCovered certificate.forward certificate.target
    certificate.atlas certificate.low_energy_covered

/-- The uncovered contribution is the real likelihood integral over the
literal atlas complement.  The low-energy cover derives its decay after any
finite normal rescaling; it is not an assumed numerical remainder. -/
theorem rescaled_literalComplement_tendsto_zero
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Y) mu)
    [BorelSpace Y] [IsProbabilityMeasure mu] (q : ℕ) :
    Tendsto
      (rescaledAtlasOutsideLikelihoodMass mu certificate.forward certificate.target
        certificate.atlas q)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  exact rescaledAtlasOutsideLikelihoodMass_tendsto_zero mu certificate.forward certificate.target
    certificate.atlas certificate.forward_measurable certificate.atlas_measurable
      certificate.energy_radius_pos certificate.low_energy_covered q

/-- The actual evidence has exactly two parts: the allocated chart series
and a literal complement.  This identity is independent of the local coarea
bound and makes clear that tail and complement control solve different
problems. -/
theorem evidence_eq_tsum_allocated_add_literalComplement
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Y) mu)
    [BorelSpace Y] [IsProbabilityMeasure mu] {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    energyGapEvidence mu (residualEnergy certificate.forward certificate.target) epsilon =
      (∑' i, ∫ x in certificate.allocatedCell i,
        energyGapLikelihood (residualEnergy certificate.forward certificate.target) epsilon x ∂mu) +
      ∫ x in atlasOutside certificate.atlas,
        energyGapLikelihood (residualEnergy certificate.forward certificate.target) epsilon x ∂mu := by
  exact energyGapEvidence_eq_tsum_allocated_add_atlasOutside mu certificate.forward
    certificate.target certificate.atlas certificate.forward_measurable
      certificate.atlas_measurable hepsilon

/-- The tail and complement portions of the global proof are both derived
from their stated geometric inputs.  This package intentionally stops short
of posterior-law convergence: fixed-head local limits and an evidence lower
bound are separate analytic conclusions. -/
theorem derivedTail_and_literalComplement_decay
    {Parameter : Type*}
    (certificate : SingleIntegralEnergyAtlasCertificate (Y := Y) mu)
    [BorelSpace Y] [IsProbabilityMeasure mu]
    (contribution : Parameter → ℕ → ℝ) (constant : ℝ)
    (hconstant_nonneg : 0 ≤ constant)
    (hcontribution_nonneg : ∀ parameter i, 0 ≤ contribution parameter i)
    (local_coarea_bound : ∀ parameter i,
      contribution parameter i ≤ constant * certificate.allocatedGeometricMass i)
    (q : ℕ) :
    (∀ eta : ℝ, 0 < eta → ∃ N : ℕ, ∀ parameter,
      ∑' i : ℕ, contribution parameter (i + N) < eta) ∧
      Tendsto
        (rescaledAtlasOutsideLikelihoodMass mu certificate.forward certificate.target
          certificate.atlas q)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  constructor
  · intro eta heta
    exact certificate.uniformTail_of_local_coarea_bound contribution constant
      hconstant_nonneg hcontribution_nonneg local_coarea_bound heta
  · exact certificate.rescaled_literalComplement_tendsto_zero q

end SingleIntegralEnergyAtlasCertificate

end

end VPSP.P1SingleIntegralEnergyAtlasBridge

namespace VPSP.P1SingleIntegralEnergyAtlasBridge.SingleIntegralEnergyAtlasCertificate

#print axioms allocatedGeometricMass_summable
#print axioms allocatedGeometricMass_tail_tendsto_zero
#print axioms uniformTail_of_local_coarea_bound
#print axioms tail_le_allocatedGeometricMassTail_of_local_coarea_bound
#print axioms rescaled_literalComplement_tendsto_zero
#print axioms derivedTail_and_literalComplement_decay

end VPSP.P1SingleIntegralEnergyAtlasBridge.SingleIntegralEnergyAtlasCertificate
