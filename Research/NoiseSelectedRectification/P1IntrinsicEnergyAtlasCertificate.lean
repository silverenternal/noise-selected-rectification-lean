import Research.NoiseSelectedRectification.P1ActualEnergyAtlasReassembly
import Research.NoiseSelectedRectification.P1GeneralFiniteNormalUniformTightness

/-!
# Intrinsic geometry certificate for a literal countable energy atlas

This file packages the *geometric* inputs for the existing actual-atlas
reassembly theorem.  It deliberately has no `Summable` field and no stored
complement-mass field: spectral chart geometry derives the allocated tail,
while a literal low-energy cover derives decay of the actual uncovered set.
-/

namespace VPSP.P1IntrinsicEnergyAtlasCertificate

open Filter Topology MeasureTheory Set
open scoped BigOperators
open VPSP.P1ActualEnergyAtlasReassembly
open VPSP.P1CountableGeneralFiniteNormalTubeMass
open VPSP.P1EnergyGapComplement
open VPSP.P1EnergyGapPosteriorTail
open VPSP.P1FiniteNormalGaussianMass
open VPSP.P1GeneralFiniteNormalTube
open VPSP.P1GeneralFiniteNormalIntrinsicBudget
open VPSP.P1GeneralFiniteNormalTwoScaleAssembly
open VPSP.P1GeneralFiniteNormalUniformTightness

noncomputable section

variable {G Y : Type*} [NormedAddCommGroup G]
  [NormedAddCommGroup Y] [MeasurableSpace Y]

/-- The product of the chartwise normal slopes.  When the slopes are the
normal singular values, this is the chart's `J_perp` factor. -/
def normalJacobianFactor {p q : ℕ}
    (data : CountableGeneralFiniteNormalTubeData (G := G) p q) (i : ℕ) : ℝ :=
  ∏ k, data.normalScale i k

/-- The prior-weighted chart volume appearing in the local normal envelope. -/
def priorWeightedChartVolume {p q : ℕ}
    (data : CountableGeneralFiniteNormalTubeData (G := G) p q) (i : ℕ) : ℝ :=
  ∫ s : FiniteTangentCoordinate p, data.tangential i s ∂volume

/-- A checkable noncompact-atlas geometry package.

`data` contains actual chart maps, derivatives, normal quadratic control and
one ambient likelihood.  This certificate adds only the geometric decay of
the prior-weighted chart volumes, a verified normal window radius, measurable
images, and a literal cover of the actual low-residual sublevel set.  In
particular, it stores neither a summability assertion nor a complement mass.
The least-index allocation proves the needed overlap handling from the chart
images themselves. -/
structure IntrinsicEnergyAtlasGeometryCertificate {p q : ℕ} where
  data : CountableGeneralFiniteNormalTubeData (G := G) p q
  depth : ℕ → ℝ
  depth_dominates_index : ∀ i : ℕ, (i : ℝ) ≤ depth i
  decay : ℝ
  decay_pos : 0 < decay
  volume_amplitude : ℝ
  volume_amplitude_nonneg : 0 ≤ volume_amplitude
  /-- A verified Euclidean radius of the normal chart domain. -/
  normal_radius : ℕ → ℝ
  normal_radius_pos : ∀ i, 0 < normal_radius i
  normal_window : ∀ i n, n ∈ data.normalSet i → ‖n‖ ≤ normal_radius i
  /-- Spectral `J_perp`-weighted decay of the actual prior-weighted chart
  volume.  The right side retains the product of chartwise normal scales. -/
  prior_weighted_volume_le : ∀ i,
    priorWeightedChartVolume data i ≤
      volume_amplitude * Real.exp (-decay * depth i) * normalJacobianFactor data i
  forward : GeneralFiniteNormalCoordinate p q → Y
  target : Y
  forward_measurable : Measurable forward
  chartImage_measurable : ∀ i, MeasurableSet (chartImage data i)
  energy_radius : ℝ
  energy_radius_pos : 0 < energy_radius
  /-- A literal, pointwise cover of the real residual-energy sublevel set. -/
  low_energy_covered : ∀ x,
    residualEnergy forward target x ≤ energy_radius → x ∈ ⋃ i, chartImage data i

namespace IntrinsicEnergyAtlasGeometryCertificate

/-- The certificate's normal Jacobian is strictly positive; this is derived
from the positive chartwise normal scales, not inserted as a determinant
regularizer. -/
theorem normalJacobianFactor_pos {p q : ℕ}
    (certificate : IntrinsicEnergyAtlasGeometryCertificate (G := G) (Y := Y) (p := p) (q := q))
    (i : ℕ) :
    0 < normalJacobianFactor certificate.data i := by
  unfold normalJacobianFactor
  exact Finset.prod_pos fun k _ => certificate.data.normalScale_pos i k

/-- The declared normal radius really bounds every coordinate in the chart
domain.  It is preserved explicitly in the certificate, rather than replaced
by a hidden compactness assumption. -/
theorem normal_window_bounded {p q : ℕ}
    (certificate : IntrinsicEnergyAtlasGeometryCertificate (G := G) (Y := Y) (p := p) (q := q))
    (i : ℕ) :
    ∀ n ∈ certificate.data.normalSet i, ‖n‖ ≤ certificate.normal_radius i := by
  intro n hn
  exact certificate.normal_window i n hn

/-- The certificate retains both pieces of local normal geometry on the
declared radius window: the coordinate lies in the verified radius and its
residual controls the anisotropic normal quadratic energy. -/
theorem normal_window_and_energy {p q : ℕ}
    (certificate : IntrinsicEnergyAtlasGeometryCertificate (G := G) (Y := Y) (p := p) (q := q))
    (i : ℕ) (s : FiniteTangentCoordinate p) (hs : s ∈ certificate.data.tangentSet i)
    (n : FiniteNormalCoordinate q) (hn : n ∈ certificate.data.normalSet i) :
    ‖n‖ ≤ certificate.normal_radius i ∧
      ∑ k, (certificate.data.normalScale i k / 2) ^ 2 * n k ^ 2 ≤
        ‖certificate.data.residual i s n‖ ^ 2 :=
  ⟨certificate.normal_window_bounded i n hn,
    certificate.data.normal_energy i s hs n hn⟩

/-- Convert the direct `J_perp`-weighted volume condition into the existing
spectral geometry regime.  This is a transparent adapter: it supplies no
new bound and no summability field. -/
def toSpectralGeneralFiniteNormalGeometryRegime {p q : ℕ}
    (certificate : IntrinsicEnergyAtlasGeometryCertificate (G := G) (Y := Y) (p := p) (q := q)) :
    SpectralGeneralFiniteNormalGeometryRegime certificate.data where
  depth := certificate.depth
  depth_dominates_index := certificate.depth_dominates_index
  decay := certificate.decay
  decay_pos := certificate.decay_pos
  amplitude := certificate.volume_amplitude
  amplitude_nonneg := certificate.volume_amplitude_nonneg
  tangential_integral_le_spectral_decay := by
    intro i
    simpa only [priorWeightedChartVolume, normalJacobianFactor] using
      certificate.prior_weighted_volume_le i

/-- Canonical least-index allocation eliminates chart overlap at the set
level.  No overlap multiplicity or partition of unity is a certificate field. -/
theorem allocatedChartImage_pairwise_disjoint {p q : ℕ}
    (certificate : IntrinsicEnergyAtlasGeometryCertificate (G := G) (Y := Y) (p := p) (q := q)) :
    Pairwise (Function.onFun Disjoint (allocatedChartImage certificate.data)) :=
  VPSP.P1CountableGeneralFiniteNormalTubeMass.allocatedChartImage_pairwise_disjoint certificate.data

/-- The intrinsic spectral decay and actual `J_perp` factors derive the
uniform-in-positive-noise allocated-atlas tail. -/
theorem uniformRescaledAllocatedAtlasTail {p q : ℕ}
    (certificate : IntrinsicEnergyAtlasGeometryCertificate (G := G) (Y := Y) (p := p) (q := q)) :
    UniformRescaledAllocatedAtlasTail certificate.data := by
  exact uniformRescaledAllocatedAtlasTail_of_spectralGeneralFiniteNormalGeometryRegime
    certificate.data certificate.toSpectralGeneralFiniteNormalGeometryRegime

/-- Literal low-energy coverage produces a genuine residual-energy barrier on
the actual complement of the chart union. -/
theorem residualEnergy_ge_on_atlasOutside {p q : ℕ}
    (certificate : IntrinsicEnergyAtlasGeometryCertificate (G := G) (Y := Y) (p := p) (q := q)) :
    ∀ x ∈ atlasOutside (chartImage certificate.data),
      certificate.energy_radius ≤ residualEnergy certificate.forward certificate.target x := by
  exact residualEnergy_ge_of_lowEnergyCovered certificate.forward certificate.target
    (chartImage certificate.data) certificate.low_energy_covered

/-- The literal chart-union complement has super-polynomial likelihood decay,
uniformly in the finite-head index used by the two-scale assembly. -/
theorem rescaledAtlasOutsideLikelihoodMass_twoScale_uniform {p q : ℕ}
    (certificate : IntrinsicEnergyAtlasGeometryCertificate (G := G) (Y := Y) (p := p) (q := q))
    (mu : Measure (GeneralFiniteNormalCoordinate p q)) [IsProbabilityMeasure mu] [BorelSpace Y]
    (r : ℕ) :
    ∀ eta : ℝ, 0 < eta → ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ _N : ℕ,
      |(∫ x in (⋃ i, chartImage certificate.data i)ᶜ,
        energyGapLikelihood (residualEnergy certificate.forward certificate.target) epsilon x ∂mu) /
        epsilon ^ r| < eta := by
  exact generalFiniteNormal_rescaledOutside_twoScale_uniform certificate.data mu
    certificate.forward certificate.target certificate.forward_measurable
    certificate.chartImage_measurable certificate.energy_radius_pos
    certificate.low_energy_covered r

/-- Exact evidence reassembly into actual allocated chart contributions plus
the literal uncovered region.  The disjoint allocation and the complement
are derived from the certificate's real chart images. -/
theorem energyGapEvidence_eq_tsum_allocated_add_outside {p q : ℕ}
    (certificate : IntrinsicEnergyAtlasGeometryCertificate (G := G) (Y := Y) (p := p) (q := q))
    (mu : Measure (GeneralFiniteNormalCoordinate p q)) [IsProbabilityMeasure mu] [BorelSpace Y]
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    energyGapEvidence mu (residualEnergy certificate.forward certificate.target) epsilon =
      (∑' i, ∫ x in allocatedChartImage certificate.data i,
        energyGapLikelihood (residualEnergy certificate.forward certificate.target) epsilon x ∂mu) +
      ∫ x in (⋃ i, chartImage certificate.data i)ᶜ,
        energyGapLikelihood (residualEnergy certificate.forward certificate.target) epsilon x ∂mu := by
  exact generalFiniteNormal_energyGapEvidence_eq_tsum_allocatedChartImage_add_outside
    certificate.data mu certificate.forward certificate.target certificate.forward_measurable
    certificate.chartImage_measurable hepsilon

/-- The two missing global estimates are jointly derived from one intrinsic
geometry certificate: the allocated atlas is uniformly tight and the real
near-level complement vanishes after every finite normal rescaling. -/
theorem allocatedTail_and_literalComplement_decay {p q : ℕ}
    (certificate : IntrinsicEnergyAtlasGeometryCertificate (G := G) (Y := Y) (p := p) (q := q))
    (mu : Measure (GeneralFiniteNormalCoordinate p q)) [IsProbabilityMeasure mu] [BorelSpace Y]
    (r : ℕ) :
    UniformRescaledAllocatedAtlasTail certificate.data ∧
      (∀ eta : ℝ, 0 < eta → ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ _N : ℕ,
        |(∫ x in (⋃ i, chartImage certificate.data i)ᶜ,
          energyGapLikelihood (residualEnergy certificate.forward certificate.target) epsilon x ∂mu) /
          epsilon ^ r| < eta) :=
  ⟨certificate.uniformRescaledAllocatedAtlasTail,
    certificate.rescaledAtlasOutsideLikelihoodMass_twoScale_uniform mu r⟩

end IntrinsicEnergyAtlasGeometryCertificate

end

end VPSP.P1IntrinsicEnergyAtlasCertificate

namespace VPSP.P1IntrinsicEnergyAtlasCertificate.IntrinsicEnergyAtlasGeometryCertificate

#print axioms normalJacobianFactor_pos
#print axioms uniformRescaledAllocatedAtlasTail
#print axioms rescaledAtlasOutsideLikelihoodMass_twoScale_uniform
#print axioms allocatedTail_and_literalComplement_decay

end VPSP.P1IntrinsicEnergyAtlasCertificate.IntrinsicEnergyAtlasGeometryCertificate
