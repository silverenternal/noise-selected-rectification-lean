import Research.NoiseSelectedRectification.P1EnergyGapPosteriorTail
import Research.NoiseSelectedRectification.P1GeneralFiniteNormalTwoScaleAssembly

/-!
# Literal energy-atlas complement and reassembly

This module supplies the missing global geometry-to-reassembly bridge for an
actual residual map.  A countable measurable atlas is allocated by least
index, but the portion outside its literal union is never supplied as a mass
field.  Instead, low-energy coverage of the real residual sublevel set
derives an energy gap on that concrete outside set.  The existing Gaussian
energy-gap theorem then controls its actual likelihood integral and posterior
mass.

The allocation statements are independent of any chart budget.  They give
the exact countable reassembly that the two-scale theorems require, while the
separate local chart geometry remains responsible for its own allocated-tail
bound.
-/

namespace VPSP.P1ActualEnergyAtlasReassembly

open Filter Topology MeasureTheory Set
open VPSP.P1EnergyGapComplement
open VPSP.P1EnergyGapPosteriorTail
open VPSP.P1CountableGeneralFiniteNormalTubeMass
open VPSP.P1GeneralFiniteNormalTube

noncomputable section

variable {X Y : Type*} [MeasurableSpace X]
  [NormedAddCommGroup Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The genuine squared residual energy of an observation map, with no
chartwise surrogate. -/
def residualEnergy (forward : X → Y) (target : Y) (x : X) : ℝ :=
  ‖forward x - target‖ ^ 2

/-- The literal union of a countable atlas. -/
def atlasUnion (atlas : ℕ → Set X) : Set X :=
  ⋃ i, atlas i

/-- The literal region not covered by that atlas. -/
def atlasOutside (atlas : ℕ → Set X) : Set X :=
  (atlasUnion atlas)ᶜ

/-- Canonical least-index allocation of an overlapping atlas. -/
def allocatedAtlasCell (atlas : ℕ → Set X) (i : ℕ) : Set X :=
  atlas i \ ⋃ j ∈ Finset.range i, atlas j

/-- The allocated cells with index at least `N`; this is the physical tail
set before any summability argument is applied. -/
def allocatedAtlasTailUnion (atlas : ℕ → Set X) (N : ℕ) : Set X :=
  ⋃ i, allocatedAtlasCell atlas (i + N)

/-- Actual likelihood mass of the literal outside region, rescaled by a
specified finite normal power.  This is a derived integral, not a structure
field. -/
def rescaledAtlasOutsideLikelihoodMass
    (mu : Measure X) (forward : X → Y) (target : Y)
    (atlas : ℕ → Set X) (q : ℕ) (epsilon : ℝ) : ℝ :=
  (∫ x in atlasOutside atlas,
      energyGapLikelihood (residualEnergy forward target) epsilon x ∂mu) /
    epsilon ^ q

omit [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y] in
theorem residualEnergy_nonneg (forward : X → Y) (target : Y) (x : X) :
    0 ≤ residualEnergy forward target x := by
  unfold residualEnergy
  positivity

theorem measurable_residualEnergy {forward : X → Y} (hforward : Measurable forward)
    (target : Y) :
    Measurable (residualEnergy forward target) := by
  unfold residualEnergy
  fun_prop

theorem measurableSet_atlasUnion (atlas : ℕ → Set X)
    (hatlas : ∀ i, MeasurableSet (atlas i)) :
    MeasurableSet (atlasUnion atlas) := by
  unfold atlasUnion
  exact MeasurableSet.iUnion hatlas

theorem measurableSet_atlasOutside (atlas : ℕ → Set X)
    (hatlas : ∀ i, MeasurableSet (atlas i)) :
    MeasurableSet (atlasOutside atlas) :=
  (measurableSet_atlasUnion atlas hatlas).compl

omit [MeasurableSpace X] in
theorem allocatedAtlasCell_subset (atlas : ℕ → Set X) (i : ℕ) :
    allocatedAtlasCell atlas i ⊆ atlas i := by
  intro x hx
  exact hx.1

omit [MeasurableSpace X] in
theorem allocatedAtlasCell_pairwise_disjoint (atlas : ℕ → Set X) :
    Pairwise (Function.onFun Disjoint (allocatedAtlasCell atlas)) := by
  classical
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  change x ∈ atlas i ∧ x ∉ ⋃ k ∈ Finset.range i, atlas k at hxi
  change x ∈ atlas j ∧ x ∉ ⋃ k ∈ Finset.range j, atlas k at hxj
  rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
  · exact hxj.2 (Set.mem_iUnion.2 ⟨i,
      Set.mem_iUnion.2 ⟨Finset.mem_range.2 hij_lt, hxi.1⟩⟩)
  · exact hxi.2 (Set.mem_iUnion.2 ⟨j,
      Set.mem_iUnion.2 ⟨Finset.mem_range.2 hji_lt, hxj.1⟩⟩)

omit [MeasurableSpace X] in
theorem iUnion_allocatedAtlasCell_eq_atlasUnion (atlas : ℕ → Set X) :
    (⋃ i, allocatedAtlasCell atlas i) = atlasUnion atlas := by
  classical
  apply Set.Subset.antisymm
  · exact Set.iUnion_mono fun i => allocatedAtlasCell_subset atlas i
  · intro x hx
    rcases Set.mem_iUnion.1 hx with ⟨i, hxi⟩
    let exists_index : ∃ k : ℕ, x ∈ atlas k := ⟨i, hxi⟩
    let m : ℕ := Nat.find exists_index
    refine Set.mem_iUnion.2 ⟨m, ?_⟩
    constructor
    · exact Nat.find_spec exists_index
    · intro hprevious
      rcases Set.mem_iUnion.1 hprevious with ⟨k, hprevious⟩
      rcases Set.mem_iUnion.1 hprevious with ⟨hk, hxk⟩
      exact (not_le_of_gt (Finset.mem_range.1 hk))
        (Nat.find_min' exists_index hxk)

theorem measurableSet_allocatedAtlasCell (atlas : ℕ → Set X)
    (hatlas : ∀ i, MeasurableSet (atlas i)) (i : ℕ) :
    MeasurableSet (allocatedAtlasCell atlas i) := by
  unfold allocatedAtlasCell
  exact (hatlas i).diff <|
    Finset.measurableSet_biUnion (Finset.range i) (fun j _ => hatlas j)

omit [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y] in
/-- Literal low-energy coverage implies a genuine residual barrier outside
the atlas.  This is the geometric premise that cannot be replaced by a tail
budget. -/
theorem residualEnergy_ge_of_lowEnergyCovered
    (forward : X → Y) (target : Y) (atlas : ℕ → Set X) {delta : ℝ}
    (hcover : ∀ x, residualEnergy forward target x ≤ delta → x ∈ atlasUnion atlas) :
    ∀ x ∈ atlasOutside atlas, delta ≤ residualEnergy forward target x := by
  intro x hx
  change x ∉ atlasUnion atlas at hx
  by_contra hgap
  exact hx (hcover x (le_of_not_ge hgap))

/-- Exact allocated-atlas reassembly of the true likelihood on the covered
region.  No summability assumption is supplied: integrability of the real
probability-prior likelihood is enough for the countable integral theorem. -/
theorem integralOn_atlasUnion_eq_tsum_allocatedEnergyLikelihood
    (mu : Measure X) [IsProbabilityMeasure mu]
    (forward : X → Y) (target : Y) (atlas : ℕ → Set X)
    (hforward : Measurable forward) (hatlas : ∀ i, MeasurableSet (atlas i))
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ x in atlasUnion atlas,
        energyGapLikelihood (residualEnergy forward target) epsilon x ∂mu) =
      ∑' i, ∫ x in allocatedAtlasCell atlas i,
        energyGapLikelihood (residualEnergy forward target) epsilon x ∂mu := by
  have henergy : Measurable (residualEnergy forward target) :=
    measurable_residualEnergy hforward target
  have hintegrable : Integrable
      (energyGapLikelihood (residualEnergy forward target) epsilon) mu :=
    integrable_energyGapLikelihood mu henergy (residualEnergy_nonneg forward target) hepsilon
  have hallocated_integrable : IntegrableOn
      (energyGapLikelihood (residualEnergy forward target) epsilon)
      (⋃ i, allocatedAtlasCell atlas i) mu := by
    rw [iUnion_allocatedAtlasCell_eq_atlasUnion atlas]
    exact hintegrable.integrableOn
  rw [← iUnion_allocatedAtlasCell_eq_atlasUnion atlas]
  rw [integral_iUnion
    (fun i => measurableSet_allocatedAtlasCell atlas hatlas i)
    (allocatedAtlasCell_pairwise_disjoint atlas) hallocated_integrable]

/-- Complete evidence reassembly: allocated covered-region series plus the
literal uncovered-region integral. -/
theorem energyGapEvidence_eq_tsum_allocated_add_atlasOutside
    (mu : Measure X) [IsProbabilityMeasure mu]
    (forward : X → Y) (target : Y) (atlas : ℕ → Set X)
    (hforward : Measurable forward) (hatlas : ∀ i, MeasurableSet (atlas i))
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    energyGapEvidence mu (residualEnergy forward target) epsilon =
      (∑' i, ∫ x in allocatedAtlasCell atlas i,
        energyGapLikelihood (residualEnergy forward target) epsilon x ∂mu) +
      ∫ x in atlasOutside atlas,
        energyGapLikelihood (residualEnergy forward target) epsilon x ∂mu := by
  have henergy : Measurable (residualEnergy forward target) :=
    measurable_residualEnergy hforward target
  have hintegrable : Integrable
      (energyGapLikelihood (residualEnergy forward target) epsilon) mu :=
    integrable_energyGapLikelihood mu henergy (residualEnergy_nonneg forward target) hepsilon
  unfold energyGapEvidence
  calc
    ∫ x, energyGapLikelihood (residualEnergy forward target) epsilon x ∂mu =
        (∫ x in atlasUnion atlas,
          energyGapLikelihood (residualEnergy forward target) epsilon x ∂mu) +
        ∫ x in (atlasUnion atlas)ᶜ,
          energyGapLikelihood (residualEnergy forward target) epsilon x ∂mu :=
      (integral_add_compl (measurableSet_atlasUnion atlas hatlas) hintegrable).symm
    _ = (∑' i, ∫ x in allocatedAtlasCell atlas i,
          energyGapLikelihood (residualEnergy forward target) epsilon x ∂mu) +
        ∫ x in atlasOutside atlas,
          energyGapLikelihood (residualEnergy forward target) epsilon x ∂mu := by
      rw [integralOn_atlasUnion_eq_tsum_allocatedEnergyLikelihood
        mu forward target atlas hforward hatlas hepsilon]
      rfl

/-- A literal low-energy cover gives super-polynomial decay of the actual
uncovered likelihood mass.  The scaling exponent is arbitrary but finite;
there is no hidden countable envelope. -/
theorem rescaledAtlasOutsideLikelihoodMass_tendsto_zero
    (mu : Measure X) [IsProbabilityMeasure mu]
    (forward : X → Y) (target : Y) (atlas : ℕ → Set X)
    (hforward : Measurable forward) (hatlas : ∀ i, MeasurableSet (atlas i))
    {delta : ℝ} (hdelta : 0 < delta)
    (hcover : ∀ x, residualEnergy forward target x ≤ delta → x ∈ atlasUnion atlas)
    (q : ℕ) :
    Tendsto (rescaledAtlasOutsideLikelihoodMass mu forward target atlas q)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have henergy : Measurable (residualEnergy forward target) :=
    measurable_residualEnergy hforward target
  have hgap := residualEnergy_ge_of_lowEnergyCovered forward target atlas hcover
  have htail := rescaled_energyGap_tail_tendsto_zero hdelta q
  apply squeeze_zero'
    (by
      filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
      unfold rescaledAtlasOutsideLikelihoodMass
      exact div_nonneg
        (integral_nonneg_of_ae
          (ae_restrict_of_ae (ae_of_all mu fun x =>
            energyGapLikelihood_nonneg (residualEnergy forward target) epsilon x)))
        (pow_pos hepsilon _).le)
    ?_ htail
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  unfold rescaledAtlasOutsideLikelihoodMass
  exact div_le_div_of_nonneg_right
    (setIntegral_energyGapLikelihood_le_gapExponential mu henergy
      (residualEnergy_nonneg forward target) hepsilon (atlasOutside atlas)
      (measurableSet_atlasOutside atlas hatlas) hgap)
    (pow_pos hepsilon _).le

/-- Uniform-in-head form required by the two-scale assembly.  The displayed
term is independent of `N` because it is the one literal atlas outside set,
not a head-dependent proxy. -/
theorem rescaledAtlasOutsideLikelihoodMass_twoScale_uniform
    (mu : Measure X) [IsProbabilityMeasure mu]
    (forward : X → Y) (target : Y) (atlas : ℕ → Set X)
    (hforward : Measurable forward) (hatlas : ∀ i, MeasurableSet (atlas i))
    {delta : ℝ} (hdelta : 0 < delta)
    (hcover : ∀ x, residualEnergy forward target x ≤ delta → x ∈ atlasUnion atlas)
    (q : ℕ) :
    ∀ eta : ℝ, 0 < eta → ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ _N : ℕ,
      |rescaledAtlasOutsideLikelihoodMass mu forward target atlas q epsilon| < eta := by
  intro eta heta
  have htail := rescaledAtlasOutsideLikelihoodMass_tendsto_zero
    mu forward target atlas hforward hatlas hdelta hcover q
  have hnear := (Metric.tendsto_nhds.mp htail) eta heta
  filter_upwards [hnear] with epsilon hepsilon N
  simpa [Real.dist_eq] using hepsilon

/-- The normalized actual posterior mass outside a literal low-energy atlas
vanishes once the independently derived local evidence floor is available. -/
theorem atlasOutside_posteriorWeight_tendsto_zero
    (mu : Measure X) [IsProbabilityMeasure mu]
    (forward : X → Y) (target : Y) (atlas : ℕ → Set X)
    (hforward : Measurable forward) (hatlas : ∀ i, MeasurableSet (atlas i))
    {delta evidenceFloor : ℝ} (hdelta : 0 < delta) (hevidenceFloor : 0 < evidenceFloor)
    (hcover : ∀ x, residualEnergy forward target x ≤ delta → x ∈ atlasUnion atlas)
    (q : ℕ)
    (hevidence : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      evidenceFloor * epsilon ^ q ≤
        energyGapEvidence mu (residualEnergy forward target) epsilon) :
    Tendsto (fun epsilon : ℝ =>
      energyGapPosteriorRegionWeight mu (residualEnergy forward target) epsilon
        (atlasOutside atlas))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply energyGapPosteriorRegionWeight_tendsto_zero_of_eventual_evidence
    mu (measurable_residualEnergy hforward target)
    (residualEnergy_nonneg forward target) hdelta hevidenceFloor q
    (atlasOutside atlas) (measurableSet_atlasOutside atlas hatlas)
    (residualEnergy_ge_of_lowEnergyCovered forward target atlas hcover) hevidence

/-- Direct specialization to the existing arbitrary finite-normal chart
images.  It uses their existing least-index allocation rather than creating a
parallel atlas representation. -/
theorem generalFiniteNormal_energyGapEvidence_eq_tsum_allocatedChartImage_add_outside
    {G : Type*} [NormedAddCommGroup G] {p q : ℕ}
    (data : CountableGeneralFiniteNormalTubeData (G := G) p q)
    (mu : Measure (GeneralFiniteNormalCoordinate p q)) [IsProbabilityMeasure mu]
    (forward : GeneralFiniteNormalCoordinate p q → Y) (target : Y)
    (hforward : Measurable forward)
    (himages : ∀ i, MeasurableSet (chartImage data i))
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    energyGapEvidence mu (residualEnergy forward target) epsilon =
      (∑' i, ∫ x in allocatedChartImage data i,
        energyGapLikelihood (residualEnergy forward target) epsilon x ∂mu) +
      ∫ x in (⋃ i, chartImage data i)ᶜ,
        energyGapLikelihood (residualEnergy forward target) epsilon x ∂mu := by
  simpa only [atlasUnion, atlasOutside, allocatedAtlasCell, allocatedChartImage] using
    (energyGapEvidence_eq_tsum_allocated_add_atlasOutside
      mu forward target (chartImage data) hforward himages hepsilon)

/-- The literal outside term for the existing GeneralFiniteNormal chart
family satisfies the uniform-in-head requirement of the two-scale assembly
as soon as that actual chart union covers the low residual sublevel set. -/
theorem generalFiniteNormal_rescaledOutside_twoScale_uniform
    {G : Type*} [NormedAddCommGroup G] {p q : ℕ}
    (data : CountableGeneralFiniteNormalTubeData (G := G) p q)
    (mu : Measure (GeneralFiniteNormalCoordinate p q)) [IsProbabilityMeasure mu]
    (forward : GeneralFiniteNormalCoordinate p q → Y) (target : Y)
    (hforward : Measurable forward)
    (himages : ∀ i, MeasurableSet (chartImage data i))
    {delta : ℝ} (hdelta : 0 < delta)
    (hcover : ∀ x, residualEnergy forward target x ≤ delta → x ∈ ⋃ i, chartImage data i)
    (r : ℕ) :
    ∀ eta : ℝ, 0 < eta → ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ _N : ℕ,
      |(∫ x in (⋃ i, chartImage data i)ᶜ,
        energyGapLikelihood (residualEnergy forward target) epsilon x ∂mu) /
        epsilon ^ r| < eta := by
  simpa only [rescaledAtlasOutsideLikelihoodMass, atlasOutside, atlasUnion] using
    (rescaledAtlasOutsideLikelihoodMass_twoScale_uniform
      mu forward target (chartImage data) hforward himages hdelta hcover r)

end

end VPSP.P1ActualEnergyAtlasReassembly

#print axioms VPSP.P1ActualEnergyAtlasReassembly.iUnion_allocatedAtlasCell_eq_atlasUnion
#print axioms VPSP.P1ActualEnergyAtlasReassembly.energyGapEvidence_eq_tsum_allocated_add_atlasOutside
#print axioms VPSP.P1ActualEnergyAtlasReassembly.rescaledAtlasOutsideLikelihoodMass_tendsto_zero
#print axioms VPSP.P1ActualEnergyAtlasReassembly.atlasOutside_posteriorWeight_tendsto_zero
#print axioms VPSP.P1ActualEnergyAtlasReassembly.generalFiniteNormal_energyGapEvidence_eq_tsum_allocatedChartImage_add_outside
#print axioms VPSP.P1ActualEnergyAtlasReassembly.generalFiniteNormal_rescaledOutside_twoScale_uniform
