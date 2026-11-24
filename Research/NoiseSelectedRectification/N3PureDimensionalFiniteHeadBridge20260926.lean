import Research.NoiseSelectedRectification.N1PureDimensionalFiniteHeadTail20260925
import Research.NoiseSelectedRectification.P2N3FiniteHeadComplementAssembly20260926

/-!
# Pure-dimensional certified finite-head bridge for N3

The N1 pure-dimensional producer controls an `ENNReal` tail of literal
finite-noise cell masses.  N3's finite-head assembly consumes real-valued
omitted terms.  This file performs only that scalar conversion and retains
all geometric/observable remainder estimates as caller hypotheses.
-/
namespace VPSP.N3PureDimensionalFiniteHeadBridge20260926

open Filter MeasureTheory Set Topology
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.N1JointEnergySafeCertifiedAllocation20260925
open VPSP.N1CertifiedAllocationFiniteNoiseGeometry20260925
open VPSP.P2NSRSIntrinsicGqBudget
open VPSP.N1CertifiedRadiusAnchoredAllocation20260925
open VPSP.N1CertifiedAllocationExactPrincipalProducer20260925
open VPSP.N1PureDimensionalAllocationClosure20260925
open VPSP.N1PureDimensionalFiniteHeadTail20260925

noncomputable section
variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- Real omitted mass associated with the certified pure-dimensional cell tail.
The `toReal` is taken only after the finite `ENNReal` budget has been supplied
by the N1 certificate. -/
def pureDimensionalOmittedMass
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (stratumDim : ι → ℕ)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (owner : ℕ → ι) (H : Finset ℕ) (epsilon : ℝ) : ℝ :=
  (∑' i : {i // i ∉ H},
    certifiedFiniteNoiseMass data hclean prior stratumDim A owner epsilon i).toReal

/-- The N1 uniform finite-head theorem supplies a real-valued omitted term for
all positive noise levels.  No physical image, cell limit, or observable
remainder estimate is inferred here. -/
theorem exists_uniform_pureDimensionalOmittedMass_lt
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (q : ℕ) (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (hne : data.zeroFibre.Nonempty) (stratumDim : ι → ℕ)
    (hdim : HasZeroFibreStratumDimensions data stratumDim)
    (hbudget : HasClosedGridIntrinsicGqBudget q data hclean.1 stratumDim)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (A : CertifiedRadiusAnchoredSliceAllocation data hclean) (owner : ℕ → ι)
      (_hgeometry : HasEnergySafeStrengthenedFiniteNoiseCells data hclean A owner),
      HasExactOwnedPrincipalCells data hclean stratumDim A owner ∧
      ∃ H : Finset ℕ, ∀ {epsilon : ℝ}, 0 < epsilon →
        pureDimensionalOmittedMass hclean prior stratumDim A owner H epsilon < δ := by
  obtain ⟨A, owner, hgeometry, hexact, H, htail⟩ :=
    exists_finset_uniform_certifiedFiniteNoiseMass_tail_lt
      q hclean howner prior hne stratumDim hdim hbudget
      (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
  refine ⟨A, owner, hgeometry, hexact, H, ?_⟩
  intro epsilon hepsilon
  let tail : ℝ≥0∞ := ∑' i : {i // i ∉ H},
    certifiedFiniteNoiseMass data hclean prior stratumDim A owner epsilon i
  have htail_lt : tail < ENNReal.ofReal δ := htail hepsilon
  have hδtop : ENNReal.ofReal δ ≠ ∞ := ENNReal.ofReal_ne_top
  have htail_top : tail ≠ ∞ := ne_top_of_le_ne_top hδtop (le_of_lt htail_lt)
  have hreal : tail.toReal < δ := by
    have h := (ENNReal.toReal_lt_toReal htail_top hδtop).mpr htail_lt
    simpa [ENNReal.toReal_ofReal hδ.le] using h
  exact hreal

/- A small observable-facing adapter: once a scalar mass tail is available,
an explicitly supplied observable domination turns it into the omitted-term
interface used by the BL assembly.  No physical transport is inferred. -/
theorem exists_finset_eventually_observable_omitted_lt_of_mass_tail
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (mass : (X → ℝ) → Finset ℕ → ℝ → ℝ)
    (omitted : (X → ℝ) → Finset ℕ → ℝ → ℝ)
    (hdom : ∀ (test : X → ℝ) (_ : IsUnitBoundedLipschitz test)
      (H : Finset ℕ),
      ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ),
        0 ≤ omitted test H e ∧ omitted test H e ≤ mass test H e)
    (hmass : ∀ (test : X → ℝ) (_ : IsUnitBoundedLipschitz test)
      {δ : ℝ}, 0 < δ → ∃ H : Finset ℕ,
        ∀ e : ℝ, 0 < e → mass test H e < δ) :
    ∀ (test : X → ℝ), IsUnitBoundedLipschitz test → ∀ {δ : ℝ}, 0 < δ →
      ∃ H : Finset ℕ,
        ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), omitted test H e < δ := by
  intro test htest δ hδ
  obtain ⟨H, hmassH⟩ := hmass test htest hδ
  refine ⟨H, ?_⟩
  filter_upwards [hdom test htest H, self_mem_nhdsWithin] with e hbound he
  exact lt_of_le_of_lt hbound.2 (hmassH e he)

/-- Composition of the certified pure-dimensional producer with an explicit
observable-to-mass estimate.  The chosen allocation and finite head are
shared by every bounded-Lipschitz test; the physical estimate is still a
caller hypothesis. -/
theorem exists_uniform_pureDimensional_observable_omitted_lt
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (q : ℕ) (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (hne : data.zeroFibre.Nonempty) (stratumDim : ι → ℕ)
    (hdim : HasZeroFibreStratumDimensions data stratumDim)
    (hbudget : HasClosedGridIntrinsicGqBudget q data hclean.1 stratumDim)
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (omitted : (X → ℝ) → Finset ℕ → ℝ → ℝ)
    (hdom : ∀ (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
      (owner : ℕ → ι) (H : Finset ℕ),
      ∀ (test : X → ℝ), IsUnitBoundedLipschitz test →
        ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ),
          0 ≤ omitted test H e ∧
          omitted test H e ≤ pureDimensionalOmittedMass
            hclean prior stratumDim A owner H e)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
      (owner : ℕ → ι)
      (_hgeometry : HasEnergySafeStrengthenedFiniteNoiseCells data hclean A owner),
      HasExactOwnedPrincipalCells data hclean stratumDim A owner ∧
      ∃ H : Finset ℕ, ∀ (test : X → ℝ), IsUnitBoundedLipschitz test →
        ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), omitted test H e < δ := by
  obtain ⟨A, owner, hgeometry, hexact, H, hmass⟩ :=
    exists_uniform_pureDimensionalOmittedMass_lt
      q hclean howner prior hne stratumDim hdim hbudget hδ
  refine ⟨A, owner, hgeometry, hexact, H, ?_⟩
  intro test htest
  filter_upwards [hdom A owner H test htest, self_mem_nhdsWithin] with e hbound he
  exact lt_of_le_of_lt hbound.2 (hmass he)

end
end VPSP.N3PureDimensionalFiniteHeadBridge20260926

#print axioms VPSP.N3PureDimensionalFiniteHeadBridge20260926.exists_uniform_pureDimensionalOmittedMass_lt
#print axioms VPSP.N3PureDimensionalFiniteHeadBridge20260926.exists_finset_eventually_observable_omitted_lt_of_mass_tail
#print axioms VPSP.N3PureDimensionalFiniteHeadBridge20260926.exists_uniform_pureDimensional_observable_omitted_lt
