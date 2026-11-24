import Research.NoiseSelectedRectification.P2N3FiniteHeadComplementAssembly20260926
import Research.NoiseSelectedRectification.P2NSRSPhysicalMajorant

/-!
# Physical `Spec` to finite-head omitted-tail caller

This file supplies the smallest bridge from a `PhysicalMajorant.Spec` to the
finite-head/cemetery assembly.  A `Spec` gives a uniform normalized tail for
subcells.  The observable remainder still has to be bounded by that tail; this
is kept as an explicit caller hypothesis.
-/
namespace VPSP.P2N3SpecFiniteHeadTailCaller20260926

open Filter MeasureTheory Topology
open scoped BigOperators ENNReal
open VPSP.P2NSRSPhysicalMajorant
open VPSP.P1StratifiedTaggedPosteriorLaw

noncomputable section

/-- A physical observable remainder is dominated by the normalized `Spec`
tail.  The `ofReal` wrapper makes the real-valued omitted term compatible with
an `ENNReal` tail; nonnegativity is explicit because no observable estimate is
inferred from `Spec` alone. -/
structure OmittedTailCertificate
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [Countable ℕ]
    {μ : Measure X} {S : Set X} {g : ℝ → X → ℝ≥0∞}
    {ownerMass : ℕ → ℝ≥0∞} {profileScale : ℝ → ℝ≥0∞}
    (P : Spec μ S g ownerMass profileScale)
    (E : ℝ → ℕ → Set X)
    (omitted : (X → ℝ) → Finset ℕ → ℝ → ℝ) : Prop where
  subset_cell : ∀ ε, 0 < ε → ε < P.epsilonMax → ∀ i, E ε i ⊆ P.cell i
  bound : ∀ (test : X → ℝ) (_ : IsUnitBoundedLipschitz test)
      (H : Finset ℕ) (ε : ℝ),
      0 < ε → ε < P.epsilonMax →
      0 ≤ omitted test H ε ∧
      ENNReal.ofReal (omitted test H ε) ≤
        ∑' i : {i // i ∉ H},
          ∫⁻ x, g ε x / profileScale ε ∂μ.restrict (E ε i)

/-- Every `Spec`-compatible omitted term has a common finite head, eventually
in the positive small-noise filter.  This is the direct caller-facing bridge;
all observable-to-tail work is in `OmittedTailCertificate.bound`. -/
theorem exists_finset_eventually_omitted_lt_of_spec
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    {μ : Measure X} {S : Set X} {g : ℝ → X → ℝ≥0∞}
    {ownerMass : ℕ → ℝ≥0∞} {profileScale : ℝ → ℝ≥0∞}
    (P : Spec μ S g ownerMass profileScale)
    (E : ℝ → ℕ → Set X)
    (omitted : (X → ℝ) → Finset ℕ → ℝ → ℝ)
    (cert : OmittedTailCertificate P E omitted)
    (test : X → ℝ) (htest : IsUnitBoundedLipschitz test)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ H : Finset ℕ,
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), omitted test H ε < δ := by
  obtain ⟨H, htail⟩ := exists_finset_uniform_normalized_tail_lt
    P E cert.subset_cell (δ := ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
  refine ⟨H, ?_⟩
  have hsmall_nhds : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), ε < P.epsilonMax :=
    eventually_lt_nhds P.epsilonMax_pos
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < P.epsilonMax :=
    (eventually_nhdsWithin_iff.mpr (by
      filter_upwards [hsmall_nhds] with ε hε
      exact fun _ => hε))
  filter_upwards [hsmall, self_mem_nhdsWithin] with ε hεsmall hεpos
  have hε : 0 < ε := hεpos
  · have htailε := htail ε hε hεsmall
    have hbound := cert.bound test htest H ε hε hεsmall
    have hne : (∑' i : {i // i ∉ H},
        ∫⁻ x, g ε x / profileScale ε ∂μ.restrict (E ε i)) ≠ ∞ := by
      have hle := htailε.le
      exact ne_top_of_le_ne_top (by
        exact ENNReal.ofReal_ne_top) hle
    have hδtop : ENNReal.ofReal δ ≠ ∞ := ENNReal.ofReal_ne_top
    have hto : (ENNReal.ofReal (omitted test H ε)).toReal ≤
        (∑' i : {i // i ∉ H},
          ∫⁻ x, g ε x / profileScale ε ∂μ.restrict (E ε i)).toReal :=
      ENNReal.toReal_mono hne hbound.2
    have hleft : (ENNReal.ofReal (omitted test H ε)).toReal = omitted test H ε :=
      ENNReal.toReal_ofReal hbound.1
    have hright :
        (∑' i : {i // i ∉ H},
          ∫⁻ x, g ε x / profileScale ε ∂μ.restrict (E ε i)).toReal < δ := by
      have := (ENNReal.toReal_lt_toReal hne hδtop).mpr htailε
      simpa [ENNReal.toReal_ofReal hδ.le] using this
    have hto' : omitted test H ε ≤
        (∑' i : {i // i ∉ H},
          ∫⁻ x, g ε x / profileScale ε ∂μ.restrict (E ε i)).toReal := by
      simpa [hleft] using hto
    exact lt_of_le_of_lt hto' hright

end
end VPSP.P2N3SpecFiniteHeadTailCaller20260926

#print axioms VPSP.P2N3SpecFiniteHeadTailCaller20260926.exists_finset_eventually_omitted_lt_of_spec
