import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Conditional fixed-domain physical-majorant interface

This file specifies a conditional analytic interface without asserting that an
NSR-S skeleton supplies it.  The predicate is deliberately a parameter: a
future theorem must instantiate all fields from the same physical cells used
by numerator and denominator.
-/

namespace VPSP.P2NSRSPhysicalMajorant

open Set MeasureTheory
open scoped ENNReal

noncomputable section

/-- Finite total envelope mass survives one restriction per index. This uses
ENNReal total finiteness, not its automatic `Summable` predicate. -/
theorem restricted_majorant_tsum_ne_top
    {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    {cell E : ι → Set X} {majorant : ι → X → ℝ≥0∞}
    (hfinite : (∑' i, ∫⁻ x, majorant i x ∂μ.restrict (cell i)) ≠ ∞)
    (hE : ∀ i, E i ⊆ cell i) :
    (∑' i, ∫⁻ x, majorant i x ∂μ.restrict (E i)) ≠ ∞ := by
  apply ne_top_of_le_ne_top hfinite
  exact ENNReal.tsum_le_tsum fun i =>
    lintegral_mono' (Measure.restrict_mono (hE i) le_rfl) le_rfl

/-- An a.e.-dominated family on restricted cells also has finite total mass. -/
theorem restricted_dominated_tsum_ne_top
    {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    {cell E : ι → Set X} {majorant f : ι → X → ℝ≥0∞}
    (hfinite : (∑' i, ∫⁻ x, majorant i x ∂μ.restrict (cell i)) ≠ ∞)
    (hE : ∀ i, E i ⊆ cell i)
    (hdom : ∀ i, ∀ᵐ x ∂μ.restrict (E i), f i x ≤ majorant i x) :
    (∑' i, ∫⁻ x, f i x ∂μ.restrict (E i)) ≠ ∞ := by
  apply ne_top_of_le_ne_top (restricted_majorant_tsum_ne_top hfinite hE)
  exact ENNReal.tsum_le_tsum fun i => lintegral_mono_ae (hdom i)

/-- Cellwise budgets aggregate only through their own ENNReal tsum. This is
the safe interface for owner subcell allocations; a single owner mass must
not be substituted for every child budget. -/
theorem restricted_dominated_tsum_le_budget_tsum
    {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    {E : ι → Set X} {f : ι → X → ℝ≥0∞} {budget : ι → ℝ≥0∞}
    (hbound : ∀ i, (∫⁻ x, f i x ∂μ.restrict (E i)) ≤ budget i) :
    (∑' i, ∫⁻ x, f i x ∂μ.restrict (E i)) ≤ ∑' i, budget i := by
  exact ENNReal.tsum_le_tsum hbound

/-- Reusing one positive owner mass for countably many child cells is not a
finite global budget. This is the minimal formal overcounting obstruction. -/
theorem repeated_owner_unit_budget_is_infinite :
    (∑' _ : ℕ, (1 : ℝ≥0∞)) = ∞ := by
  rw [ENNReal.tsum_const]
  simp

/-- A genuinely allocated `(owner, child)` budget aggregates through one
owner mass per owner. This is the interface needed to avoid repeated-owner
overcounting in a countable assembly. -/
theorem product_budget_tsum_le_owner_tsum
    {α J : Type*} [Countable α] [Countable J]
    (budget : α → J → ℝ≥0∞) (ownerMass : α → ℝ≥0∞)
    (hbudget : ∀ a, (∑' j, budget a j) ≤ ownerMass a) :
    (∑' p : α × J, budget p.1 p.2) ≤ ∑' a, ownerMass a := by
  rw [ENNReal.tsum_prod]
  exact ENNReal.tsum_le_tsum hbudget

/-- Finite ENNReal mass yields a genuinely summable real series for the
dominated restricted family. -/
theorem restricted_dominated_toReal_summable
    {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    {cell E : ι → Set X} {majorant f : ι → X → ℝ≥0∞}
    (hfinite : (∑' i, ∫⁻ x, majorant i x ∂μ.restrict (cell i)) ≠ ∞)
    (hE : ∀ i, E i ⊆ cell i)
    (hdom : ∀ i, ∀ᵐ x ∂μ.restrict (E i), f i x ≤ majorant i x) :
    Summable (fun i => (∫⁻ x, f i x ∂μ.restrict (E i)).toReal) :=
  ENNReal.summable_toReal (restricted_dominated_tsum_ne_top hfinite hE hdom)

/-- Choose a finite head from a fixed finite envelope budget before choosing
the parameter. Even the restricted subcells may vary with that parameter. -/
theorem exists_finset_uniform_restricted_tail_lt
    {X ι A : Type*} [MeasurableSpace X] {μ : Measure X}
    {cell : ι → Set X} {E : A → ι → Set X}
    {majorant : ι → X → ℝ≥0∞} {f : A → ι → X → ℝ≥0∞}
    (hfinite : (∑' i, ∫⁻ x, majorant i x ∂μ.restrict (cell i)) ≠ ∞)
    (hE : ∀ a i, E a i ⊆ cell i)
    (hdom : ∀ a i, ∀ᵐ x ∂μ.restrict (E a i), f a i x ≤ majorant i x)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ head : Finset ι, ∀ a,
      (∑' i : {i // i ∉ head}, ∫⁻ x, f a i x ∂μ.restrict (E a i)) < δ := by
  have htendsto := ENNReal.tendsto_tsum_compl_atTop_zero hfinite
  obtain ⟨head, hhead⟩ := (htendsto.eventually (gt_mem_nhds hδ)).exists
  refine ⟨head, fun a => lt_of_le_of_lt ?_ hhead⟩
  apply ENNReal.tsum_le_tsum
  intro i
  exact (lintegral_mono_ae (hdom a i)).trans
    (lintegral_mono' (Measure.restrict_mono (hE a i) le_rfl) le_rfl)

/-- Conditional fixed-domain analytic data for a noise-dependent likelihood.
The normalized majorant is uniform on one common small-noise window. The
`cellBound` remains a hypothesis, not a geometric theorem. Its budget is indexed
by cells and must not repeat a full stratum mass for infinitely many cells.
No NSR-S skeleton, chart, Jacobian, or prior formula is instantiated here. -/
structure Spec
    {X ι : Type*} [MeasurableSpace X] [Countable ι]
    (μ : Measure X) (S : Set X) (g : ℝ → X → ℝ≥0∞)
    (ownerMass : ι → ℝ≥0∞) (profileScale : ℝ → ℝ≥0∞) : Type _ where
  epsilonMax : ℝ
  epsilonMax_pos : 0 < epsilonMax
  scale_pos : ∀ ε, 0 < ε → ε < epsilonMax → 0 < profileScale ε
  scale_finite : ∀ ε, 0 < ε → ε < epsilonMax → profileScale ε ≠ ∞
  cell : ι → Set X
  majorant : ι → X → ℝ≥0∞
  measurable_cell : ∀ i, MeasurableSet (cell i)
  measurable_majorant : ∀ i, AEMeasurable (majorant i) (μ.restrict (cell i))
  pairwise_disjoint : Pairwise (Function.onFun Disjoint cell)
  covers : (⋃ i, cell i) = S
  measurable_g : ∀ ε, 0 < ε → ε < epsilonMax → ∀ i,
    AEMeasurable (g ε) (μ.restrict (cell i))
  dominates : ∀ ε, 0 < ε → ε < epsilonMax → ∀ i,
    ∀ᵐ x ∂μ.restrict (cell i), g ε x / profileScale ε ≤ majorant i x
  summable : (∑' i, ∫⁻ x, majorant i x ∂μ.restrict (cell i)) ≠ ∞
  cellBound : ∀ (ε : ℝ), 0 < ε → ε < epsilonMax → ∀ i,
    ∫⁻ x, g ε x ∂μ.restrict (cell i) ≤ profileScale ε * ownerMass i

/-- The same-cell finite head/tail quantity used by posterior assembly. -/
def allocatedMass
    {X ι : Type*} [MeasurableSpace X] [Countable ι]
    {μ : Measure X} {S : Set X} {g : ℝ → X → ℝ≥0∞}
    {ownerMass : ι → ℝ≥0∞} {profileScale : ℝ → ℝ≥0∞}
    (P : Spec μ S g ownerMass profileScale) : ι → ℝ≥0∞ :=
  fun i => ∫⁻ x, P.majorant i x ∂μ.restrict (P.cell i)

theorem allocatedMass_tsum_ne_top
    {X ι : Type*} [MeasurableSpace X] [Countable ι]
    {μ : Measure X} {S : Set X} {g : ℝ → X → ℝ≥0∞}
    {ownerMass : ι → ℝ≥0∞} {profileScale : ℝ → ℝ≥0∞}
    (P : Spec μ S g ownerMass profileScale) :
    (∑' i, allocatedMass P i) ≠ ∞ := by
  exact P.summable

/-- The conditional cell bound is inherited by every measurable subcell (indeed,
any subset, since restriction measures are monotone).  This is the local
restriction interface needed before a physical-cell estimate can be assembled
globally. -/
theorem lintegral_g_restrict_le_profileScale_mul_ownerMass
    {X ι : Type*} [MeasurableSpace X] [Countable ι]
    {μ : Measure X} {S : Set X} {g : ℝ → X → ℝ≥0∞}
    {ownerMass : ι → ℝ≥0∞} {profileScale : ℝ → ℝ≥0∞}
    (P : Spec μ S g ownerMass profileScale)
    {ε : ℝ} (hε : 0 < ε) (hsmall : ε < P.epsilonMax) (i : ι) {E : Set X} (hE : E ⊆ P.cell i) :
    ∫⁻ x, g ε x ∂μ.restrict E ≤ profileScale ε * ownerMass i := by
  calc
    ∫⁻ x, g ε x ∂μ.restrict E ≤ ∫⁻ x, g ε x ∂μ.restrict (P.cell i) := by
      apply MeasureTheory.lintegral_mono'
      exact MeasureTheory.Measure.restrict_mono_set μ hE
      exact le_rfl
    _ ≤ profileScale ε * ownerMass i := P.cellBound ε hε hsmall i

theorem dominates_restrict
    {X ι : Type*} [MeasurableSpace X] [Countable ι]
    {μ : Measure X} {S : Set X} {g : ℝ → X → ℝ≥0∞}
    {ownerMass : ι → ℝ≥0∞} {profileScale : ℝ → ℝ≥0∞}
    (P : Spec μ S g ownerMass profileScale)
    {ε : ℝ} (hε : 0 < ε) (hsmall : ε < P.epsilonMax)
    (i : ι) {E : Set X} (hE : E ⊆ P.cell i) :
    ∀ᵐ x ∂μ.restrict E, g ε x / profileScale ε ≤ P.majorant i x := by
  exact (P.dominates ε hε hsmall i).filter_mono
    (MeasureTheory.ae_mono (MeasureTheory.Measure.restrict_mono hE le_rfl))

/-- Normalized likelihood masses on arbitrary subcells form a real summable
series, derived from the finite common envelope rather than assumed. -/
theorem normalized_restricted_toReal_summable
    {X ι : Type*} [MeasurableSpace X] [Countable ι]
    {μ : Measure X} {S : Set X} {g : ℝ → X → ℝ≥0∞}
    {ownerMass : ι → ℝ≥0∞} {profileScale : ℝ → ℝ≥0∞}
    (P : Spec μ S g ownerMass profileScale)
    {ε : ℝ} (hε : 0 < ε) (hsmall : ε < P.epsilonMax)
    (E : ι → Set X) (hE : ∀ i, E i ⊆ P.cell i) :
    Summable (fun i => (∫⁻ x, g ε x / profileScale ε ∂μ.restrict (E i)).toReal) :=
  restricted_dominated_toReal_summable P.summable hE
    (fun i => dominates_restrict P hε hsmall i (hE i))

/-- One finite head controls every small-noise normalized tail, even when the
chosen subcell of each common physical cell varies with noise. -/
theorem exists_finset_uniform_normalized_tail_lt
    {X ι : Type*} [MeasurableSpace X] [Countable ι]
    {μ : Measure X} {S : Set X} {g : ℝ → X → ℝ≥0∞}
    {ownerMass : ι → ℝ≥0∞} {profileScale : ℝ → ℝ≥0∞}
    (P : Spec μ S g ownerMass profileScale)
    (E : ℝ → ι → Set X)
    (hE : ∀ ε, 0 < ε → ε < P.epsilonMax → ∀ i, E ε i ⊆ P.cell i)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ head : Finset ι, ∀ ε, 0 < ε → ε < P.epsilonMax →
      (∑' i : {i // i ∉ head},
        ∫⁻ x, g ε x / profileScale ε ∂μ.restrict (E ε i)) < δ := by
  let A := {ε : ℝ // 0 < ε ∧ ε < P.epsilonMax}
  obtain ⟨head, hhead⟩ := exists_finset_uniform_restricted_tail_lt
    (E := fun ε : A => E ε) (f := fun ε : A => fun _ x => g ε x / profileScale ε)
    P.summable (fun ε => hE ε ε.property.1 ε.property.2)
    (fun ε i => dominates_restrict P ε.property.1 ε.property.2 i
      (hE ε ε.property.1 ε.property.2 i)) hδ
  exact ⟨head, fun ε hε hsmall => hhead ⟨ε, hε, hsmall⟩⟩

@[simp] theorem allocatedMass_def
    {X ι : Type*} [MeasurableSpace X] [Countable ι]
    {μ : Measure X} {S : Set X} {g : ℝ → X → ℝ≥0∞}
    {ownerMass : ι → ℝ≥0∞} {profileScale : ℝ → ℝ≥0∞}
    (P : Spec μ S g ownerMass profileScale) (i : ι) :
    allocatedMass P i = ∫⁻ x, P.majorant i x ∂μ.restrict (P.cell i) := rfl

end
end VPSP.P2NSRSPhysicalMajorant

#print axioms VPSP.P2NSRSPhysicalMajorant.Spec
#print axioms VPSP.P2NSRSPhysicalMajorant.allocatedMass_def
#print axioms VPSP.P2NSRSPhysicalMajorant.allocatedMass_tsum_ne_top
#print axioms VPSP.P2NSRSPhysicalMajorant.lintegral_g_restrict_le_profileScale_mul_ownerMass
#print axioms VPSP.P2NSRSPhysicalMajorant.dominates_restrict
#print axioms VPSP.P2NSRSPhysicalMajorant.restricted_majorant_tsum_ne_top
#print axioms VPSP.P2NSRSPhysicalMajorant.restricted_dominated_tsum_ne_top
#print axioms VPSP.P2NSRSPhysicalMajorant.restricted_dominated_tsum_le_budget_tsum
#print axioms VPSP.P2NSRSPhysicalMajorant.repeated_owner_unit_budget_is_infinite
#print axioms VPSP.P2NSRSPhysicalMajorant.product_budget_tsum_le_owner_tsum
#print axioms VPSP.P2NSRSPhysicalMajorant.restricted_dominated_toReal_summable
#print axioms VPSP.P2NSRSPhysicalMajorant.exists_finset_uniform_restricted_tail_lt
#print axioms VPSP.P2NSRSPhysicalMajorant.normalized_restricted_toReal_summable
#print axioms VPSP.P2NSRSPhysicalMajorant.exists_finset_uniform_normalized_tail_lt
