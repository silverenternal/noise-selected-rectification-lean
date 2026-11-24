import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Finite common physical-tube refinement obstruction

Even with one global product coordinate and a compact common zero-fibre core,
two source-valid normal windows need not admit an exact reassembly by
normal-saturated pieces over pairwise-disjoint, single-use base pieces.

This is a finite set-theoretic countermodel.  It is not an NSR-S instance and
does not rule out a derived enlarged tube, a bounded-multiplicity charge
calculation, or an independently controlled remainder.
-/

namespace VPSP.G1_2CommonPhysicalTubeRefinementCountermodel20260915

open Set

noncomputable section

/-- The common tangent interval. -/
def T : Set ℝ := Ioo (-1) 1

/-- The first certified normal window. -/
def N0 : Set ℝ := Ioo (-2) 2

/-- The second certified normal window; neither window contains the other. -/
def N1 : Set ℝ := Ioo (-3) 1

/-- Two source-valid product chart domains in one common coordinate. -/
def U0 : Set (ℝ × ℝ) := T ×ˢ N0
def U1 : Set (ℝ × ℝ) := T ×ˢ N1

/-- A bounded near-level band for the model residual `F(t,n) = n`. -/
def nearLevel : Set (ℝ × ℝ) := univ ×ˢ Ioo (-3) 3

/-- A literal compact zero-fibre core common to both chart sources. -/
def core : Set (ℝ × ℝ) := ({(0, 0)} : Set (ℝ × ℝ))

/-- The displayed common zero-fibre core is compact. -/
theorem isCompact_core : IsCompact core := by
  simp [core]

/-- The positive-normal witness belongs to the first source and near level. -/
theorem positive_witness_mem_source_head :
    (0, (3 / 2 : ℝ)) ∈ (U0 ∪ U1) ∩ nearLevel := by
  constructor
  · left
    constructor <;> norm_num [T, N0]
  · constructor <;> norm_num [nearLevel]

/-- The negative-normal witness belongs to the second source and near level. -/
theorem negative_witness_mem_source_head :
    (0, (-5 / 2 : ℝ)) ∈ (U0 ∪ U1) ∩ nearLevel := by
  constructor
  · right
    constructor <;> norm_num [T, N1]
  · constructor <;> norm_num [nearLevel]

/-- The compact core really lies in both finite source domains. -/
theorem core_subset_inter_sources : core ⊆ U0 ∩ U1 := by
  intro x hx
  rw [mem_singleton_iff.mp hx]
  constructor <;> constructor <;> norm_num [core, T, N0, N1]

/--
No disjoint single-use split of the common tangent base can reassemble the
near-level source head while keeping each saturated piece inside its certified
source normal window.  The contradiction uses the same tangent point `0` at
the two normal tails which require different source windows.
-/
theorem no_single_use_source_valid_saturated_reassembly
    (B0 B1 : Set ℝ) (hdisjoint : Disjoint B0 B1) :
    ¬ ((U0 ∪ U1) ∩ nearLevel ⊆ (B0 ×ˢ N0) ∪ (B1 ×ˢ N1)) := by
  intro hreassemble
  have hp : (0, (3 / 2 : ℝ)) ∈ (B0 ×ˢ N0) ∪ (B1 ×ˢ N1) :=
    hreassemble positive_witness_mem_source_head
  have hB0 : (0 : ℝ) ∈ B0 := by
    rcases hp with hp | hp
    · exact hp.1
    · exfalso
      norm_num [N1] at hp
  have hn : (0, (-5 / 2 : ℝ)) ∈ (B0 ×ˢ N0) ∪ (B1 ×ˢ N1) :=
    hreassemble negative_witness_mem_source_head
  have hB1 : (0 : ℝ) ∈ B1 := by
    rcases hn with hn | hn
    · exfalso
      norm_num [N0] at hn
    · exact hn.1
  exact Set.disjoint_left.1 hdisjoint hB0 hB1

end

end VPSP.G1_2CommonPhysicalTubeRefinementCountermodel20260915

#print axioms VPSP.G1_2CommonPhysicalTubeRefinementCountermodel20260915.positive_witness_mem_source_head
#print axioms VPSP.G1_2CommonPhysicalTubeRefinementCountermodel20260915.negative_witness_mem_source_head
#print axioms VPSP.G1_2CommonPhysicalTubeRefinementCountermodel20260915.isCompact_core
#print axioms VPSP.G1_2CommonPhysicalTubeRefinementCountermodel20260915.core_subset_inter_sources
#print axioms VPSP.G1_2CommonPhysicalTubeRefinementCountermodel20260915.no_single_use_source_valid_saturated_reassembly
