import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Positive-measure boundary obstruction for single-use finite-head charge

This is a finite set-theoretic countermodel strengthening the point-witness
obstruction in `G1_2CommonPhysicalTubeRefinementCountermodel20260915`.
For every tangent point in a positive-measure interval, two source-valid
normal tails force that point into both source base pieces.  Hence a
pairwise-disjoint single-use allocation cannot reassemble the finite source
head, even after discarding null boundary sets.  This is an abstract model,
not an NSR-S instance; it does not exclude a derived enlarged tube or a
bounded-multiplicity charge route.
-/

namespace VPSP.G1_2NonnegligibleBoundaryCountermodel20260918

open Set MeasureTheory
noncomputable section

/-- Positive-measure tangent base on which both source windows are forced. -/
def forcedBase : Set ℝ := Ioo (-1) 1

/-- Two certified source normal windows with opposite tails. -/
def N0 : Set ℝ := Ioo (-2) 2
def N1 : Set ℝ := Ioo (-3) 1

def U0 : Set (ℝ × ℝ) := forcedBase ×ˢ N0
def U1 : Set (ℝ × ℝ) := forcedBase ×ˢ N1

def nearLevel : Set (ℝ × ℝ) := univ ×ˢ Ioo (-3) 3

/-- The forced tangent set has strictly positive Lebesgue measure. -/
theorem forcedBase_volume : volume forcedBase = 2 := by
  rw [forcedBase, Real.volume_Ioo]
  norm_num

/-- Every tangent point is forced into both allocated bases. -/
theorem forced_base_subset_inter
    (B0 B1 : Set ℝ) (hdisjoint : Disjoint B0 B1)
    (hreassemble : (U0 ∪ U1) ∩ nearLevel ⊆
      (B0 ×ˢ N0) ∪ (B1 ×ˢ N1)) :
    forcedBase ⊆ B0 ∩ B1 := by
  intro t ht
  have ht' : (-1 : ℝ) < t ∧ t < 1 := by simpa [forcedBase] using ht
  have hp : (t, (3 / 2 : ℝ)) ∈ (B0 ×ˢ N0) ∪ (B1 ×ˢ N1) := by
    apply hreassemble
    constructor
    · left
      exact ⟨⟨ht'.1, ht'.2⟩, by norm_num [N0]⟩
    · exact ⟨by simp, by norm_num⟩
  have hB0 : t ∈ B0 := by
    rcases hp with hp | hp
    · exact hp.1
    · exfalso
      norm_num [N1] at hp
  have hn : (t, (-5 / 2 : ℝ)) ∈ (B0 ×ˢ N0) ∪ (B1 ×ˢ N1) := by
    apply hreassemble
    constructor
    · right
      exact ⟨⟨ht'.1, ht'.2⟩, by norm_num [N1]⟩
    · exact ⟨by simp, by norm_num⟩
  have hB1 : t ∈ B1 := by
    rcases hn with hn | hn
    · exfalso
      norm_num [N0] at hn
    · exact hn.1
  exact ⟨hB0, hB1⟩

/-- Positive-measure forcing contradicts any single-use disjoint allocation. -/
theorem no_single_use_reassembly_even_after_null_boundary
    (B0 B1 : Set ℝ) (hdisjoint : Disjoint B0 B1) :
    ¬ ((U0 ∪ U1) ∩ nearLevel ⊆
      (B0 ×ˢ N0) ∪ (B1 ×ˢ N1)) := by
  intro h
  have hsubset := forced_base_subset_inter B0 B1 hdisjoint h
  have hnonempty : forcedBase.Nonempty := by
    refine ⟨0, ?_⟩
    exact ⟨by norm_num, by norm_num⟩
  rcases hnonempty with ⟨t, ht⟩
  exact Set.disjoint_left.1 hdisjoint (hsubset ht).1 (hsubset ht).2

/-- The obstruction remains if one only asks for a null exceptional boundary:
  the forced base has volume `2`, hence is not null. -/
theorem exists_forcedBase_outside_null (E : Set ℝ) (hE : volume E = 0) :
    ∃ t, t ∈ forcedBase ∧ t ∉ E := by
  by_contra h
  push_neg at h
  have hsub : forcedBase ⊆ E := by
    intro t ht
    exact h t ht
  have hz : volume forcedBase = 0 := measure_mono_null hsub hE
  rw [forcedBase_volume] at hz
  norm_num at hz

theorem forcedBase_not_aeNull : volume forcedBase ≠ 0 := by
  rw [forcedBase_volume]
  norm_num

end
end VPSP.G1_2NonnegligibleBoundaryCountermodel20260918

#print axioms VPSP.G1_2NonnegligibleBoundaryCountermodel20260918.forcedBase_volume
#print axioms VPSP.G1_2NonnegligibleBoundaryCountermodel20260918.forced_base_subset_inter
#print axioms VPSP.G1_2NonnegligibleBoundaryCountermodel20260918.no_single_use_reassembly_even_after_null_boundary
#print axioms VPSP.G1_2NonnegligibleBoundaryCountermodel20260918.exists_forcedBase_outside_null
#print axioms VPSP.G1_2NonnegligibleBoundaryCountermodel20260918.forcedBase_not_aeNull
