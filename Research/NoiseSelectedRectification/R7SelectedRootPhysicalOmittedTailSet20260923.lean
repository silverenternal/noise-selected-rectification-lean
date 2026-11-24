import Research.NoiseSelectedRectification.R7SelectedRootPhysicalHeadCandidate20260923

/-!
# Literal selected-root omitted physical tail

The complement of the selected-root head is not silently identified with a
square-coordinate tail: it also contains the square-map branch fibre `x=0`.
For nonnegative cutoffs that fibre is the only extra piece, and its physical
raw mass is zero.  This module records the resulting exact physical-set and
physical-mass bridge.  It deliberately does not claim the remaining Fubini
and two-branch COV identification with the equation-(49) *integral*.
-/
namespace VPSP.R7SelectedRootPhysicalOmittedTailSet20260923

open MeasureTheory Set
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7SelectedRootPhysicalHeadCandidate20260923
noncomputable section

/-- The literal physical part above a square-coordinate cutoff. -/
def r7SelectedRootPhysicalTail (T : ℕ → ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  {z | T n < z.1 ^ 2}

lemma measurableSet_r7SelectedRootPhysicalTail (T : ℕ → ℝ) (n : ℕ) :
    MeasurableSet (r7SelectedRootPhysicalTail T n) := by
  unfold r7SelectedRootPhysicalTail
  exact measurableSet_lt measurable_const (measurable_fst.pow_const (2 : ℕ))

/-- At a nonnegative cutoff the omitted complement consists precisely of the
null square branch and the strict physical square tail. -/
theorem selectedRootHead_compl_eq_zeroXFibre_union_tail
    (T : ℕ → ℝ) (n : ℕ) (_hT : 0 ≤ T n) :
    (r7SelectedRootPhysicalHead T n)ᶜ =
      scalarPhysicalZeroXFibre ∪ r7SelectedRootPhysicalTail T n := by
  ext z
  simp only [mem_compl_iff, mem_union, mem_setOf_eq,
    r7SelectedRootPhysicalHead, scalarPhysicalZeroXFibre,
    r7SelectedRootPhysicalTail]
  constructor
  · rintro h
    by_cases hx : z.1 = 0
    · exact Or.inl hx
    · right
      have hsquare : 0 < z.1 ^ 2 := sq_pos_of_ne_zero hx
      by_contra htail
      have hle : z.1 ^ 2 ≤ T n := le_of_not_gt htail
      exact h ⟨hsquare, hle⟩
  · rintro (hx | htail)
    · intro hhead
      rw [hx] at hhead
      norm_num at hhead
    · intro hhead
      exact (not_lt_of_ge hhead.2) htail

/-- The null square branch and the strict tail are disjoint when the cutoff is
nonnegative. -/
lemma disjoint_zeroXFibre_tail (T : ℕ → ℝ) (n : ℕ) (hT : 0 ≤ T n) :
    Disjoint scalarPhysicalZeroXFibre (r7SelectedRootPhysicalTail T n) := by
  rw [Set.disjoint_left]
  intro z hz0 hztail
  change z.1 = 0 at hz0
  change T n < z.1 ^ 2 at hztail
  rw [hz0] at hztail
  exact (not_lt_of_ge hT) (by simpa using hztail)

/-- The raw mass omitted by the literal head is exactly the raw mass of its
strict square tail.  This removes the branch fibre from the physical
truncation without treating it as an unproved negligible set. -/
theorem scalarPhysicalRawMeasure_selectedRootHead_compl_eq_tail
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) (hT : 0 ≤ T n) :
    scalarPhysicalRawMeasure L beta (r7SelectedRootPhysicalHead T n)ᶜ =
      scalarPhysicalRawMeasure L beta (r7SelectedRootPhysicalTail T n) := by
  rw [selectedRootHead_compl_eq_zeroXFibre_union_tail T n hT]
  rw [measure_union (disjoint_zeroXFibre_tail T n hT)
    (measurableSet_r7SelectedRootPhysicalTail T n)]
  rw [scalarPhysicalRawMeasure_zeroXFibre, zero_add]

/-- The normalized posterior has the identical literal set decomposition;
the branch fibre is null before normalization as well. -/
theorem scalarPhysicalPosteriorMeasure_selectedRootHead_compl_eq_tail
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) (hT : 0 ≤ T n) :
    scalarPhysicalPosteriorMeasure L beta (r7SelectedRootPhysicalHead T n)ᶜ =
      scalarPhysicalPosteriorMeasure L beta (r7SelectedRootPhysicalTail T n) := by
  rw [selectedRootHead_compl_eq_zeroXFibre_union_tail T n hT]
  rw [measure_union (disjoint_zeroXFibre_tail T n hT)
    (measurableSet_r7SelectedRootPhysicalTail T n)]
  rw [scalarPhysicalPosteriorMeasure_zeroXFibre, zero_add]

end
end VPSP.R7SelectedRootPhysicalOmittedTailSet20260923

#print axioms VPSP.R7SelectedRootPhysicalOmittedTailSet20260923.selectedRootHead_compl_eq_zeroXFibre_union_tail
#print axioms VPSP.R7SelectedRootPhysicalOmittedTailSet20260923.scalarPhysicalRawMeasure_selectedRootHead_compl_eq_tail
#print axioms VPSP.R7SelectedRootPhysicalOmittedTailSet20260923.scalarPhysicalPosteriorMeasure_selectedRootHead_compl_eq_tail
