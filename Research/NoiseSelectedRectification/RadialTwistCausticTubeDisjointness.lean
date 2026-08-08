import Research.NoiseSelectedRectification.RadialTwistCausticRadiusSummability

/-!
# Quantitative separation of midpoint caustic circles

The midpoint caustic squared radii form one affine lattice.  This file proves
the exact lattice difference and a uniform separation theorem for distinct
physical phases.  Consequently squared-radius tubes narrower than half the
lattice spacing are pairwise disjoint.

This is only the geometric partition needed by a later circle-wise Laplace
sum.  It does not estimate the likelihood outside those tubes and does not
interchange a refresh limit with the infinite circle sum.
-/

namespace VPSP.RadialTwistCausticTubeDisjointness

open Set
open VPSP.RadialTwistCausticRadiusSummability

noncomputable section

/-- Exact difference of two integer-phase caustic squared radii. -/
theorem integerCausticRadiusSq_sub
    {κ : ℝ} (hκ : κ ≠ 0) (m n : ℤ) :
    integerCausticRadiusSq κ n - integerCausticRadiusSq κ m =
      2 * ((n - m : ℤ) : ℝ) * Real.pi / κ := by
  unfold integerCausticRadiusSq
  push_cast
  field_simp [hκ]
  ring

/-- Consecutive integer phases have the same positive squared-radius spacing
when `κ>0`. -/
theorem integerCausticRadiusSq_succ_sub
    {κ : ℝ} (hκ : κ ≠ 0) (n : ℤ) :
    integerCausticRadiusSq κ (n + 1) - integerCausticRadiusSq κ n =
      2 * Real.pi / κ := by
  rw [integerCausticRadiusSq_sub hκ]
  norm_num

/-- Distinct ordered phases are separated by at least one full lattice
spacing.  The statement does not require both radii to be physical. -/
theorem integerCausticRadiusSq_gap
    {κ : ℝ} (hκ : 0 < κ) {m n : ℤ} (hmn : m < n) :
    2 * Real.pi / κ ≤
      integerCausticRadiusSq κ n - integerCausticRadiusSq κ m := by
  rw [integerCausticRadiusSq_sub (ne_of_gt hκ)]
  have hcast : (1 : ℝ) ≤ ((n - m : ℤ) : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ n - m by omega)
  have hscale : 0 ≤ 2 * Real.pi / κ := by positivity
  calc
    2 * Real.pi / κ = (2 * Real.pi / κ) * 1 := by ring
    _ ≤ (2 * Real.pi / κ) * ((n - m : ℤ) : ℝ) :=
      mul_le_mul_of_nonneg_left hcast hscale
    _ = 2 * ((n - m : ℤ) : ℝ) * Real.pi / κ := by ring

/-- Any two distinct integer phases have absolute squared-radius separation
at least `2π/κ`. -/
theorem abs_integerCausticRadiusSq_sub_ge
    {κ : ℝ} (hκ : 0 < κ) {m n : ℤ} (hmn : m ≠ n) :
    2 * Real.pi / κ ≤
      |integerCausticRadiusSq κ n - integerCausticRadiusSq κ m| := by
  rcases lt_or_gt_of_ne hmn with hmn | hnm
  · rw [abs_of_pos]
    · exact integerCausticRadiusSq_gap hκ hmn
    · exact lt_of_lt_of_le (by positivity) (integerCausticRadiusSq_gap hκ hmn)
  · rw [abs_sub_comm, abs_of_pos]
    · exact integerCausticRadiusSq_gap hκ hnm
    · exact lt_of_lt_of_le (by positivity) (integerCausticRadiusSq_gap hκ hnm)

/-- Squared-radius tube around one integer-phase caustic circle. -/
def causticRadiusSqTube (κ δ : ℝ) (n : ℤ) : Set ℝ :=
  Ioo (integerCausticRadiusSq κ n - δ)
    (integerCausticRadiusSq κ n + δ)

/-- Tubes of radius strictly smaller than half the lattice spacing are
pairwise disjoint.  This supplies a non-overlapping circle partition for a
later countable tube integral. -/
theorem disjoint_causticRadiusSqTube
    {κ δ : ℝ} (hκ : 0 < κ)
    (hwidth : 2 * δ < 2 * Real.pi / κ)
    {m n : ℤ} (hmn : m ≠ n) :
    Disjoint (causticRadiusSqTube κ δ m)
      (causticRadiusSqTube κ δ n) := by
  rw [Set.disjoint_left]
  intro R hRm hRn
  have hmLower : integerCausticRadiusSq κ m - δ < R := hRm.1
  have hmUpper : R < integerCausticRadiusSq κ m + δ := hRm.2
  have hnLower : integerCausticRadiusSq κ n - δ < R := hRn.1
  have hnUpper : R < integerCausticRadiusSq κ n + δ := hRn.2
  have hnear :
      |integerCausticRadiusSq κ n - integerCausticRadiusSq κ m| <
        2 * δ := by
    rw [abs_lt]
    constructor <;> linarith
  have hsep := abs_integerCausticRadiusSq_sub_ge hκ hmn
  linarith

end

end VPSP.RadialTwistCausticTubeDisjointness

#print axioms VPSP.RadialTwistCausticTubeDisjointness.integerCausticRadiusSq_gap
#print axioms VPSP.RadialTwistCausticTubeDisjointness.disjoint_causticRadiusSqTube
