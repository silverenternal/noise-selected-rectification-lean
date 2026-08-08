import Research.NoiseSelectedRectification.P1PeriodicCleanFibreClass

/-!
# Algebraic noncollision for the periodic clean-fibre profile

This file formalizes the label-level part of the P1 physical allocation.
The analytic positive separation and compactness arguments are stated and
proved in `P1_PERIODIC_PROFILE_GEOMETRY_PROOF.md`; their full topology and
measure-theory formalization is deliberately left to the later P2 posterior
module instead of being smuggled in as a profile field.
-/

namespace VPSP.P1PeriodicProfileGeometry

open VPSP.P1PeriodicCleanFibreClass
open VPSP.P1PeriodicCleanFibreClass.PeriodicSimpleRootProfile

noncomputable section

/-- Different finite-period representatives and integer translates cannot
name the same physical root point.  This is the exact discrete precursor of
the positive separation constant used in the human-readable analytic proof. -/
theorem periodicRootPoint_label_injective
    (profile : PeriodicSimpleRootProfile) {r s : ℝ} {n m : ℤ}
    (hr : r ∈ profile.roots) (hs : s ∈ profile.roots)
    (hpoint : profile.periodicRootPoint r n = profile.periodicRootPoint s m) :
    r = s ∧ n = m := by
  obtain ⟨hr_nonneg, hr_lt⟩ := profile.roots_in_period r hr
  obtain ⟨hs_nonneg, hs_lt⟩ := profile.roots_in_period s hs
  have hnm : n = m := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcast : (n : ℝ) + 1 ≤ (m : ℝ) := by
        exact_mod_cast (Int.add_one_le_iff.mpr hlt)
      have hscaled := mul_le_mul_of_nonneg_right hcast profile.period_pos.le
      have hcontr : profile.period ≤ r - s := by
        dsimp [periodicRootPoint] at hpoint
        nlinarith
      linarith
    · have hcast : (m : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast (Int.add_one_le_iff.mpr hgt)
      have hscaled := mul_le_mul_of_nonneg_right hcast profile.period_pos.le
      have hcontr : profile.period ≤ s - r := by
        dsimp [periodicRootPoint] at hpoint
        nlinarith
      linarith
  subst m
  constructor
  · dsimp [periodicRootPoint] at hpoint
    linarith
  · rfl

/-- A differently labelled periodic root point is genuinely a different
source-space point.  This lets later physical-cell proofs use literal
disjointness rather than an index-side tie break. -/
theorem periodicRootPoint_ne_of_distinct_label
    (profile : PeriodicSimpleRootProfile) {r s : ℝ} {n m : ℤ}
    (hr : r ∈ profile.roots) (hs : s ∈ profile.roots)
    (hlabel : r ≠ s ∨ n ≠ m) :
    profile.periodicRootPoint r n ≠ profile.periodicRootPoint s m := by
  intro hpoint
  obtain ⟨hrs, hnm⟩ := periodicRootPoint_label_injective profile hr hs hpoint
  exact hlabel.elim (fun h => h hrs) (fun h => h hnm)

/-- Positive translates escape from the origin at least linearly in their
integer label.  This is the algebraic half of the Gaussian-tail comparison;
the analytic summation is given in the companion proof document. -/
theorem nonnegative_translate_lower_abs
    (profile : PeriodicSimpleRootProfile) {r : ℝ} {n : ℤ}
    (hr : r ∈ profile.roots) (hn : 0 ≤ n) :
    (n : ℝ) * profile.period ≤ |profile.periodicRootPoint r n| := by
  obtain ⟨hr_nonneg, _⟩ := profile.roots_in_period r hr
  have hn_real : 0 ≤ (n : ℝ) := by exact_mod_cast hn
  have hpoint_nonneg : 0 ≤ profile.periodicRootPoint r n := by
    dsimp [periodicRootPoint]
    exact add_nonneg hr_nonneg (mul_nonneg hn_real profile.period_pos.le)
  rw [abs_of_nonneg hpoint_nonneg]
  dsimp [periodicRootPoint]
  linarith

/-- Negative translates have the complementary linear escape estimate.  The
`-1` offset is unavoidable for a representative in `[0,P)` and is precisely
the finite head retained in the Gaussian-tail proof. -/
theorem negative_translate_lower_abs
    (profile : PeriodicSimpleRootProfile) {r : ℝ} {n : ℤ}
    (hr : r ∈ profile.roots) (hn : n ≤ -1) :
    (-(n : ℝ) - 1) * profile.period ≤ |profile.periodicRootPoint r n| := by
  obtain ⟨_, hr_lt⟩ := profile.roots_in_period r hr
  have hn_real : (n : ℝ) ≤ -1 := by exact_mod_cast hn
  have hscaled := mul_le_mul_of_nonneg_right hn_real profile.period_pos.le
  have hpoint_nonpos : profile.periodicRootPoint r n ≤ 0 := by
    dsimp [periodicRootPoint]
    nlinarith
  rw [abs_of_nonpos hpoint_nonpos]
  dsimp [periodicRootPoint]
  nlinarith

end

end VPSP.P1PeriodicProfileGeometry

#print axioms VPSP.P1PeriodicProfileGeometry.periodicRootPoint_label_injective
#print axioms VPSP.P1PeriodicProfileGeometry.periodicRootPoint_ne_of_distinct_label
