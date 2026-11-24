import Research.NoiseSelectedRectification.R7LogTailCriticalRootGrowthAtom
import Research.NoiseSelectedRectification.R7SelectedRootPhysicalHeadPositive20260923

/-!
# Positivity of selected critical heads away from the zero cutoff

The literal critical phase permits the degenerate cutoff root `T 0 = 0`.
For every positive natural cutoff, however, the checked critical-root lower
bound gives `2 n ≤ T n`, hence the physical selected-root head has positive
raw mass.  This is the precise condition needed by the head normalization
candidate; no positivity is asserted at `n = 0`.
-/

namespace VPSP.R7SelectedRootCriticalPositivity20260923

open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7LogTailCriticalRootGrowthAtom
open VPSP.R7SelectedRootPhysicalHeadPositive20260923

noncomputable section

/-- The zero cutoff genuinely has the degenerate root `T = 0`; consequently
the positive-cutoff hypothesis in the following theorems cannot be dropped. -/
theorem critical_root_zero_cutoff_zero :
    scalarLogTailPhase 1 (0 : ℝ) ((1 : ℝ) / 2) 0 = 0 := by
  apply (scalarLogTailPhase_root_iff (d := (1 : ℝ)) (L := (0 : ℝ))
    (beta := (1 : ℝ) / 2) (T := (0 : ℝ)) one_ne_zero).mpr
  norm_num

/-- A nonnegative critical root is strictly positive at every positive
natural cutoff. -/
theorem critical_root_pos_of_nat_pos
    (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0)
    {n : ℕ} (hn : 0 < n) :
    0 < T n := by
  have hlower : 2 * (n : ℝ) ≤ T n :=
    two_mul_L_le_of_critical_root (hT_nonneg n) (hroot n)
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  nlinarith

/-- The selected critical-root raw head has strictly positive mass at every
positive natural cutoff. -/
theorem critical_root_raw_head_mass_pos_of_nat_pos
    (L beta : ℝ) (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0)
    {n : ℕ} (hn : 0 < n) :
    0 < VPSP.R7SelectedRootPhysicalHeadCandidate20260923.r7SelectedRootPhysicalRawHeadMass
      L beta T n := by
  exact r7SelectedRootPhysicalRawHeadMass_pos L beta T n
    (critical_root_pos_of_nat_pos T hT_nonneg hroot hn)

/-- Shifted natural cutoffs always meet the positive-cutoff condition. -/
theorem critical_root_raw_head_mass_pos_succ
    (L beta : ℝ) (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0)
    (n : ℕ) :
    0 < VPSP.R7SelectedRootPhysicalHeadCandidate20260923.r7SelectedRootPhysicalRawHeadMass
      L beta T (n + 1) := by
  apply critical_root_raw_head_mass_pos_of_nat_pos L beta T hT_nonneg hroot
  omega

end

end VPSP.R7SelectedRootCriticalPositivity20260923

#print axioms VPSP.R7SelectedRootCriticalPositivity20260923.critical_root_pos_of_nat_pos
#print axioms VPSP.R7SelectedRootCriticalPositivity20260923.critical_root_zero_cutoff_zero
#print axioms VPSP.R7SelectedRootCriticalPositivity20260923.critical_root_raw_head_mass_pos_of_nat_pos
#print axioms VPSP.R7SelectedRootCriticalPositivity20260923.critical_root_raw_head_mass_pos_succ
