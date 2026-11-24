import Research.NoiseSelectedRectification.R7LogTailScalarPhaseRootAtoms

/-!
# Existence and selection of the exact R7 critical cutoff roots

The downstream critical R7 theorems use roots of
`scalarLogTailPhase 1 L (1/2)`.  This file supplies those roots on the
physical half-line for every `L ≥ 0`, and packages a nonnegative natural
sequence with the exact indices required downstream.
-/

namespace VPSP.R7CriticalRootSelection20260924

open Set
open VPSP.R7LogTailScalarPhaseRootAtoms
noncomputable section

/-- The exact critical scalar phase has a nonnegative root for every
nonnegative `L`.  The explicit upper bracket is intentionally coarse but
uniform: `exp (4 (L+1)) - 1`. -/
theorem exists_nonneg_scalarLogTailPhase_critical_root
    (L : ℝ) (hL : 0 ≤ L) :
    ∃ T : ℝ, 0 ≤ T ∧ scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0 := by
  let b : ℝ := Real.exp (4 * (L + 1)) - 1
  have hb : 0 ≤ b := by
    dsimp [b]
    have := Real.add_one_le_exp (4 * (L + 1))
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (by linarith : 0 ≤ L + 1)]
  have hleft : scalarLogTailPhase 1 L ((1 : ℝ) / 2) 0 ≤ 0 := by
    simp [scalarLogTailPhase]
    linarith
  have hexp_lower : 6 * L + 5 ≤ Real.exp (4 * (L + 1)) := by
    let y : ℝ := 2 * (L + 1)
    have hy : 0 ≤ y + 1 := by dsimp [y]; linarith
    have he : y + 1 ≤ Real.exp y := Real.add_one_le_exp y
    have hsquare : (y + 1) * (y + 1) ≤ Real.exp y * Real.exp y :=
      mul_self_le_mul_self hy he
    rw [← Real.exp_add] at hsquare
    have harg : y + y = 4 * (L + 1) := by dsimp [y]; ring
    rw [harg] at hsquare
    dsimp [y] at hsquare
    nlinarith [sq_nonneg (2 * L + 1)]
  have hright : 0 ≤ scalarLogTailPhase 1 L ((1 : ℝ) / 2) b := by
    have hone : 1 + b = Real.exp (4 * (L + 1)) := by dsimp [b]; ring
    unfold scalarLogTailPhase
    rw [hone, Real.log_exp]
    dsimp [b]
    norm_num
    linarith
  rcases exists_scalarLogTailPhase_root_of_bracket
      (d := (1 : ℝ)) (L := L) (beta := (1 : ℝ) / 2)
      (a := 0) (b := b) (by norm_num) hb hleft hright with ⟨T, hT, hroot⟩
  exact ⟨T, hT.1, hroot⟩

/-- A chosen nonnegative root at every natural cutoff. -/
def criticalRootSequence (n : ℕ) : ℝ :=
  Classical.choose
    (exists_nonneg_scalarLogTailPhase_critical_root (n : ℝ) (Nat.cast_nonneg n))

theorem criticalRootSequence_nonneg (n : ℕ) : 0 ≤ criticalRootSequence n :=
  (Classical.choose_spec
    (exists_nonneg_scalarLogTailPhase_critical_root (n : ℝ) (Nat.cast_nonneg n))).1

theorem criticalRootSequence_spec (n : ℕ) :
    scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (criticalRootSequence n) = 0 :=
  (Classical.choose_spec
    (exists_nonneg_scalarLogTailPhase_critical_root (n : ℝ) (Nat.cast_nonneg n))).2

/-- The chosen value is the unique physical root, so downstream conclusions
do not depend on the use of classical choice. -/
theorem criticalRootSequence_eq_of_nonneg_root
    (n : ℕ) (T : ℝ) (hT : 0 ≤ T)
    (hroot : scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) T = 0) :
    criticalRootSequence n = T := by
  exact scalarLogTailPhase_root_unique
    (d := (1 : ℝ)) (L := (n : ℝ)) (beta := (1 : ℝ) / 2)
    (T := criticalRootSequence n) (U := T)
    (by norm_num) (by norm_num [scalarPhaseExponent])
    (criticalRootSequence_nonneg n) hT (criticalRootSequence_spec n) hroot

/-- The selected sequence packages exactly the two hypotheses consumed by
the downstream critical R7 interfaces. -/
theorem criticalRootSequence_certificate :
    (∀ n : ℕ, 0 ≤ criticalRootSequence n) ∧
    (∀ n : ℕ, scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2)
      (criticalRootSequence n) = 0) :=
  ⟨criticalRootSequence_nonneg, criticalRootSequence_spec⟩

end
end VPSP.R7CriticalRootSelection20260924

#print axioms VPSP.R7CriticalRootSelection20260924.exists_nonneg_scalarLogTailPhase_critical_root
#print axioms VPSP.R7CriticalRootSelection20260924.criticalRootSequence_nonneg
#print axioms VPSP.R7CriticalRootSelection20260924.criticalRootSequence_spec
#print axioms VPSP.R7CriticalRootSelection20260924.criticalRootSequence_eq_of_nonneg_root
#print axioms VPSP.R7CriticalRootSelection20260924.criticalRootSequence_certificate
