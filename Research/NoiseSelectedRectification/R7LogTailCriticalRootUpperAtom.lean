import Research.NoiseSelectedRectification.R7LogTailCriticalRootGrowthAtom

/-!
# Critical scalar log-tail: exact root upper-side atom

For the literal scalar critical phase, the root equation itself gives the
upper-side expression `T ≤ 2L + log (1+T)` (in fact equality).  This small
atom makes that orientation available without asserting an `O(log L)`
correction: obtaining such a correction additionally requires a quantitative
logarithm estimate on the selected physical root.
-/

namespace VPSP.R7LogTailCriticalRootUpperAtom

open VPSP.R7LogTailScalarPhaseRootAtoms

noncomputable section

/-- A literal critical scalar root satisfies its exact cutoff equation. -/
theorem critical_root_eq_two_mul_L_add_log
    {L T : ℝ}
    (hroot : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    T = 2 * L + Real.log (1 + T) := by
  have heq := (scalarLogTailPhase_root_iff (d := (1 : ℝ)) (L := L)
    (beta := (1 : ℝ) / 2) (T := T) one_ne_zero).mp hroot
  norm_num at heq
  exact heq

/-- Consequently, every literal critical scalar root obeys the requested
upper-side inequality.  No sign condition on `L` or `T` is needed for this
algebraic consequence of the root equation. -/
theorem critical_root_le_two_mul_L_add_log
    {L T : ℝ}
    (hroot : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    T ≤ 2 * L + Real.log (1 + T) := by
  exact le_of_eq (critical_root_eq_two_mul_L_add_log hroot)

end

end VPSP.R7LogTailCriticalRootUpperAtom

#print axioms VPSP.R7LogTailCriticalRootUpperAtom.critical_root_eq_two_mul_L_add_log
#print axioms VPSP.R7LogTailCriticalRootUpperAtom.critical_root_le_two_mul_L_add_log
