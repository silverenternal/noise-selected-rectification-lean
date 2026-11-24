import Research.NoiseSelectedRectification.R7LogTailCriticalRootGrowthAtom

/-!
# Critical scalar log-tail: conditional logarithmic correction atom

A critical physical root has the exact equation `T = 2L + log (1+T)`.
This file records the elementary, conditional conversion of any independently
available linear upper control `T ≤ cL` into a logarithmic correction bound.
It establishes no such linear upper control and makes no asymptotic,
normalizer, or probability claim.
-/

namespace VPSP.R7LogTailCriticalLogCorrectionAtom

open VPSP.R7LogTailScalarPhaseRootAtoms

noncomputable section

/-- Given a nonnegative critical root and an explicit upper scale `T ≤ cL`,
its excess above `2L` is bounded by the corresponding logarithm. -/
theorem critical_root_logarithmic_correction_of_linear_upper
    {L T c : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (hc : 0 ≤ c)
    (hupper : T ≤ c * L)
    (hroot : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    0 ≤ T - 2 * L ∧ T - 2 * L ≤ Real.log (1 + c * L) := by
  have heq := (scalarLogTailPhase_root_iff (d := (1 : ℝ)) (L := L)
    (beta := (1 : ℝ) / 2) (T := T) one_ne_zero).mp hroot
  norm_num at heq
  have hlog_nonneg : 0 ≤ Real.log (1 + T) :=
    Real.log_nonneg (by linarith)
  have hargT_pos : 0 < 1 + T := by linarith
  have hargc_pos : 0 < 1 + c * L := by positivity
  have harg_le : 1 + T ≤ 1 + c * L := by linarith
  have hlog_le : Real.log (1 + T) ≤ Real.log (1 + c * L) :=
    Real.strictMonoOn_log.monotoneOn hargT_pos hargc_pos harg_le
  constructor <;> linarith

/-- The common coarse specialization with upper control `T ≤ 4L`. -/
theorem critical_root_logarithmic_correction_of_four_mul_upper
    {L T : ℝ} (hT : 0 ≤ T) (hL : 1 ≤ L)
    (hupper : T ≤ 4 * L)
    (hroot : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    2 * L ≤ T ∧ T ≤ 2 * L + Real.log (1 + 4 * L) := by
  have h := critical_root_logarithmic_correction_of_linear_upper
    hT (by linarith) (by norm_num) hupper hroot
  constructor <;> linarith

end

end VPSP.R7LogTailCriticalLogCorrectionAtom

#print axioms VPSP.R7LogTailCriticalLogCorrectionAtom.critical_root_logarithmic_correction_of_linear_upper
#print axioms VPSP.R7LogTailCriticalLogCorrectionAtom.critical_root_logarithmic_correction_of_four_mul_upper
