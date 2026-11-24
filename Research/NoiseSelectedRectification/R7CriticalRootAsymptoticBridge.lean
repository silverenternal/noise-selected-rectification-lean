import Research.NoiseSelectedRectification.R7LogTailCriticalLinearUpperAtom
import Research.NoiseSelectedRectification.R7LogTailCriticalLogCorrectionAtom

/-!
# Critical scalar root: explicit logarithmic-correction bridge

This module composes the proved coarse linear root bound with the existing
conditional correction lemma.  It gives a pointwise root-scale estimate only;
it establishes no limiting asymptotic, integral comparison, normalizer, or
probabilistic statement.
-/

namespace VPSP.R7CriticalRootAsymptoticBridge

open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7LogTailCriticalLinearUpperAtom
open VPSP.R7LogTailCriticalLogCorrectionAtom

noncomputable section

/-- Every nonnegative critical root at `L ≥ 1` has an explicit logarithmic
correction above its linear scale. -/
theorem critical_root_logarithmic_correction
    {L T : ℝ} (hL : 1 ≤ L) (hT : 0 ≤ T)
    (hroot : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    0 ≤ T - 2 * L ∧ T - 2 * L ≤ Real.log (1 + 4 * L) := by
  exact critical_root_logarithmic_correction_of_linear_upper hT (by linarith)
    (by norm_num) (critical_root_le_four_mul_L hL hT hroot) hroot

end

end VPSP.R7CriticalRootAsymptoticBridge

#print axioms VPSP.R7CriticalRootAsymptoticBridge.critical_root_logarithmic_correction
