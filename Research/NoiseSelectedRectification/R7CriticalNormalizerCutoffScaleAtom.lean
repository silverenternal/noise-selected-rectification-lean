import Research.NoiseSelectedRectification.R7CriticalNormalizerLogBoundsAtom
import Research.NoiseSelectedRectification.R7CriticalMellinSharpLowerAtom
import Research.NoiseSelectedRectification.R7LogTailCriticalLinearUpperAtom
import Research.NoiseSelectedRectification.R7LogTailCriticalRootGrowthAtom
import Research.NoiseSelectedRectification.R7CriticalNormalizerConvergenceAtom

/-!
# Critical scalar log-tail: normalizer bounds on the physical cutoff scale

For literal nonnegative critical roots at cutoffs `L ≥ 1`, existing root and
normalizer bounds yield an explicit logarithmic bracket in `L`.  This is a
coarse two-sided inequality, not a sharp asymptotic expansion.
-/

namespace VPSP.R7CriticalNormalizerCutoffScaleAtom

open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7LogTailCriticalRootGrowthAtom
open VPSP.R7LogTailCriticalLinearUpperAtom
open VPSP.R7CriticalNormalizerLogBoundsAtom
open VPSP.R7CriticalMellinSharpLowerAtom

noncomputable section

/-- A literal nonnegative critical root at `L ≥ 1` gives a two-sided
normalizer bracket on the physical cutoff scale. -/
theorem critical_normalizer_log_cutoff_scale_bounds
    {L T : ℝ} (hL : 1 ≤ L) (hT : 0 ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    Real.log (2 * L) - 2 ≤ scalarEquation49K L ((1 : ℝ) / 2) ∧
      scalarEquation49K L ((1 : ℝ) / 2) ≤ Real.log (4 * L) + 6 := by
  have hrootlower : 2 * L ≤ T := two_mul_L_le_of_critical_root hT rootT
  have hrootupper : T ≤ 4 * L := critical_root_le_four_mul_L hL hT rootT
  have hTone : 1 ≤ T := by linarith
  have hlower := log_sub_two_le_critical_normalizer hTone rootT
  have hupper := critical_normalizer_log_upper hTone rootT
  have hloglower : Real.log (2 * L) ≤ Real.log T :=
    Real.strictMonoOn_log.monotoneOn (by show 0 < 2 * L; linarith) (by show 0 < T; linarith) hrootlower
  have hlogupper : Real.log T ≤ Real.log (4 * L) :=
    Real.strictMonoOn_log.monotoneOn (by show 0 < T; linarith) (by show 0 < 4 * L; linarith) hrootupper
  constructor <;> linarith


#print axioms VPSP.R7CriticalNormalizerCutoffScaleAtom.critical_normalizer_log_cutoff_scale_bounds
