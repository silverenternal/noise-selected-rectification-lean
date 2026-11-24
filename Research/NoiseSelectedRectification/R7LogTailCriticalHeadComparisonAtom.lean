import Research.NoiseSelectedRectification.R7LogTailCriticalSoftCutoffAtom

/-!
# Critical scalar log-tail: root-scale head comparison atom

For the literal critical scalar equation-(49) integrand, this module gives
an exact root-normalized exponential identity and its pointwise head-loss
bound.  It stops before integration: converting this pointwise bound to a
uniform improper-integral estimate remains a separate obligation.
-/

namespace VPSP.R7LogTailCriticalHeadComparisonAtom

open Set
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7LogTailCriticalSoftCutoffAtom

noncomputable section

/-- At the critical scalar root, the exponential phase has the exact
root-normalized elementary form. -/
theorem exp_equation49_critical_phase_eq_root_normalized
    {L T t : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    Real.exp
        (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L
          ((1 : ℝ) / 2) (Real.sqrt t)) =
      Real.exp (t - T) * (1 + T) / (1 + t) := by
  rw [equation49_phase_sqrt_eq_rootPhase L t ht]
  rw [scalarLogTailPhase_eq_criticalRemainder_sub (d := 1)
    (beta := (1 : ℝ) / 2) (by norm_num) (by
      unfold scalarPhaseExponent
      norm_num) rootT]
  unfold criticalRemainder
  have hpos : 0 < 1 + t := by linarith
  have hrewrite :
      (t - Real.log (1 + t) - (T - Real.log (1 + T))) / 1 =
        (t - T) - (Real.log (1 + t) - Real.log (1 + T)) := by ring
  rw [hrewrite, Real.exp_sub]
  have hTpos : 0 < 1 + T := by linarith
  have hdenom : Real.exp (Real.log (1 + t) - Real.log (1 + T)) =
      (1 + t) / (1 + T) := by
    rw [Real.exp_sub, Real.exp_log hpos, Real.exp_log hTpos]
  rw [hdenom]
  field_simp

/-- The critical root makes the equation-(49) head deficit explicitly
controlled by the root-normalized kernel.  This is pointwise only. -/
theorem critical_root_head_deficit_le_root_kernel
    {L T t : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t) (htT : t ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    0 ≤ 1 - scalarEquation49SoftCutoff
        (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L
          ((1 : ℝ) / 2) (Real.sqrt t)) ∧
      1 - scalarEquation49SoftCutoff
        (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L
          ((1 : ℝ) / 2) (Real.sqrt t)) ≤
        Real.exp (t - T) * (1 + T) / (2 * (1 + t)) := by
  rcases critical_root_below_deficit_bound hT ht htT rootT with ⟨h0, hbound⟩
  refine ⟨h0, ?_⟩
  rw [exp_equation49_critical_phase_eq_root_normalized hT ht rootT] at hbound
  convert hbound using 1
  have htpos : 0 < 1 + t := by linarith
  field_simp [ne_of_gt htpos]

/-- Multiplying the root-scale deficit by the literal equation-(49) critical
weight preserves the explicit head-loss comparison. -/
theorem critical_root_weighted_head_deficit_le
    {L T t : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t) (htT : t ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    0 ≤ scalarEquation49Weight ((1 : ℝ) / 2) t *
      (1 - scalarEquation49SoftCutoff
        (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L
          ((1 : ℝ) / 2) (Real.sqrt t))) ∧
    scalarEquation49Weight ((1 : ℝ) / 2) t *
      (1 - scalarEquation49SoftCutoff
        (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L
          ((1 : ℝ) / 2) (Real.sqrt t))) ≤
      scalarEquation49Weight ((1 : ℝ) / 2) t *
        (Real.exp (t - T) * (1 + T) / (2 * (1 + t))) := by
  rcases critical_root_head_deficit_le_root_kernel hT ht htT rootT with ⟨hzero, hle⟩
  have hw : 0 ≤ scalarEquation49Weight ((1 : ℝ) / 2) t := by
    unfold scalarEquation49Weight
    positivity
  exact ⟨mul_nonneg hw hzero, mul_le_mul_of_nonneg_left hle hw⟩

end
end VPSP.R7LogTailCriticalHeadComparisonAtom

#print axioms VPSP.R7LogTailCriticalHeadComparisonAtom.exp_equation49_critical_phase_eq_root_normalized
#print axioms VPSP.R7LogTailCriticalHeadComparisonAtom.critical_root_head_deficit_le_root_kernel
#print axioms VPSP.R7LogTailCriticalHeadComparisonAtom.critical_root_weighted_head_deficit_le
