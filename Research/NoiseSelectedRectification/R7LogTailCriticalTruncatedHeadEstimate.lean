import Research.NoiseSelectedRectification.R7LogTailCriticalHeadComparisonAtom
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Critical scalar log-tail: finite head estimate

For every fixed admissible critical root, the literal weighted cutoff loss is
integrable on its finite head and its truncated integral is squeezed between
zero and the elementary `t^{-1/2}` head integral.  The estimate is deliberately
non-uniform in the root and proves no critical asymptotic.
-/

namespace VPSP.R7LogTailCriticalTruncatedHeadEstimate

open MeasureTheory Set
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7LogTailCriticalHeadComparisonAtom
open VPSP.R7LogTailCriticalSoftCutoffAtom
open VPSP.R7MatrixSoftCutoffLeanAtom

noncomputable section

private def criticalHeadLoss (L : ℝ) (t : ℝ) : ℝ :=
  scalarEquation49Weight ((1 : ℝ) / 2) t *
    (1 - scalarEquation49SoftCutoff
      (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L
        ((1 : ℝ) / 2) (Real.sqrt t)))

/-- The bare square-root singularity is integrable on every finite positive
head. -/
theorem integrableOn_rpow_neg_half_Ioc {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (fun t : ℝ => t ^ (-((1 : ℝ) / 2))) (Ioc 0 T) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)

/-- A fixed critical root has an integrable literal cutoff loss on its finite
head. -/
theorem integrableOn_criticalHeadLoss {L T : ℝ} (hT : 0 ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    IntegrableOn (criticalHeadLoss L) (Ioc 0 T) := by
  have hbase := integrableOn_rpow_neg_half_Ioc hT
  apply hbase.mono'
  · unfold criticalHeadLoss scalarEquation49Weight
    apply AEStronglyMeasurable.mul
    · apply AEStronglyMeasurable.mul
      · exact hbase.aestronglyMeasurable
      · exact ((continuousOn_const.add continuousOn_id).rpow_const fun t ht =>
          Or.inl (by change 1 + t ≠ 0; linarith [ht.1])).aestronglyMeasurable
            measurableSet_Ioc
    · unfold scalarEquation49SoftCutoff
      have hbase : Continuous (fun t : ℝ =>
          1 + Real.exp (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L
            ((1 : ℝ) / 2) (Real.sqrt t))) := by
        unfold VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase
        have hsq : Continuous (fun t : ℝ => (Real.sqrt t) ^ 2) :=
          Real.continuous_sqrt.pow 2
        have hlog : Continuous (fun t : ℝ => Real.log (1 + (Real.sqrt t) ^ 2)) :=
          (continuous_const.add hsq).log (fun t => by
            change 1 + (Real.sqrt t) ^ 2 ≠ 0
            nlinarith [sq_nonneg (Real.sqrt t)])
        exact continuous_const.add
          (Real.continuous_exp.comp ((hsq.sub continuous_const).sub
            (continuous_const.mul hlog)))
      exact (continuous_const.sub
        (hbase.rpow_const fun t => Or.inl (ne_of_gt (by positivity)))).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht0 : 0 ≤ t := ht.1.le
  have htT : t ≤ T := ht.2
  have hweight : 0 ≤ scalarEquation49Weight ((1 : ℝ) / 2) t := by
    unfold scalarEquation49Weight
    positivity
  have hfac : (1 + t) ^ (-((1 : ℝ) / 2) : ℝ) ≤ 1 := by
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hpow : 0 ≤ t ^ (-((1 : ℝ) / 2) : ℝ) := by positivity
  have hcut : 0 ≤ scalarEquation49SoftCutoff
      (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L
        ((1 : ℝ) / 2) (Real.sqrt t)) := by
    rw [scalarEquation49SoftCutoff_eq_spectralSoftCutoff_one]
    exact spectralSoftCutoff_nonneg (by norm_num)
  have hdef : 0 ≤ 1 - scalarEquation49SoftCutoff
      (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L
        ((1 : ℝ) / 2) (Real.sqrt t)) :=
    (critical_root_head_deficit_le_root_kernel hT ht0 htT rootT).1
  have hdefle : 1 - scalarEquation49SoftCutoff
      (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L
        ((1 : ℝ) / 2) (Real.sqrt t)) ≤ 1 := by linarith
  change ‖criticalHeadLoss L t‖ ≤ t ^ (-((1 : ℝ) / 2))
  rw [show criticalHeadLoss L t =
      (t ^ (-((1 : ℝ) / 2)) * (1 + t) ^ (-((1 : ℝ) / 2))) *
        (1 - scalarEquation49SoftCutoff
          (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L
            ((1 : ℝ) / 2) (Real.sqrt t)) ) by rfl]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hpow
    (by positivity)) hdef)]
  nlinarith [mul_nonneg hpow hdef]

/-- A finite critical head has a nonnegative literal loss integral. -/
theorem criticalHeadLoss_setIntegral_nonneg {L T : ℝ} (hT : 0 ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    0 ≤ ∫ t in Ioc 0 T, criticalHeadLoss L t := by
  apply setIntegral_nonneg measurableSet_Ioc
  intro t ht
  have ht0 : 0 ≤ t := ht.1.le
  have hdef := (critical_root_head_deficit_le_root_kernel hT ht0 ht.2 rootT).1
  unfold criticalHeadLoss
  exact mul_nonneg (by unfold scalarEquation49Weight; positivity) hdef

/-- Honest finite-head comparison: the actual critical cutoff loss is bounded
by the elementary square-root head integral. -/
theorem criticalHeadLoss_setIntegral_le_rpow_neg_half {L T : ℝ} (hT : 0 ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    (∫ t in Ioc 0 T, criticalHeadLoss L t) ≤
      ∫ t in Ioc 0 T, t ^ (-((1 : ℝ) / 2)) := by
  apply integral_mono_ae (integrableOn_criticalHeadLoss hT rootT)
    (integrableOn_rpow_neg_half_Ioc hT)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht0 : 0 ≤ t := ht.1.le
  have hpow : 0 ≤ t ^ (-((1 : ℝ) / 2) : ℝ) := by positivity
  have hfac0 : 0 ≤ (1 + t) ^ (-((1 : ℝ) / 2) : ℝ) := by positivity
  have hfac : (1 + t) ^ (-((1 : ℝ) / 2) : ℝ) ≤ 1 := by
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hdef := (critical_root_head_deficit_le_root_kernel hT ht0 ht.2 rootT).1
  have hcut : 0 ≤ scalarEquation49SoftCutoff
      (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L
        ((1 : ℝ) / 2) (Real.sqrt t)) := by
    rw [scalarEquation49SoftCutoff_eq_spectralSoftCutoff_one]
    exact spectralSoftCutoff_nonneg (by norm_num)
  have hdefle : 1 - scalarEquation49SoftCutoff
      (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L
        ((1 : ℝ) / 2) (Real.sqrt t)) ≤ 1 := by linarith
  unfold criticalHeadLoss scalarEquation49Weight
  have hab : 0 ≤ t ^ (-((1 : ℝ) / 2) : ℝ) *
      (1 + t) ^ (-((1 : ℝ) / 2) : ℝ) := mul_nonneg hpow hfac0
  have hab_le : t ^ (-((1 : ℝ) / 2) : ℝ) *
      (1 + t) ^ (-((1 : ℝ) / 2) : ℝ) ≤ t ^ (-((1 : ℝ) / 2)) := by
    calc
      t ^ (-((1 : ℝ) / 2)) * (1 + t) ^ (-((1 : ℝ) / 2)) ≤
          t ^ (-((1 : ℝ) / 2)) * 1 := mul_le_mul_of_nonneg_left hfac hpow
      _ = t ^ (-((1 : ℝ) / 2)) := mul_one _
  calc
    t ^ (-((1 : ℝ) / 2)) * (1 + t) ^ (-((1 : ℝ) / 2)) *
        (1 - scalarEquation49SoftCutoff
          (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L
            ((1 : ℝ) / 2) (Real.sqrt t))) ≤
      t ^ (-((1 : ℝ) / 2)) * (1 + t) ^ (-((1 : ℝ) / 2)) * 1 :=
        mul_le_mul_of_nonneg_left hdefle hab
    _ = t ^ (-((1 : ℝ) / 2)) * (1 + t) ^ (-((1 : ℝ) / 2)) := mul_one _
    _ ≤ t ^ (-((1 : ℝ) / 2)) := hab_le

end
end VPSP.R7LogTailCriticalTruncatedHeadEstimate

#print axioms VPSP.R7LogTailCriticalTruncatedHeadEstimate.integrableOn_rpow_neg_half_Ioc
#print axioms VPSP.R7LogTailCriticalTruncatedHeadEstimate.integrableOn_criticalHeadLoss
#print axioms VPSP.R7LogTailCriticalTruncatedHeadEstimate.criticalHeadLoss_setIntegral_nonneg
#print axioms VPSP.R7LogTailCriticalTruncatedHeadEstimate.criticalHeadLoss_setIntegral_le_rpow_neg_half
