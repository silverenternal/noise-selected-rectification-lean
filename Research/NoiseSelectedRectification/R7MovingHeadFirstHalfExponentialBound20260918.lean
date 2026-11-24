import Research.NoiseSelectedRectification.R7LogTailCriticalHeadComparisonAtom
import Research.NoiseSelectedRectification.R7LogTailCriticalFullHeadAtom

/-! A quantitative first-half estimate for the literal moving deficit. -/
namespace VPSP.R7MovingHeadFirstHalfExponentialBound20260918

open MeasureTheory Set
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7LogTailScalarPhaseFactorization
open VPSP.R7LogTailCriticalUniformHeadKernelIntegrableAtom
open VPSP.R7LogTailCriticalHeadComparisonAtom
open VPSP.R7LogTailCriticalFullHeadAtom

noncomputable section

theorem criticalWeightedDeficit_firstHalf_setIntegral_le_exp_decay
    {L T : ℝ} (hT : 0 ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    (∫ t in Ioc 0 (T / 2), criticalWeightedDeficit L t) ≤
      ((1 + T) * Real.exp (-T / 2) / 2) * criticalUniformHeadMass := by
  have hdef := integrableOn_criticalWeightedDeficit_firstHalf hT rootT
  have hker := integrableOn_criticalUniformHeadKernel_Ioc (T := T / 2)
  have hmono : (∫ t in Ioc 0 (T / 2), criticalWeightedDeficit L t) ≤
      ∫ t in Ioc 0 (T / 2),
        ((1 + T) * Real.exp (-T / 2) / 2) *
          (scalarEquation49Weight ((1 : ℝ) / 2) t / (1 + t)) := by
    apply integral_mono_ae hdef
    exact hker.const_mul ((1 + T) * Real.exp (-T / 2) / 2)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hpoint := critical_root_weighted_head_deficit_le hT ht.1.le
      (by linarith [ht.2]) rootT
    have hwt : 0 ≤ scalarEquation49Weight ((1 : ℝ) / 2) t := by
      unfold scalarEquation49Weight
      exact mul_nonneg (Real.rpow_nonneg ht.1.le _)
        (Real.rpow_nonneg (by linarith [ht.1]) _)
    have hden : 0 < 1 + t := by linarith [ht.1]
    have hexp : Real.exp (t - T) ≤ Real.exp (-T / 2) := by
      apply Real.exp_le_exp.mpr
      linarith [ht.2]
    have hcoef : 0 ≤ 1 + T := by linarith
    have hfac : Real.exp (t - T) * (1 + T) / (2 * (1 + t)) ≤
        Real.exp (-T / 2) * (1 + T) / (2 * (1 + t)) := by
      apply div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hexp hcoef)
        (by positivity)
    calc
      criticalWeightedDeficit L t ≤
          scalarEquation49Weight ((1 : ℝ) / 2) t *
            (Real.exp (t - T) * (1 + T) / (2 * (1 + t))) := hpoint.2
      _ ≤ scalarEquation49Weight ((1 : ℝ) / 2) t *
          (Real.exp (-T / 2) * (1 + T) / (2 * (1 + t))) :=
        mul_le_mul_of_nonneg_left hfac hwt
      _ = ((1 + T) * Real.exp (-T / 2) / 2) *
          (scalarEquation49Weight ((1 : ℝ) / 2) t / (1 + t)) := by
        field_simp [ne_of_gt hden]
  calc
    (∫ t in Ioc 0 (T / 2), criticalWeightedDeficit L t) ≤
        ∫ t in Ioc 0 (T / 2),
          ((1 + T) * Real.exp (-T / 2) / 2) *
            (scalarEquation49Weight ((1 : ℝ) / 2) t / (1 + t)) := hmono
    _ = ((1 + T) * Real.exp (-T / 2) / 2) *
        (∫ t in Ioc 0 (T / 2),
          scalarEquation49Weight ((1 : ℝ) / 2) t / (1 + t)) := by
      rw [MeasureTheory.integral_const_mul]
    _ ≤ ((1 + T) * Real.exp (-T / 2) / 2) * criticalUniformHeadMass := by
      exact mul_le_mul_of_nonneg_left
        (criticalUniformHeadKernel_Ioc_setIntegral_le_mass (T := T / 2))
        (by positivity)

end
end VPSP.R7MovingHeadFirstHalfExponentialBound20260918

#print axioms VPSP.R7MovingHeadFirstHalfExponentialBound20260918.criticalWeightedDeficit_firstHalf_setIntegral_le_exp_decay
