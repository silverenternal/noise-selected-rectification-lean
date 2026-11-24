import Research.NoiseSelectedRectification.R7LogTailCriticalSoftCutoffAtom
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Critical scalar log-tail: exponential tail comparison

For the scalar critical phase, this module turns the root-oriented pointwise
soft-cutoff estimate into a concrete exponential majorant on the tail.  This
is a rigorous immediate predecessor to the improper-integral comparison in
manuscript equation (51); it proves neither the sharp `K = log (1+T) + O(1)`
constant nor any asymptotic statement.
-/

namespace VPSP.R7LogTailCriticalIntegralComparison

open MeasureTheory Set
open VPSP.R7LogTailCriticalSoftCutoffAtom
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7LogTailScalarPhaseFactorization

noncomputable section

/-- Above a root `T ≥ 1`, the critical remainder grows at least linearly. -/
theorem half_sub_le_criticalRemainder_sub
    {T t : ℝ} (hT : 1 ≤ T) (hTt : T ≤ t) :
    (t - T) / 2 ≤ criticalRemainder t - criticalRemainder T := by
  unfold criticalRemainder
  have hratio : 0 < (1 + t) / (1 + T) := by
    exact div_pos (by linarith) (by linarith)
  have hlog : Real.log ((1 + t) / (1 + T)) ≤
      (1 + t) / (1 + T) - 1 := Real.log_le_sub_one_of_pos hratio
  have hlog_split : Real.log ((1 + t) / (1 + T)) =
      Real.log (1 + t) - Real.log (1 + T) := by
    rw [Real.log_div (by linarith) (by linarith)]
  rw [hlog_split] at hlog
  have hden : 0 < 1 + T := by linarith
  have hfrac : (1 + t) / (1 + T) - 1 ≤ (t - T) / 2 := by
    rw [div_sub_one hden.ne']
    apply (div_le_iff₀ hden).2
    nlinarith
  linarith

/-- The active scalar equation-(49) phase has a linear lower bound after a
critical root at `T ≥ 1`. -/
theorem critical_phase_tail_lower_bound
    {L T t : ℝ} (hT : 1 ≤ T) (hTt : T ≤ t)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    (t - T) / 2 ≤
      VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L ((1 : ℝ) / 2)
        (Real.sqrt t) := by
  have ht : 0 ≤ t := le_trans (le_trans zero_le_one hT) hTt
  rw [equation49_phase_sqrt_eq_rootPhase L t ht]
  rw [scalarLogTailPhase_eq_criticalRemainder_sub (d := 1) (by norm_num)
    (by unfold scalarPhaseExponent; norm_num) rootT]
  norm_num
  exact half_sub_le_criticalRemainder_sub hT hTt

/-- The actual critical soft cutoff is exponentially dominated on the tail of
an admissible root. -/
theorem critical_softCutoff_tail_le_exp
    {L T t : ℝ} (hT : 1 ≤ T) (hTt : T ≤ t)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    scalarEquation49SoftCutoff
        (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L ((1 : ℝ) / 2)
          (Real.sqrt t)) ≤ Real.exp (-(t - T) / 4) := by
  have ht : 0 ≤ t := le_trans (le_trans zero_le_one hT) hTt
  have hphase := critical_phase_tail_lower_bound hT hTt rootT
  have hnonneg : 0 ≤ VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L
      ((1 : ℝ) / 2) (Real.sqrt t) := by linarith
  calc
    scalarEquation49SoftCutoff
        (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L ((1 : ℝ) / 2)
          (Real.sqrt t)) ≤
        Real.exp (-(VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L
          ((1 : ℝ) / 2) (Real.sqrt t)) / 2) :=
      critical_softCutoff_le_exp_neg_half hnonneg
    _ ≤ Real.exp (-(t - T) / 4) := by
      apply Real.exp_le_exp.mpr
      linarith

/-- The elementary critical exponential majorant is integrable on the
positive half-line. -/
theorem integrableOn_critical_exp_majorant :
    IntegrableOn (fun t : ℝ => t ^ (-((1 : ℝ) / 2)) * Real.exp (-((1 : ℝ) / 4) * t))
      (Ioi 0) := by
  simpa [div_eq_mul_inv] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ))
      (s := -((1 : ℝ) / 2)) (b := (1 : ℝ) / 4) (by norm_num) (by norm_num) (by norm_num))

/-- The actual critical equation-(49) integrand is integrable above every
critical root `T ≥ 1`.  The proof uses the preceding root-tail exponential
majorant; it does not evaluate the tail integral. -/
theorem integrableOn_critical_scalarEquation49_tail
    {L T : ℝ} (hT : 1 ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    IntegrableOn (fun t : ℝ =>
      scalarEquation49Weight ((1 : ℝ) / 2) t *
        scalarEquation49SoftCutoff
          (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L ((1 : ℝ) / 2)
            (Real.sqrt t))) (Ioi T) := by
  let g : ℝ → ℝ := fun t =>
    Real.exp (T / 4) * (t ^ (-((1 : ℝ) / 2)) * Real.exp (-((1 : ℝ) / 4) * t))
  have hgbase := integrableOn_critical_exp_majorant.mono_set
    (Ioi_subset_Ioi (le_trans zero_le_one hT))
  have hg : IntegrableOn g (Ioi T) := by
    exact hgbase.const_mul (Real.exp (T / 4))
  apply hg.mono'
  · change AEStronglyMeasurable
      (fun t : ℝ => scalarEquation49Weight ((1 : ℝ) / 2) t *
        scalarEquation49SoftCutoff
          (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L ((1 : ℝ) / 2)
            (Real.sqrt t))) (volume.restrict (Ioi T))
    apply AEStronglyMeasurable.mul
    · change AEStronglyMeasurable
        (fun t : ℝ => t ^ (-((1 : ℝ) / 2)) * (1 + t) ^ (-((1 : ℝ) / 2)))
          (volume.restrict (Ioi T))
      have hleft : AEStronglyMeasurable (fun t : ℝ => t ^ (-((1 : ℝ) / 2)))
          (volume.restrict (Ioi T)) :=
        (continuousOn_id.rpow_const fun t ht =>
          Or.inl (ne_of_gt (lt_trans (lt_of_lt_of_le zero_lt_one hT) ht))).aestronglyMeasurable
            measurableSet_Ioi
      have hright : AEStronglyMeasurable (fun t : ℝ =>
          (1 + t) ^ (-((1 : ℝ) / 2))) (volume.restrict (Ioi T)) :=
        ((continuousOn_const.add continuousOn_id).rpow_const fun t ht =>
          Or.inl (by
            change 1 + t ≠ 0
            linarith [Set.mem_Ioi.mp ht])).aestronglyMeasurable measurableSet_Ioi
      exact hleft.mul hright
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
          (Real.continuous_exp.comp ((hsq.sub continuous_const).sub (continuous_const.mul hlog)))
      exact (hbase.rpow_const fun t => Or.inl (ne_of_gt (by positivity))).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hTt : T ≤ t := ht.le
  have ht0 : 0 < t := lt_trans (lt_of_lt_of_le zero_lt_one hT) ht
  have hweight_nonneg : 0 ≤ scalarEquation49Weight ((1 : ℝ) / 2) t := by
    unfold scalarEquation49Weight
    positivity
  have hcut_nonneg : 0 ≤ scalarEquation49SoftCutoff
      (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L ((1 : ℝ) / 2)
        (Real.sqrt t)) := by
    unfold scalarEquation49SoftCutoff
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hweight_nonneg hcut_nonneg)]
  have hfac : (1 + t) ^ (-((1 : ℝ) / 2) : ℝ) ≤ 1 := by
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hbase : 0 ≤ t ^ (-((1 : ℝ) / 2) : ℝ) := by positivity
  have hcut := critical_softCutoff_tail_le_exp hT hTt rootT
  calc
    scalarEquation49Weight ((1 : ℝ) / 2) t *
        scalarEquation49SoftCutoff
          (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L ((1 : ℝ) / 2)
            (Real.sqrt t)) ≤
        t ^ (-((1 : ℝ) / 2)) * Real.exp (-(t - T) / 4) := by
      unfold scalarEquation49Weight
      calc
        (t ^ (-((1 : ℝ) / 2)) * (1 + t) ^ (-((1 : ℝ) / 2))) *
            scalarEquation49SoftCutoff
              (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L ((1 : ℝ) / 2)
                (Real.sqrt t)) ≤
            t ^ (-((1 : ℝ) / 2)) * scalarEquation49SoftCutoff
              (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L ((1 : ℝ) / 2)
                (Real.sqrt t)) := by
          nlinarith [mul_nonneg hbase hcut_nonneg]
        _ ≤ t ^ (-((1 : ℝ) / 2)) * Real.exp (-(t - T) / 4) :=
          mul_le_mul_of_nonneg_left hcut hbase
    _ = g t := by
      dsimp [g]
      rw [show -(t - T) / 4 = T / 4 + (-((1 : ℝ) / 4) * t) by ring,
        Real.exp_add]
      ring

end
end VPSP.R7LogTailCriticalIntegralComparison

#print axioms VPSP.R7LogTailCriticalIntegralComparison.half_sub_le_criticalRemainder_sub
#print axioms VPSP.R7LogTailCriticalIntegralComparison.critical_phase_tail_lower_bound
#print axioms VPSP.R7LogTailCriticalIntegralComparison.critical_softCutoff_tail_le_exp
#print axioms VPSP.R7LogTailCriticalIntegralComparison.integrableOn_critical_exp_majorant
#print axioms VPSP.R7LogTailCriticalIntegralComparison.integrableOn_critical_scalarEquation49_tail
