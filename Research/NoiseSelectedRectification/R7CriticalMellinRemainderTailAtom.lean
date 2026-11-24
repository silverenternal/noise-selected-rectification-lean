import Research.NoiseSelectedRectification.R7CriticalMellinSharpLowerAtom
import Research.NoiseSelectedRectification.R7CriticalMellinUpperAtom
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Critical scalar log-tail: Mellin logarithmic remainder tail mechanism

The difference between the critical Mellin weight and the shifted harmonic
kernel has an integrable `t⁻²` tail.  This module records only that tail
mechanism; it does not identify the resulting total constant as `log 4`.
-/

namespace VPSP.R7CriticalMellinRemainderTailAtom

open Filter MeasureTheory Set
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7CriticalMellinSharpLowerAtom
open VPSP.R7CriticalMellinUpperAtom

noncomputable section

/-- The tail remainder after subtracting the shifted harmonic kernel. -/
def criticalMellinLogRemainder (t : ℝ) : ℝ :=
  scalarEquation49Weight ((1 : ℝ) / 2) t - (1 + t)⁻¹

/-- On `t ≥ 1`, the nonnegative remainder is bounded by the integrable
quadratic tail `t⁻²`. -/
theorem criticalMellinLogRemainder_nonneg_le_inv_sq {t : ℝ} (ht : 1 ≤ t) :
    0 ≤ criticalMellinLogRemainder t ∧ criticalMellinLogRemainder t ≤ t⁻¹ ^ 2 := by
  have ht0 : 0 < t := by linarith
  have hlower := inv_one_add_le_criticalMellinWeight ht0
  have hupper := criticalMellinWeight_le_inv ht
  have hshift0 : 0 ≤ (1 + t)⁻¹ := inv_nonneg.mpr (by linarith)
  have htinverse : 0 ≤ t⁻¹ := inv_nonneg.mpr ht0.le
  have htail : t⁻¹ - (1 + t)⁻¹ ≤ t⁻¹ ^ 2 := by
    rw [show (1 + t)⁻¹ = 1 / (1 + t) by simp [one_div],
      show t⁻¹ = 1 / t by simp [one_div]]
    field_simp
    nlinarith
  constructor
  · exact sub_nonneg.mpr hlower
  · unfold criticalMellinLogRemainder
    exact (sub_le_sub_right hupper _).trans htail

/-- The quadratic `rpow` tail majorant is integrable above one. -/
theorem integrableOn_rpow_neg_two_Ioi_one :
    IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi (1 : ℝ)) :=
  integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)

/-- The critical Mellin logarithmic remainder is integrable on the tail
`(1,∞)`. -/
theorem integrableOn_criticalMellinLogRemainder_Ioi_one :
    IntegrableOn criticalMellinLogRemainder (Ioi (1 : ℝ)) := by
  apply integrableOn_rpow_neg_two_Ioi_one.mono'
  · have hcontW : ContinuousOn
        (fun t : ℝ => t ^ (-((1 : ℝ) / 2)) * (1 + t) ^ (-((1 : ℝ) / 2)))
        (Ioi (1 : ℝ)) := by
      apply ContinuousOn.mul
      · exact continuousOn_id.rpow_const fun t ht => Or.inl (by
          have ht1 : 1 < t := ht
          simpa only [id] using (ne_of_gt (by linarith : 0 < t)))
      · exact (continuousOn_const.add continuousOn_id).rpow_const fun t ht => Or.inl (by
          have ht1 : 1 < t := ht
          change 1 + t ≠ 0
          linarith)
    have hcontShift : ContinuousOn (fun t : ℝ => (1 + t)⁻¹) (Ioi (1 : ℝ)) := by
      apply ContinuousOn.inv₀
      · exact continuousOn_const.add continuousOn_id
      · intro t ht
        have ht1 : 1 < t := ht
        linarith
    exact hcontW.aestronglyMeasurable measurableSet_Ioi |>.sub
      (hcontShift.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have h := criticalMellinLogRemainder_nonneg_le_inv_sq ht.le
  have ht1 : 1 < t := ht
  have ht0 : 0 < t := by linarith
  have hrpow : t⁻¹ ^ 2 = t ^ (-2 : ℝ) := by
    rw [← Real.rpow_natCast, Real.rpow_neg ht0.le]
    norm_num
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2.trans_eq hrpow

/-- The logarithmic remainder is integrable on the full positive ray. -/
theorem integrableOn_criticalMellinLogRemainder_Ioi_zero :
    IntegrableOn criticalMellinLogRemainder (Ioi (0 : ℝ)) := by
  have hw : IntegrableOn (scalarEquation49Weight ((1 : ℝ) / 2)) (Ioc 0 1) :=
    VPSP.R7CriticalNormalizerHeadBridgeAtom.integrableOn_criticalMellinWeight_Ioc (by norm_num)
  have hshift : IntegrableOn (fun t : ℝ => (1 + t)⁻¹) (Ioc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
    apply ContinuousOn.inv₀
    · exact continuousOn_const.add continuousOn_id
    · intro t ht
      linarith [ht.1]
  have hhead : IntegrableOn criticalMellinLogRemainder (Ioc 0 1) := by
    unfold criticalMellinLogRemainder
    exact hw.sub hshift
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
  exact (integrableOn_union).2 ⟨hhead, integrableOn_criticalMellinLogRemainder_Ioi_one⟩

/-- The finite positive-head integrals of the remainder converge to its full
integral.  This gives a kernel-checked convergence mechanism for
`M(T) - log(1+T)`, while leaving the exact limiting constant unidentified. -/
theorem tendsto_setIntegral_criticalMellinLogRemainder_Ioc_atTop :
    Tendsto (fun T : ℝ => ∫ t in Ioc 0 T, criticalMellinLogRemainder t)
      atTop (nhds (∫ t in Ioi (0 : ℝ), criticalMellinLogRemainder t)) := by
  have hinterval : Tendsto
      (fun T : ℝ => ∫ t in (0 : ℝ)..T, criticalMellinLogRemainder t)
      atTop (nhds (∫ t in Ioi (0 : ℝ), criticalMellinLogRemainder t)) :=
    intervalIntegral_tendsto_integral_Ioi (μ := volume) (l := atTop)
      (f := criticalMellinLogRemainder) (a := (0 : ℝ))
      integrableOn_criticalMellinLogRemainder_Ioi_zero tendsto_id
  refine hinterval.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  exact intervalIntegral.integral_of_le (f := criticalMellinLogRemainder) (μ := volume) hT

/-- Exact finite-head decomposition into the shifted harmonic mass and the
integrable remainder. -/
theorem criticalMellinMass_sub_log_one_add_eq_remainder {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t) - Real.log (1 + T) =
      ∫ t in Ioc 0 T, criticalMellinLogRemainder t := by
  have hw : IntegrableOn (scalarEquation49Weight ((1 : ℝ) / 2)) (Ioc 0 T) :=
    VPSP.R7CriticalNormalizerHeadBridgeAtom.integrableOn_criticalMellinWeight_Ioc hT
  have hshift : IntegrableOn (fun t : ℝ => (1 + t)⁻¹) (Ioc 0 T) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT]
    apply ContinuousOn.inv₀
    · exact continuousOn_const.add continuousOn_id
    · intro t ht
      linarith [ht.1]
  rw [← setIntegral_inv_one_add_Ioc_zero_eq_log_one_add hT]
  rw [← integral_sub hw hshift]
  apply integral_congr_ae
  filter_upwards [] with t
  rfl

/-- The renormalized finite critical Mellin mass converges to the finite
remainder integral.  The limit is named by its checked integral expression;
this module does not identify it with `log 4`. -/
theorem tendsto_criticalMellinMass_sub_log_one_add_atTop :
    Tendsto (fun T : ℝ =>
      (∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t) - Real.log (1 + T))
      atTop (nhds (∫ t in Ioi (0 : ℝ), criticalMellinLogRemainder t)) := by
  refine tendsto_setIntegral_criticalMellinLogRemainder_Ioc_atTop.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  exact (criticalMellinMass_sub_log_one_add_eq_remainder hT).symm

/-- The same finite remainder integral is the limit after subtracting
`log T`; the difference between `log(1+T)` and `log T` vanishes at infinity.
The exact value of this checked limit remains open in this module. -/
theorem tendsto_criticalMellinMass_sub_log_atTop :
    Tendsto (fun T : ℝ =>
      (∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t) - Real.log T)
      atTop (nhds (∫ t in Ioi (0 : ℝ), criticalMellinLogRemainder t)) := by
  have hmain := tendsto_criticalMellinMass_sub_log_one_add_atTop
  have hlog : Tendsto (fun T : ℝ => Real.log (1 + T) - Real.log T)
      atTop (nhds 0) := by
    simpa [add_comm] using Real.tendsto_log_comp_add_sub_log 1
  have hsum := hmain.add hlog
  simpa using hsum.congr' (Eventually.of_forall fun T => by ring_nf)

end
end VPSP.R7CriticalMellinRemainderTailAtom

#print axioms VPSP.R7CriticalMellinRemainderTailAtom.criticalMellinLogRemainder_nonneg_le_inv_sq
#print axioms VPSP.R7CriticalMellinRemainderTailAtom.integrableOn_rpow_neg_two_Ioi_one
#print axioms VPSP.R7CriticalMellinRemainderTailAtom.integrableOn_criticalMellinLogRemainder_Ioi_one
#print axioms VPSP.R7CriticalMellinRemainderTailAtom.integrableOn_criticalMellinLogRemainder_Ioi_zero
#print axioms VPSP.R7CriticalMellinRemainderTailAtom.tendsto_setIntegral_criticalMellinLogRemainder_Ioc_atTop
#print axioms VPSP.R7CriticalMellinRemainderTailAtom.criticalMellinMass_sub_log_one_add_eq_remainder
#print axioms VPSP.R7CriticalMellinRemainderTailAtom.tendsto_criticalMellinMass_sub_log_one_add_atTop
#print axioms VPSP.R7CriticalMellinRemainderTailAtom.tendsto_criticalMellinMass_sub_log_atTop
