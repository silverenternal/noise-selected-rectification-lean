import Research.NoiseSelectedRectification.R7CriticalNormalizerHeadBridgeAtom
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Research.NoiseSelectedRectification.R7LogTailCriticalRootGrowthAtom

/-!
# Critical scalar log-tail: truncated Mellin divergence

A logarithmic lower bound for the literal critical Mellin mass, stated only
for finite root truncations.
-/

namespace VPSP.R7CriticalMellinDivergenceAtom

open Filter MeasureTheory Set
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7CriticalNormalizerHeadBridgeAtom
open VPSP.R7LogTailCriticalRootGrowthAtom
open VPSP.R7LogTailScalarPhaseRootAtoms

noncomputable section

/-- Above one, the critical Mellin density dominates one half of `1/t`. -/
theorem one_div_two_mul_le_criticalMellinWeight {t : ℝ} (ht : 1 ≤ t) :
    1 / (2 * t) ≤ scalarEquation49Weight ((1 : ℝ) / 2) t := by
  have ht0 : 0 < t := by linarith
  have h1t : 0 < 1 + t := by linarith
  have hsqrtt : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  have hsqrt1t : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.2 h1t
  have hsq_t : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht0.le
  have hsq_1t : (Real.sqrt (1 + t)) ^ 2 = 1 + t := Real.sq_sqrt h1t.le
  have hprod_nonneg : 0 ≤ Real.sqrt t * Real.sqrt (1 + t) :=
    mul_nonneg hsqrtt.le hsqrt1t.le
  have hupper_sq : (Real.sqrt t * Real.sqrt (1 + t)) ^ 2 ≤ (2 * t) ^ 2 := by
    rw [mul_pow, hsq_t, hsq_1t]
    nlinarith
  have hupper : Real.sqrt t * Real.sqrt (1 + t) ≤ 2 * t := by
    exact (sq_le_sq₀ hprod_nonneg (by linarith)).mp hupper_sq
  have hden : 0 < 2 * t := by positivity
  have hprod_pos : 0 < Real.sqrt t * Real.sqrt (1 + t) := mul_pos hsqrtt hsqrt1t
  have hinv : 1 / (2 * t) ≤ 1 / (Real.sqrt t * Real.sqrt (1 + t)) := by
    exact one_div_le_one_div_of_le hprod_pos hupper
  have hrpowt : t ^ (-((1 : ℝ) / 2)) = (Real.sqrt t)⁻¹ := by
    rw [Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow]
  have hrpow1t : (1 + t) ^ (-((1 : ℝ) / 2)) = (Real.sqrt (1 + t))⁻¹ := by
    rw [Real.rpow_neg h1t.le, ← Real.sqrt_eq_rpow]
  unfold scalarEquation49Weight
  rw [hrpowt, hrpow1t]
  calc
    1 / (2 * t) ≤ 1 / (Real.sqrt t * Real.sqrt (1 + t)) := hinv
    _ = (Real.sqrt t)⁻¹ * (Real.sqrt (1 + t))⁻¹ := by field_simp
/-- The logarithmic comparison density is integrable on a finite interval
bounded away from zero. -/
theorem integrableOn_one_div_two_mul_Ioc {T : ℝ} (hT : 1 ≤ T) :
    IntegrableOn (fun t : ℝ => 1 / (2 * t)) (Ioc 1 T) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hT]
  apply ContinuousOn.div
  · exact continuousOn_const
  · exact (continuousOn_const.mul continuousOn_id)
  · intro t ht
    have : 0 < 2 * t := by nlinarith [ht.1]
    exact ne_of_gt this

/-- The critical truncated Mellin mass has an explicit logarithmic lower
bound. -/
theorem half_mul_log_le_criticalMellinMass {T : ℝ} (hT : 1 ≤ T) :
    ((1 : ℝ) / 2) * Real.log T ≤
      ∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t := by
  have hw : IntegrableOn (scalarEquation49Weight ((1 : ℝ) / 2)) (Ioc 0 T) :=
    integrableOn_criticalMellinWeight_Ioc (by linarith)
  have hlower : IntegrableOn (fun t : ℝ => 1 / (2 * t)) (Ioc 1 T) :=
    integrableOn_one_div_two_mul_Ioc hT
  have hwsmall : IntegrableOn (scalarEquation49Weight ((1 : ℝ) / 2)) (Ioc 1 T) :=
    hw.mono_set (fun t ht => ⟨by linarith [ht.1], ht.2⟩)
  have hcompare : (∫ t in Ioc 1 T, 1 / (2 * t)) ≤
      ∫ t in Ioc 1 T, scalarEquation49Weight ((1 : ℝ) / 2) t := by
    apply integral_mono_ae hlower hwsmall
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact one_div_two_mul_le_criticalMellinWeight (by linarith [ht.1])
  have hsubset : (∫ t in Ioc 1 T, scalarEquation49Weight ((1 : ℝ) / 2) t) ≤
      ∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t := by
    apply setIntegral_mono_set hw
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      unfold scalarEquation49Weight
      exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith [ht.1]) _)
    · exact Filter.Eventually.of_forall fun t ht => ⟨by linarith [ht.1], ht.2⟩
  have hlog : (∫ t in Ioc 1 T, 1 / (2 * t)) = ((1 : ℝ) / 2) * Real.log T := by
    rw [← intervalIntegral.integral_of_le hT]
    rw [show (fun t : ℝ => 1 / (2 * t)) = fun t : ℝ => ((1 : ℝ) / 2) * t⁻¹ by
      funext t
      ring]
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (by norm_num)
      (by linarith)]
    ring_nf
  rw [hlog] at hcompare
  exact hcompare.trans hsubset

/-- Along any selected sequence of nonnegative critical roots at `L=n`, the
literal scalar equation-(49) normalizer diverges.  This uses a logarithmic
lower bound only; no normalizer asymptotic expansion is asserted. -/
theorem tendsto_scalarEquation49K_critical_roots_at_nat_cutoff
    (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ, scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ => scalarEquation49K (n : ℝ) ((1 : ℝ) / 2)) atTop atTop := by
  have hTendsto : Tendsto T atTop atTop :=
    tendsto_critical_roots_at_nat_cutoff T hT_nonneg hroot
  have hlog : Tendsto (fun n : ℕ => Real.log (T n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hTendsto
  apply Filter.tendsto_atTop.2
  intro b
  have hlargeT : ∀ᶠ n : ℕ in atTop, 1 ≤ T n :=
    (Filter.tendsto_atTop.1 hTendsto 1)
  have hlargeLog : ∀ᶠ n : ℕ in atTop, 2 * (b + 2) ≤ Real.log (T n) :=
    (Filter.tendsto_atTop.1 hlog (2 * (b + 2)))
  filter_upwards [hlargeT, hlargeLog] with n hnT hnlog
  have hK := criticalMellinWeight_head_sub_two_le_scalarEquation49K hnT (hroot n)
  have hM := half_mul_log_le_criticalMellinMass hnT
  linarith


/-- The bare critical equation-(49) weight is not integrable on the positive
ray.  The harmonic-tail lower bound for `t ≥ 1` lifts to non-integrability
on `Ioi (0 : ℝ)`. -/
theorem not_integrableOn_criticalMellinWeight_Ioi_zero :
    ¬ IntegrableOn (scalarEquation49Weight ((1 : ℝ) / 2)) (Ioi (0 : ℝ)) := by
  intro hw
  have htail : IntegrableOn (scalarEquation49Weight ((1 : ℝ) / 2)) (Ioi (1 : ℝ)) :=
    hw.mono (Ioi_subset_Ioi (by norm_num)) le_rfl
  have hscaled : IntegrableOn (fun t : ℝ => 2 * scalarEquation49Weight ((1 : ℝ) / 2) t)
      (Ioi (1 : ℝ)) := htail.const_mul 2
  have hinv : IntegrableOn (fun t : ℝ => t⁻¹) (Ioi (1 : ℝ)) := by
    apply hscaled.mono'
    · exact measurable_inv.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 ≤ t := ht.le
    have hlow := one_div_two_mul_le_criticalMellinWeight ht1
    have hinv0 : 0 ≤ t⁻¹ := inv_nonneg.mpr (by linarith)
    have hw0 : 0 ≤ scalarEquation49Weight ((1 : ℝ) / 2) t := by
      unfold scalarEquation49Weight
      positivity
    simp only [Real.norm_eq_abs, abs_of_nonneg hinv0]
    have hrewrite : 1 / (2 * t) = (2 : ℝ)⁻¹ * t⁻¹ := by
      field_simp
    rw [hrewrite] at hlow
    norm_num at hlow ⊢
    linarith
  exact not_integrableOn_Ioi_inv hinv

end
end VPSP.R7CriticalMellinDivergenceAtom

#print axioms VPSP.R7CriticalMellinDivergenceAtom.one_div_two_mul_le_criticalMellinWeight
#print axioms VPSP.R7CriticalMellinDivergenceAtom.integrableOn_one_div_two_mul_Ioc
#print axioms VPSP.R7CriticalMellinDivergenceAtom.half_mul_log_le_criticalMellinMass
#print axioms VPSP.R7CriticalMellinDivergenceAtom.tendsto_scalarEquation49K_critical_roots_at_nat_cutoff
#print axioms VPSP.R7CriticalMellinDivergenceAtom.not_integrableOn_criticalMellinWeight_Ioi_zero
