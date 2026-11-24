import Research.NoiseSelectedRectification.R7CriticalNormalizerHeadBridgeAtom
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Critical scalar log-tail: divergence of truncated Mellin mass

The finite critical Mellin mass grows without bound as its truncation tends
to infinity.  The proof uses only the already-checked explicit logarithmic
lower bound; it makes no assertion about the cutoff normalizer itself.
-/

namespace VPSP.R7CriticalTruncatedMellinMassDivergenceAtom

open Filter MeasureTheory Set
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7CriticalNormalizerHeadBridgeAtom

noncomputable section


/-- Harmonic lower bound for the critical Mellin density on its positive tail. -/
theorem harmonic_half_le_criticalMellinWeight {t : ℝ} (ht : 1 ≤ t) :
    (2 * t)⁻¹ ≤ scalarEquation49Weight ((1 : ℝ) / 2) t := by
  have ht0 : 0 < t := by linarith
  have h1t : 0 < 1 + t := by linarith
  have hle : t ≤ 1 + t := by linarith
  have hpow : (1 + t) ^ (-((1 : ℝ) / 2)) ≤ t ^ (-((1 : ℝ) / 2)) :=
    Real.rpow_le_rpow_of_nonpos ht0 hle (by norm_num)
  have hq0 : 0 ≤ (1 + t) ^ (-((1 : ℝ) / 2)) := by positivity
  have hsquare : (1 + t) ^ (-((1 : ℝ) / 2)) * (1 + t) ^ (-((1 : ℝ) / 2)) =
      (1 + t)⁻¹ := by
    rw [← Real.rpow_add h1t]
    norm_num [Real.rpow_neg_one]
  have htail : (2 * t)⁻¹ ≤ (1 + t)⁻¹ := by
    have h : 1 / (2 * t) ≤ 1 / (1 + t) := by
      apply one_div_le_one_div_of_le h1t
      nlinarith
    simpa only [one_div] using h
  unfold scalarEquation49Weight
  calc
    (2 * t)⁻¹ ≤ (1 + t)⁻¹ := htail
    _ = (1 + t) ^ (-((1 : ℝ) / 2)) * (1 + t) ^ (-((1 : ℝ) / 2)) := hsquare.symm
    _ ≤ t ^ (-((1 : ℝ) / 2)) * (1 + t) ^ (-((1 : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_right hpow hq0

/-- The finite critical Mellin mass obeys the explicit logarithmic lower
bound needed for the divergence argument. -/
theorem half_mul_log_le_criticalMellinMass {T : ℝ} (hT : 1 ≤ T) :
    ((1 : ℝ) / 2) * Real.log T ≤
      ∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t := by
  have hw : IntegrableOn (scalarEquation49Weight ((1 : ℝ) / 2)) (Ioc 0 T) :=
    integrableOn_criticalMellinWeight_Ioc (by linarith)
  have hinv : IntegrableOn (fun t : ℝ => 1 / (2 * t)) (Ioc 1 T) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT]
    apply ContinuousOn.div
    · exact continuousOn_const
    · exact continuousOn_const.mul continuousOn_id
    · intro t ht
      have : 0 < 2 * t := by linarith [ht.1]
      exact ne_of_gt this
  have hsmall : IntegrableOn (scalarEquation49Weight ((1 : ℝ) / 2)) (Ioc 1 T) :=
    hw.mono_set (fun t ht => ⟨by linarith [ht.1], ht.2⟩)
  have hpoint : ∀ t ∈ Ioc 1 T, 1 / (2 * t) ≤ scalarEquation49Weight ((1 : ℝ) / 2) t := by
    intro t ht
    simpa only [one_div] using harmonic_half_le_criticalMellinWeight ht.1.le
  have hcompare : (∫ t in Ioc 1 T, 1 / (2 * t)) ≤
      ∫ t in Ioc 1 T, scalarEquation49Weight ((1 : ℝ) / 2) t := by
    apply integral_mono_ae hinv hsmall
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hpoint t ht
  have hsubset : (∫ t in Ioc 1 T, scalarEquation49Weight ((1 : ℝ) / 2) t) ≤
      ∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t := by
    apply setIntegral_mono_set hw
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      unfold scalarEquation49Weight
      exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith [ht.1] : 0 ≤ 1 + t) _)
    · exact Filter.Eventually.of_forall fun t ht => ⟨by linarith [ht.1], ht.2⟩
  have hlog : (∫ t in Ioc 1 T, 1 / (2 * t)) = ((1 : ℝ) / 2) * Real.log T := by
    rw [← intervalIntegral.integral_of_le hT]
    rw [show (fun t : ℝ => 1 / (2 * t)) = fun t : ℝ => ((1 : ℝ) / 2) * t⁻¹ by
      funext t; ring]
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (by norm_num)
      (by linarith)]
    ring_nf
  rw [hlog] at hcompare
  exact hcompare.trans hsubset

/-- The literal truncated critical Mellin mass diverges along real cutoffs. -/
theorem tendsto_criticalMellinMass_Ioc_atTop :
    Tendsto (fun T : ℝ => ∫ t in Ioc 0 T,
      scalarEquation49Weight ((1 : ℝ) / 2) t) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro b
  refine Filter.eventually_atTop.2 ⟨max 1 (Real.exp (2 * b)), ?_⟩
  intro T hT
  have hT1 : 1 ≤ T := le_trans (le_max_left _ _) hT
  have hexpT : Real.exp (2 * b) ≤ T := le_trans (le_max_right _ _) hT
  have hlog : 2 * b ≤ Real.log T := by
    calc
      2 * b = Real.log (Real.exp (2 * b)) := (Real.log_exp _).symm
      _ ≤ Real.log T := Real.strictMonoOn_log.monotoneOn
        (by exact Real.exp_pos _) (by show 0 < T; linarith [hT1]) hexpT
  have hlower := half_mul_log_le_criticalMellinMass hT1
  nlinarith

end
end VPSP.R7CriticalTruncatedMellinMassDivergenceAtom

#print axioms VPSP.R7CriticalTruncatedMellinMassDivergenceAtom.tendsto_criticalMellinMass_Ioc_atTop
#print axioms VPSP.R7CriticalTruncatedMellinMassDivergenceAtom.harmonic_half_le_criticalMellinWeight
#print axioms VPSP.R7CriticalTruncatedMellinMassDivergenceAtom.half_mul_log_le_criticalMellinMass
