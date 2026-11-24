import Research.NoiseSelectedRectification.R7CriticalMellinDivergenceAtom

namespace VPSP.R7CriticalMellinUpperAtom
open MeasureTheory Set
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7CriticalNormalizerHeadBridgeAtom
noncomputable section

theorem criticalMellinWeight_le_inv {t : ℝ} (ht : 1 ≤ t) :
    scalarEquation49Weight ((1:ℝ)/2) t ≤ t⁻¹ := by
  have ht0 : 0 < t := by linarith
  have h1 : 0 < 1+t := by linarith
  have ha : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  have hb : 0 < Real.sqrt (1+t) := Real.sqrt_pos.2 h1
  have hsqA : (Real.sqrt t)^2=t := Real.sq_sqrt ht0.le
  have hsqB : (Real.sqrt (1+t))^2=1+t := Real.sq_sqrt h1.le
  have hs : t ≤ Real.sqrt t * Real.sqrt (1+t) := by
    apply (sq_le_sq₀ (by linarith) (mul_nonneg ha.le hb.le)).mp
    rw [mul_pow, hsqA, hsqB]
    nlinarith
  have hi : 1 / (Real.sqrt t * Real.sqrt (1+t)) ≤ 1/t :=
    one_div_le_one_div_of_le ht0 (by simpa [one_div] using hs)
  have hrt : t ^ (-((1:ℝ)/2))=(Real.sqrt t)⁻¹ := by rw [Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow]
  have hr1 : (1+t)^(-((1:ℝ)/2))=(Real.sqrt (1+t))⁻¹ := by rw [Real.rpow_neg h1.le, ← Real.sqrt_eq_rpow]
  unfold scalarEquation49Weight
  rw [hrt,hr1]
  calc
    (Real.sqrt t)⁻¹*(Real.sqrt (1+t))⁻¹ = 1/(Real.sqrt t*Real.sqrt (1+t)) := by field_simp
    _ ≤ 1/t := hi
    _ = t⁻¹ := by simp [one_div]

/-- Bridge lemma: lifting the pointwise Mellin upper bound
`scalarEquation49Weight (1/2) t ≤ t⁻¹` for `t ≥ 1` to the truncation integral
yields `∫_{1}^{T} scalarEquation49Weight (1/2) ≤ ∫_{1}^{T} t⁻¹ = Real.log T`.
This is the Mellin upper half of the truncation upper bound
`∫_{0}^{T} scalarEquation49Weight (1/2) ≤ 2 + Real.log T`. -/
theorem criticalMellinUpper_le_truncationUpper {T : ℝ} (hT : 1 ≤ T) :
    (∫ t in Ioc 1 T, scalarEquation49Weight ((1:ℝ)/2) t) ≤ Real.log T := by
  have hw : IntegrableOn (scalarEquation49Weight ((1 : ℝ) / 2)) (Ioc 0 T) :=
    VPSP.R7CriticalNormalizerHeadBridgeAtom.integrableOn_criticalMellinWeight_Ioc
      (T := T) (by linarith)
  have hsub : Ioc (1 : ℝ) T ⊆ Ioc 0 T := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  have hw1 : IntegrableOn (scalarEquation49Weight ((1 : ℝ) / 2)) (Ioc 1 T) :=
    hw.mono_set hsub
  have hi : IntegrableOn (fun t : ℝ => t⁻¹) (Ioc 1 T) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT]
    exact continuousOn_inv₀.mono (fun t ht => ne_of_gt (by linarith [ht.1]))
  calc
    (∫ t in Ioc 1 T, scalarEquation49Weight ((1 : ℝ) / 2) t)
        ≤ ∫ t in Ioc 1 T, t⁻¹ := by
      apply integral_mono_ae hw1 hi
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact criticalMellinWeight_le_inv (by linarith [ht.1])
    _ = Real.log T := by
      rw [← intervalIntegral.integral_of_le hT, integral_inv_of_pos (by norm_num)
        (by linarith)]
      norm_num

end
end VPSP.R7CriticalMellinUpperAtom
#print axioms VPSP.R7CriticalMellinUpperAtom.criticalMellinUpper_le_truncationUpper
