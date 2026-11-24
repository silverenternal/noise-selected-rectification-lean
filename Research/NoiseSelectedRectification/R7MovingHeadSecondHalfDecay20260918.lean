import Research.NoiseSelectedRectification.R7LogTailCriticalSecondHalfAtom

namespace VPSP.R7MovingHeadSecondHalfDecay20260918
open Filter MeasureTheory Set Topology
open Filter Topology
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7LogTailCriticalSecondHalfAtom
open VPSP.R7LogTailCriticalUniformHeadKernelIntegrableAtom
open VPSP.R7LogTailCriticalHeadComparisonAtom
noncomputable section

lemma weight_half_le_inv (t : ℝ) (ht : 0 < t) :
    scalarEquation49Weight ((1 : ℝ) / 2) t ≤ 1 / t := by
  have ht0 : 0 ≤ t := ht.le
  have h1 : 0 ≤ 1 + t := by linarith
  have hprod : 0 ≤ t * (1+t) := mul_nonneg ht0 h1
  have hs0 : 0 ≤ Real.sqrt (t * (1+t)) := Real.sqrt_nonneg _
  have hs2 : (Real.sqrt (t * (1+t))) ^ 2 = t * (1+t) := Real.sq_sqrt hprod
  have hst : t ≤ Real.sqrt (t * (1+t)) := by
    nlinarith
  have hinv : (Real.sqrt (t * (1+t)))⁻¹ ≤ t⁻¹ := by
    exact (inv_le_inv₀ (by positivity) (by positivity)).2 hst
  have hweight : scalarEquation49Weight ((1 : ℝ) / 2) t =
      (Real.sqrt (t * (1+t)))⁻¹ := by
    unfold scalarEquation49Weight
    rw [Real.rpow_neg ht0 ((1:ℝ)/2), Real.rpow_neg h1 ((1:ℝ)/2)]
    rw [← mul_inv]
    rw [← Real.mul_rpow ht0 h1]
    rw [Real.sqrt_eq_rpow]
  rw [hweight]
  simpa [one_div] using hinv

theorem criticalWeightedDeficit_secondHalf_setIntegral_le_two_div
    {L T : ℝ} (hT : 2 ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    (∫ t in Ioc (T / 2) T, criticalWeightedDeficit L t) ≤ 2 / T := by
  have hdef := integrableOn_criticalWeightedDeficit_secondHalf (L := L) (T := T) (by linarith) rootT
  have hexp := integrableOn_exp_sub_secondHalf T
  have hscaled : IntegrableOn (fun t : ℝ => Real.exp (t-T) * (2/T)) (Ioc (T/2) T) := by
    change Integrable (fun t : ℝ => Real.exp (t-T) * (2/T))
      (volume.restrict (Ioc (T/2) T))
    simpa [mul_comm] using hexp.const_mul (2/T)
  have hmono : (∫ t in Ioc (T / 2) T, criticalWeightedDeficit L t) ≤
      ∫ t in Ioc (T / 2) T, Real.exp (t-T) * (2/T) := by
    apply integral_mono_ae hdef hscaled
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hpoint := (critical_root_weighted_head_deficit_le (L := L) (T := T)
      (t := t) (by linarith) (by linarith [ht.1]) ht.2 rootT).2
    have htpos : 0 < t := by linarith [ht.1, hT]
    have hwt := weight_half_le_inv t htpos
    have hratio : (1 + T) / (2 * (1 + t)) ≤ 1 := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * (1+t))).2
      linarith [ht.1]
    have hposratio : 0 ≤ (1 + T) / (2 * (1+t)) := by positivity
    have hwt' : scalarEquation49Weight ((1 : ℝ) / 2) t ≤ 2/T := by
      apply le_trans hwt
      apply (div_le_div_iff₀ htpos (by positivity : 0 < T)).2
      nlinarith [ht.1]
    have hcoef : scalarEquation49Weight ((1 : ℝ) / 2) t * ((1+T)/(2*(1+t))) ≤ 2/T := by
      calc
        scalarEquation49Weight ((1 : ℝ) / 2) t * ((1+T)/(2*(1+t))) ≤
            (2/T) * ((1+T)/(2*(1+t))) := mul_le_mul_of_nonneg_right hwt' hposratio
        _ ≤ 2/T := by exact mul_le_of_le_one_right (by positivity) hratio
    calc
      criticalWeightedDeficit L t ≤ scalarEquation49Weight ((1 : ℝ) / 2) t *
          (Real.exp (t-T) * (1+T)/(2*(1+t))) := hpoint
      _ = Real.exp (t-T) * (scalarEquation49Weight ((1 : ℝ) / 2) t * ((1+T)/(2*(1+t)))) := by ring
      _ ≤ Real.exp (t-T) * (2/T) := mul_le_mul_of_nonneg_left hcoef (Real.exp_nonneg _)
  calc
    (∫ t in Ioc (T / 2) T, criticalWeightedDeficit L t) ≤
      ∫ t in Ioc (T / 2) T, Real.exp (t-T) * (2/T) := hmono
    _ = (2/T) * (∫ t in Ioc (T / 2) T, Real.exp (t-T)) := by
      calc
        (∫ t in Ioc (T / 2) T, Real.exp (t-T) * (2/T)) =
            ∫ t in Ioc (T / 2) T, (2/T) * Real.exp (t-T) := by
              apply integral_congr_ae
              filter_upwards [] with t
              ring
        _ = (2/T) * (∫ t in Ioc (T / 2) T, Real.exp (t-T)) := by
              rw [MeasureTheory.integral_const_mul]
    _ ≤ 2/T := by
      have hcoefnonneg : 0 ≤ (2 : ℝ) / T :=
        div_nonneg (by norm_num) (by linarith [hT])
      simpa using (mul_le_mul_of_nonneg_left
        (setIntegral_exp_sub_secondHalf_le_one (T := T) (by linarith))
          hcoefnonneg)

/-- Along natural physical cutoffs, the second-half boundary layer vanishes.
The only model-specific input is the already proved critical-root growth
`2 * L ≤ T`; this turns the sharp `2/T` estimate into a `1/n` squeeze. -/
theorem tendsto_criticalWeightedDeficit_secondHalf_nat_atTop_zero
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ =>
      ∫ t in Ioc (T n / 2) (T n), criticalWeightedDeficit (n : ℝ) t)
      atTop (nhds 0) := by
  have hupper : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hroot_lower := VPSP.R7LogTailCriticalRootGrowthAtom.two_mul_L_le_of_critical_root
      (hT n) (hroot n)
    have hT_one : 2 ≤ T n := by
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    apply setIntegral_nonneg measurableSet_Ioc
    intro t ht
    exact (criticalWeightedDeficit_secondHalf_le_exp hT_one ht (hroot n)).1
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hroot_lower := VPSP.R7LogTailCriticalRootGrowthAtom.two_mul_L_le_of_critical_root
      (hT n) (hroot n)
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hT_one : 2 ≤ T n := by linarith
    calc
      (∫ t in Ioc (T n / 2) (T n), criticalWeightedDeficit (n : ℝ) t) ≤
          2 / T n := criticalWeightedDeficit_secondHalf_setIntegral_le_two_div
            hT_one (hroot n)
      _ ≤ 1 / (n : ℝ) := by
        apply (div_le_div_iff₀ (by linarith : 0 < T n) (by positivity : 0 < (n : ℝ))).2
        linarith
end
end VPSP.R7MovingHeadSecondHalfDecay20260918
