import Research.NoiseSelectedRectification.R7CriticalMellinRemainderTailAtom
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace VPSP.R7CriticalMellinExactConstantAtom

open Filter MeasureTheory Set
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7CriticalMellinRemainderTailAtom
noncomputable section

def criticalMellinRemainderPrimitive (t : ℝ) : ℝ :=
  2 * Real.log (Real.sqrt t + Real.sqrt (1 + t)) - Real.log (1 + t)

theorem hasDerivAt_criticalMellinRemainderPrimitive {t : ℝ} (ht : 0 < t) :
    HasDerivAt criticalMellinRemainderPrimitive (criticalMellinLogRemainder t) t := by
  have htne : t ≠ 0 := ne_of_gt ht
  have h1t : 0 < 1 + t := by linarith
  have h1tne : 1 + t ≠ 0 := ne_of_gt h1t
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hsne : Real.sqrt t ≠ 0 := ne_of_gt hs
  have hs1 : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.2 h1t
  have hs1ne : Real.sqrt (1 + t) ≠ 0 := ne_of_gt hs1
  have hsum : 0 < Real.sqrt t + Real.sqrt (1 + t) := by positivity
  have hsqrt : HasDerivAt (fun x : ℝ => Real.sqrt x) (1 / (2 * Real.sqrt t)) t := by
    simpa [one_div] using (hasDerivAt_id t).sqrt htne
  have hadd : HasDerivAt (fun x : ℝ => 1 + x) 1 t := by
    rw [show (fun x : ℝ => 1 + x) = ((fun _ : ℝ => 1) + id) by
      funext x
      rfl]
    simpa only [zero_add] using (hasDerivAt_const t 1).add (hasDerivAt_id t)
  have hsqrt1 : HasDerivAt (fun x : ℝ => Real.sqrt (1 + x))
      (1 / (2 * Real.sqrt (1 + t))) t := by
    simpa [one_div] using hadd.sqrt h1tne
  have hlogsum : HasDerivAt (fun x : ℝ => Real.log (Real.sqrt x + Real.sqrt (1 + x)))
      ((1 / (2 * Real.sqrt t) + 1 / (2 * Real.sqrt (1 + t))) /
        (Real.sqrt t + Real.sqrt (1 + t))) t := by
    exact (hsqrt.add hsqrt1).log hsum.ne'
  have hlogone : HasDerivAt (fun x : ℝ => Real.log (1 + x)) ((1 : ℝ) / (1 + t)) t := by
    simpa [one_div] using hadd.log h1tne
  have hraw := (hlogsum.const_mul 2).sub hlogone
  have hsqt : (Real.sqrt t)^2 = t := Real.sq_sqrt ht.le
  have hsq1 : (Real.sqrt (1+t))^2 = 1+t := Real.sq_sqrt h1t.le
  have hrpowt : t ^ (-((1 : ℝ) / 2)) = (Real.sqrt t)⁻¹ := by
    rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
  have hrpow1 : (1+t) ^ (-((1 : ℝ) / 2)) = (Real.sqrt (1+t))⁻¹ := by
    rw [Real.rpow_neg h1t.le, ← Real.sqrt_eq_rpow]
  change HasDerivAt
    ((fun y : ℝ => 2 * Real.log (Real.sqrt y + Real.sqrt (1 + y))) -
      fun x : ℝ => Real.log (1 + x)) (criticalMellinLogRemainder t) t
  rw [show criticalMellinLogRemainder t =
      scalarEquation49Weight ((1 : ℝ) / 2) t - (1+t)⁻¹ by rfl]
  unfold scalarEquation49Weight
  rw [hrpowt, hrpow1]
  have hderiv : (Real.sqrt t)⁻¹ * (Real.sqrt (1+t))⁻¹ - (1+t)⁻¹ =
      2 * ((1 / (2 * Real.sqrt t) + 1 / (2 * Real.sqrt (1+t))) /
        (Real.sqrt t + Real.sqrt (1+t))) - 1 / (1+t) := by
    field_simp [hsne, hs1ne, ne_of_gt hsum]
    nlinarith [hsqt, hsq1]
  rw [hderiv]
  exact hraw



 theorem tendsto_criticalMellinRemainderPrimitive_zero :
    Tendsto criticalMellinRemainderPrimitive (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 0) := by
  have hsum : ContinuousAt (fun t : ℝ => Real.sqrt t + Real.sqrt (1+t)) 0 := by
    exact (Real.continuous_sqrt.continuousAt.add
      (Real.continuous_sqrt.comp (continuous_const.add continuous_id)).continuousAt)
  have hsum0 : Real.sqrt (0 : ℝ) + Real.sqrt (1 + (0 : ℝ)) ≠ 0 := by norm_num
  have hlogsum : ContinuousAt (fun t : ℝ => Real.log (Real.sqrt t + Real.sqrt (1+t))) 0 :=
    hsum.log hsum0
  have hlogone : ContinuousAt (fun t : ℝ => Real.log (1+t)) 0 := by
    apply (continuousAt_const.add continuousAt_id).log
    norm_num
  have hcont : ContinuousAt criticalMellinRemainderPrimitive 0 := by
    unfold criticalMellinRemainderPrimitive
    exact (hlogsum.const_mul 2).sub hlogone
  convert hcont.tendsto.mono_left nhdsWithin_le_nhds using 1 <;> norm_num [criticalMellinRemainderPrimitive]

 theorem setIntegral_criticalMellinLogRemainder_Ioc_zero_eq_primitive {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in Ioc 0 T, criticalMellinLogRemainder t) = criticalMellinRemainderPrimitive T := by
  rcases eq_or_lt_of_le hT with rfl | hT
  · simp [criticalMellinRemainderPrimitive]
  have hinter : IntervalIntegrable criticalMellinLogRemainder volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    exact integrableOn_criticalMellinLogRemainder_Ioi_zero.mono_set (fun t ht => ht.1)
  have hright : Tendsto criticalMellinRemainderPrimitive (nhdsWithin T (Iio T))
      (nhds (criticalMellinRemainderPrimitive T)) :=
    (hasDerivAt_criticalMellinRemainderPrimitive hT).continuousAt.tendsto.mono_left inf_le_left
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (f := criticalMellinRemainderPrimitive) (f' := criticalMellinLogRemainder)
    hT (fun t ht => hasDerivAt_criticalMellinRemainderPrimitive ht.1) hinter
    tendsto_criticalMellinRemainderPrimitive_zero hright
  rw [intervalIntegral.integral_of_le hT.le] at hftc
  simpa using hftc


 theorem tendsto_criticalMellinRemainderPrimitive_atTop :
    Tendsto criticalMellinRemainderPrimitive atTop (nhds (Real.log 4)) := by
  have hinv : Tendsto (fun t : ℝ => 1 / (1+t)) atTop (nhds 0) := by
    have hden : Tendsto (fun t : ℝ => 1+t) atTop atTop := by
      simpa [add_comm] using (Filter.tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    exact tendsto_const_nhds.div_atTop hden
  have hquot : Tendsto (fun t : ℝ => t / (1+t)) atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    have heq : ∀ᶠ t : ℝ in atTop, t / (1+t) = 1 - 1 / (1+t) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      field_simp
      ring
    convert Tendsto.congr' (Filter.EventuallyEq.symm heq) h using 1 <;> norm_num
  have hsqrtquot : Tendsto (fun t : ℝ => Real.sqrt (t / (1+t))) atTop (nhds 1) := by
    change Tendsto ((fun x : ℝ => Real.sqrt x) ∘ fun t : ℝ => t / (1+t)) atTop (nhds 1)
    simpa only [Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp hquot
  have hratio : Tendsto (fun t : ℝ => Real.sqrt t / Real.sqrt (1+t)) atTop (nhds 1) := by
    refine hsqrtquot.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [← Real.sqrt_div ht (1+t)]
  have hq : Tendsto (fun t : ℝ =>
      (Real.sqrt t + Real.sqrt (1+t)) ^ 2 / (1+t)) atTop (nhds 4) := by
    have h := (hratio.const_add 1).pow 2
    have heq : ∀ᶠ t : ℝ in atTop,
        (Real.sqrt t + Real.sqrt (1+t)) ^ 2 / (1+t) =
          (1 + Real.sqrt t / Real.sqrt (1+t)) ^ 2 := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hden : Real.sqrt (1+t) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by linarith))
      have hsqt : (Real.sqrt t)^2 = t := Real.sq_sqrt ht
      have hsq1 : (Real.sqrt (1+t))^2 = 1+t := Real.sq_sqrt (by linarith)
      field_simp
      nlinarith
    have hh := Tendsto.congr' (Filter.EventuallyEq.symm heq) h
    norm_num at hh ⊢
    exact hh
  have hlogq : Tendsto (fun t : ℝ =>
      Real.log ((Real.sqrt t + Real.sqrt (1+t)) ^ 2 / (1+t))) atTop (nhds (Real.log 4)) := by
    exact (Real.continuousAt_log (by norm_num : (4:ℝ) ≠ 0)).tendsto.comp hq
  refine hlogq.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hsum : Real.sqrt t + Real.sqrt (1+t) ≠ 0 := ne_of_gt (by positivity)
  have hden : 1+t ≠ 0 := ne_of_gt (by linarith)
  unfold criticalMellinRemainderPrimitive
  rw [Real.log_div (pow_ne_zero _ hsum) hden, Real.log_pow]
  ring

 theorem criticalMellinLogRemainder_integral_eq_log_four :
    (∫ t in Ioi (0 : ℝ), criticalMellinLogRemainder t) = Real.log 4 := by
  have hfinite := tendsto_setIntegral_criticalMellinLogRemainder_Ioc_atTop
  have hprimitive : Tendsto (fun T : ℝ =>
      ∫ t in Ioc 0 T, criticalMellinLogRemainder t) atTop (nhds (Real.log 4)) := by
    refine tendsto_criticalMellinRemainderPrimitive_atTop.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact (setIntegral_criticalMellinLogRemainder_Ioc_zero_eq_primitive hT).symm
  exact tendsto_nhds_unique hfinite hprimitive


 theorem tendsto_criticalMellinMass_sub_log_atTop_eq_log_four :
    Tendsto (fun T : ℝ =>
      (∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t) - Real.log T)
      atTop (nhds (Real.log 4)) := by
  rw [← criticalMellinLogRemainder_integral_eq_log_four]
  exact tendsto_criticalMellinMass_sub_log_atTop

end
end VPSP.R7CriticalMellinExactConstantAtom

#print axioms VPSP.R7CriticalMellinExactConstantAtom.hasDerivAt_criticalMellinRemainderPrimitive
#print axioms VPSP.R7CriticalMellinExactConstantAtom.tendsto_criticalMellinRemainderPrimitive_zero
#print axioms VPSP.R7CriticalMellinExactConstantAtom.setIntegral_criticalMellinLogRemainder_Ioc_zero_eq_primitive
#print axioms VPSP.R7CriticalMellinExactConstantAtom.tendsto_criticalMellinRemainderPrimitive_atTop
#print axioms VPSP.R7CriticalMellinExactConstantAtom.criticalMellinLogRemainder_integral_eq_log_four
#print axioms VPSP.R7CriticalMellinExactConstantAtom.tendsto_criticalMellinMass_sub_log_atTop_eq_log_four
