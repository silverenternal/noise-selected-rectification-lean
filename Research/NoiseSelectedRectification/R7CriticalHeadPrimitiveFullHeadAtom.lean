import Research.NoiseSelectedRectification.R7CriticalHeadPrimitiveEndpointAtom
import Research.NoiseSelectedRectification.R7LogTailCriticalUniformHeadKernelIntegrableAtom
import Research.NoiseSelectedRectification.R7LogTailCriticalHeadIntegralAtom
import Research.NoiseSelectedRectification.R7LogTailCriticalFullHeadAtom

/-!
# Critical scalar log-tail: primitive domination of the finite root head

This module derives a pointwise domination of the literal critical weighted
loss by the derivative of the root-normalized primitive.  The later integral
bridge remains finite-head only.
-/

namespace VPSP.R7CriticalHeadPrimitiveFullHeadAtom

open MeasureTheory Set Filter Topology
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7LogTailCriticalHeadComparisonAtom
open VPSP.R7LogTailCriticalHeadIntegralAtom
open VPSP.R7LogTailCriticalUniformHeadKernelIntegrableAtom
open VPSP.R7CriticalHeadPrimitiveDerivativeAtom
open VPSP.R7CriticalHeadPrimitiveIntervalIntegralAtom

noncomputable section

/-- The root-normalized comparison kernel times its derivative factor is
exactly the derivative of the critical head primitive. -/
theorem critical_root_kernel_mul_factor_eq_criticalHeadDerivative
    {T t : ℝ} (ht : 0 < t) :
    (scalarEquation49Weight ((1 : ℝ) / 2) t *
        (Real.exp (t - T) * (1 + T) / (2 * (1 + t)))) *
      ((2 * t ^ 2 + 1) / (1 + t)) =
      criticalHeadDerivative T t := by
  have h1t : 0 < 1 + t := by linarith
  have hsqrtt : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.2 ht)
  have hsqrt1t : Real.sqrt (1 + t) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h1t)
  have hsquare1t : (Real.sqrt (1 + t)) ^ 2 = 1 + t := Real.sq_sqrt h1t.le
  have hrpowt : t ^ (-((1 : ℝ) / 2)) = (Real.sqrt t)⁻¹ := by
    rw [show -((1 : ℝ) / 2) = -((1 : ℝ) / 2) by rfl, Real.rpow_neg ht.le]
    rw [← Real.sqrt_eq_rpow]
  have hrpow1t : (1 + t) ^ (-((1 : ℝ) / 2)) = (Real.sqrt (1 + t))⁻¹ := by
    rw [show -((1 : ℝ) / 2) = -((1 : ℝ) / 2) by rfl, Real.rpow_neg h1t.le]
    rw [← Real.sqrt_eq_rpow]
  unfold scalarEquation49Weight criticalHeadDerivative
  rw [hrpowt, hrpow1t]
  field_simp [hsqrtt, hsqrt1t]
  rw [hsquare1t]

/-- On the whole positive finite critical root head, the literal weighted
cutoff deficit is at most twice the primitive derivative. -/
theorem criticalWeightedDeficit_le_two_mul_criticalHeadDerivative
    {L T t : ℝ} (hT : 0 ≤ T) (ht : 0 < t) (htT : t ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    criticalWeightedDeficit L t ≤ 2 * criticalHeadDerivative T t := by
  have hbase := (critical_root_weighted_head_deficit_le hT ht.le htT rootT).2
  let k : ℝ := scalarEquation49Weight ((1 : ℝ) / 2) t *
    (Real.exp (t - T) * (1 + T) / (2 * (1 + t)))
  have hk : 0 ≤ k := by
    dsimp [k]
    have hw : 0 ≤ scalarEquation49Weight ((1 : ℝ) / 2) t := by
      unfold scalarEquation49Weight
      positivity
    have hratio : 0 ≤ Real.exp (t - T) * (1 + T) / (2 * (1 + t)) := by
      apply div_nonneg
      · exact mul_nonneg (Real.exp_nonneg _) (by linarith)
      · linarith
    exact mul_nonneg hw hratio
  have hfactor := critical_head_kernel_le_two_mul_derivative_expression hk ht.le
  have hkdef : k = scalarEquation49Weight ((1 : ℝ) / 2) t *
      (Real.exp (t - T) * (1 + T) / (2 * (1 + t))) := rfl
  rw [← hkdef] at hbase
  calc
    criticalWeightedDeficit L t ≤ k := hbase
    _ ≤ 2 * (k * ((2 * t ^ 2 + 1) / (1 + t))) := hfactor
    _ = 2 * criticalHeadDerivative T t := by
      rw [critical_root_kernel_mul_factor_eq_criticalHeadDerivative ht]

/-- The primitive is continuous on every nonnegative finite head. -/
theorem continuousOn_criticalHeadPrimitive_Icc {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (criticalHeadPrimitive T) (Icc 0 T) := by
  unfold criticalHeadPrimitive
  apply ContinuousOn.div
  · exact ((Real.continuous_exp.comp (continuous_id.sub continuous_const)).mul
      continuous_const |>.mul (Real.continuous_sqrt.comp continuous_id)).continuousOn
  · exact ((Real.continuous_sqrt.comp (continuous_const.add continuous_id)).pow 3).continuousOn
  · intro t ht
    exact pow_ne_zero _ (ne_of_gt (Real.sqrt_pos.2 (by linarith [ht.1])))

/-- The explicit derivative is nonnegative in the interior of a nonnegative
finite head. -/
theorem criticalHeadDerivative_nonneg_on_Ioo {T t : ℝ} (hT : 0 ≤ T)
    (ht : t ∈ Ioo 0 T) : 0 ≤ criticalHeadDerivative T t := by
  unfold criticalHeadDerivative
  apply mul_nonneg
  · apply div_nonneg
    · exact mul_nonneg (Real.exp_nonneg _) (by linarith)
    · exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (pow_nonneg (Real.sqrt_nonneg _) _)
  · apply div_nonneg
    · positivity
    · linarith [ht.1]

/-- The primitive derivative is integrable on every nonnegative finite head. -/
theorem intervalIntegrable_criticalHeadDerivative {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (criticalHeadDerivative T) volume 0 T := by
  apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
      (by
        simpa only [uIcc_of_le hT] using continuousOn_criticalHeadPrimitive_Icc hT)
  · intro t ht
    have ht' : t ∈ Ioo 0 T := by
      simpa only [min_eq_left hT, max_eq_right hT] using ht
    exact hasDerivAt_criticalHeadPrimitive ht'.1
  · intro t ht
    have ht' : t ∈ Ioo 0 T := by
      simpa only [min_eq_left hT, max_eq_right hT] using ht
    exact criticalHeadDerivative_nonneg_on_Ioo hT ht'

/-- The finite full-head integral of the primitive derivative is its terminal
primitive value; the zero-endpoint value is supplied by the proved right limit. -/
theorem intervalIntegral_criticalHeadDerivative_zero_T {T : ℝ} (hT : 0 < T) :
    (∫ t in (0 : ℝ)..T, criticalHeadDerivative T t) = criticalHeadPrimitive T T := by
  have hleft := VPSP.R7CriticalHeadPrimitiveEndpointAtom.tendsto_criticalHeadPrimitive_nhdsGT_zero T
  have hright : Tendsto (criticalHeadPrimitive T) (𝓝[<] T)
      (𝓝 (criticalHeadPrimitive T T)) := by
    have hcont : ContinuousAt (criticalHeadPrimitive T) T := by
      unfold criticalHeadPrimitive
      apply ContinuousAt.div
      · exact ((Real.continuous_exp.comp (continuous_id.sub continuous_const)).mul
          continuous_const |>.mul (Real.continuous_sqrt.comp continuous_id)).continuousAt
      · exact ((Real.continuous_sqrt.comp (continuous_const.add continuous_id)).pow 3).continuousAt
      · exact pow_ne_zero _ (ne_of_gt (Real.sqrt_pos.2 (by linarith)))
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (f := criticalHeadPrimitive T) (f' := criticalHeadDerivative T) hT
    (fun t ht => hasDerivAt_criticalHeadPrimitive ht.1)
    (intervalIntegrable_criticalHeadDerivative hT.le) hleft hright
  simpa using hftc

/-- The literal critical weighted deficit has a finite full-head integral
bounded by twice the terminal primitive value. -/
theorem criticalWeightedDeficit_fullHead_setIntegral_le_two_mul_primitive
    {L T : ℝ} (hT : 0 < T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    (∫ t in Ioc 0 T, criticalWeightedDeficit L t) ≤
      2 * criticalHeadPrimitive T T := by
  have hactual := VPSP.R7LogTailCriticalFullHeadAtom.integrableOn_criticalWeightedDeficit_fullHead (L := L) hT.le rootT
  have hactualInt : IntervalIntegrable (criticalWeightedDeficit L) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    exact hactual
  have hderiv := intervalIntegrable_criticalHeadDerivative hT.le
  have hmono : (∫ t in (0 : ℝ)..T, criticalWeightedDeficit L t) ≤
      ∫ t in (0 : ℝ)..T, 2 * criticalHeadDerivative T t := by
    apply intervalIntegral.integral_mono_on hT.le hactualInt (hderiv.const_mul 2)
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · simp [criticalWeightedDeficit, scalarEquation49Weight, criticalHeadDerivative]
    · exact criticalWeightedDeficit_le_two_mul_criticalHeadDerivative hT.le htpos ht.2 rootT
  calc
    (∫ t in Ioc 0 T, criticalWeightedDeficit L t) =
        ∫ t in (0 : ℝ)..T, criticalWeightedDeficit L t :=
      (intervalIntegral.integral_of_le hT.le).symm
    _ ≤ ∫ t in (0 : ℝ)..T, 2 * criticalHeadDerivative T t := hmono
    _ = 2 * ∫ t in (0 : ℝ)..T, criticalHeadDerivative T t :=
      intervalIntegral.integral_const_mul 2 _
    _ = 2 * criticalHeadPrimitive T T := by
      rw [intervalIntegral_criticalHeadDerivative_zero_T hT]

/-- At its terminal point, the root-normalized primitive reduces to the
standard square-root ratio. -/
theorem criticalHeadPrimitive_terminal_eq_sqrt_ratio {T : ℝ} (hT : 0 ≤ T) :
    criticalHeadPrimitive T T = Real.sqrt T / Real.sqrt (1 + T) := by
  have h1T : 0 < 1 + T := by linarith
  have hsqrt1T : Real.sqrt (1 + T) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h1T)
  have hsquare1T : (Real.sqrt (1 + T)) ^ 2 = 1 + T := Real.sq_sqrt h1T.le
  unfold criticalHeadPrimitive
  rw [show T - T = 0 by ring, Real.exp_zero]
  field_simp [hsqrt1T]
  rw [hsquare1T]
  ring

/-- The terminal primitive is at most one on every nonnegative root scale. -/
theorem criticalHeadPrimitive_terminal_le_one {T : ℝ} (hT : 0 ≤ T) :
    criticalHeadPrimitive T T ≤ 1 := by
  rw [criticalHeadPrimitive_terminal_eq_sqrt_ratio hT]
  have hden : 0 < Real.sqrt (1 + T) := Real.sqrt_pos.2 (by linarith)
  apply (div_le_iff₀ hden).2
  have hsqrt : Real.sqrt T ≤ Real.sqrt (1 + T) :=
    Real.sqrt_le_sqrt (by linarith)
  linarith

/-- Uniform finite-head bound for the literal critical weighted deficit. -/
theorem criticalWeightedDeficit_fullHead_setIntegral_le_two
    {L T : ℝ} (hT : 0 < T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    (∫ t in Ioc 0 T, criticalWeightedDeficit L t) ≤ 2 := by
  calc
    (∫ t in Ioc 0 T, criticalWeightedDeficit L t) ≤
        2 * criticalHeadPrimitive T T :=
      criticalWeightedDeficit_fullHead_setIntegral_le_two_mul_primitive hT rootT
    _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left
      (criticalHeadPrimitive_terminal_le_one hT.le) (by norm_num)
    _ = 2 := by ring


end
end VPSP.R7CriticalHeadPrimitiveFullHeadAtom

#print axioms VPSP.R7CriticalHeadPrimitiveFullHeadAtom.critical_root_kernel_mul_factor_eq_criticalHeadDerivative
#print axioms VPSP.R7CriticalHeadPrimitiveFullHeadAtom.criticalWeightedDeficit_le_two_mul_criticalHeadDerivative
#print axioms VPSP.R7CriticalHeadPrimitiveFullHeadAtom.intervalIntegrable_criticalHeadDerivative
#print axioms VPSP.R7CriticalHeadPrimitiveFullHeadAtom.intervalIntegral_criticalHeadDerivative_zero_T
#print axioms VPSP.R7CriticalHeadPrimitiveFullHeadAtom.criticalWeightedDeficit_fullHead_setIntegral_le_two_mul_primitive
#print axioms VPSP.R7CriticalHeadPrimitiveFullHeadAtom.criticalHeadPrimitive_terminal_eq_sqrt_ratio
#print axioms VPSP.R7CriticalHeadPrimitiveFullHeadAtom.criticalHeadPrimitive_terminal_le_one
#print axioms VPSP.R7CriticalHeadPrimitiveFullHeadAtom.criticalWeightedDeficit_fullHead_setIntegral_le_two
