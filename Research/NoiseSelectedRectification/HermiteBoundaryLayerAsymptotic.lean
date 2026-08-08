import Research.NoiseSelectedRectification.HermiteFiniteNoiseBoundaryLayer
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Sharp boundary-layer asymptotic

This file formalizes the dominated-convergence proof behind the fixed-refresh
`k^{-1/2}` Hermite multiplier.  The rescaled Student kernels converge to the
half-Gaussian and are uniformly dominated by the integrable Cauchy kernel
`1 / (1 + v^2)` via Bernoulli's inequality.
-/

namespace VPSP.HermiteBoundaryLayerAsymptotic

open Filter MeasureTheory Set
open VPSP.HermiteFiniteNoiseBoundaryLayer

noncomputable def rawScaledStudentKernel (n : ℕ) (v : ℝ) : ℝ :=
  1 / (1 + v ^ 2 / ((n + 1 : ℕ) : ℝ)) ^ (n + 2)

/-- Student kernel after `v = sqrt(n+1) u`, extended by zero outside its
expanding positive interval. -/
noncomputable def scaledStudentKernel (U : ℝ) (n : ℕ) (v : ℝ) : ℝ :=
  if v ∈ Set.Icc (0 : ℝ) (Real.sqrt ((n + 1 : ℕ) : ℝ) * U) then
    rawScaledStudentKernel n v
  else 0

noncomputable def studentIntegralAt (U : ℝ) (k : ℕ) : ℝ :=
  ∫ u in (0 : ℝ)..U, studentKernel k u

noncomputable def halfGaussian (v : ℝ) : ℝ :=
  if 0 ≤ v then Real.exp (-v ^ 2) else 0

theorem tendsto_untruncated_scaledStudentKernel (v : ℝ) :
    Tendsto
      (fun n : ℕ => 1 / (1 + v ^ 2 / ((n + 1 : ℕ) : ℝ)) ^ (n + 2))
      atTop (nhds (Real.exp (-v ^ 2))) := by
  have hbase : Tendsto
      (fun n : ℕ => (1 + v ^ 2 / ((n + 1 : ℕ) : ℝ)) ^ (n + 1))
      atTop (nhds (Real.exp (v ^ 2))) := by
    simpa only [Function.comp_apply] using
      ((Filter.tendsto_add_atTop_iff_nat 1).2
        (Real.tendsto_one_add_div_pow_exp (v ^ 2)))
  have hden : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
  have hone : Tendsto (fun n : ℕ => 1 + v ^ 2 / ((n + 1 : ℕ) : ℝ))
      atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hden)
  have hpow : Tendsto
      (fun n : ℕ => (1 + v ^ 2 / ((n + 1 : ℕ) : ℝ)) ^ (n + 2))
      atTop (nhds (Real.exp (v ^ 2))) := by
    convert hbase.mul hone using 1
    · funext n
      rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
    · simp
  have hquot := hpow.inv₀ (Real.exp_ne_zero (v ^ 2))
  simpa [one_div, Real.exp_neg] using hquot

theorem expanding_upper_tendsto_atTop {U : ℝ} (hU : 0 < U) :
    Tendsto (fun n : ℕ => Real.sqrt ((n + 1 : ℕ) : ℝ) * U) atTop atTop := by
  have hcast : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
  exact (Real.tendsto_sqrt_atTop.comp hcast).atTop_mul_const hU

theorem tendsto_scaledStudentKernel {U v : ℝ} (hU : 0 < U) :
    Tendsto (fun n : ℕ => scaledStudentKernel U n v) atTop
      (nhds (halfGaussian v)) := by
  rcases lt_or_ge v 0 with hv | hv
  · have hzero : ∀ n : ℕ, scaledStudentKernel U n v = 0 := by
      intro n
      simp [scaledStudentKernel, not_le_of_gt hv]
    simpa [halfGaussian, not_le_of_gt hv, hzero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0))
  · have hev : ∀ᶠ (n : ℕ) in atTop, v ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) * U :=
      (expanding_upper_tendsto_atTop hU).eventually (Filter.eventually_ge_atTop v)
    have heq : ∀ᶠ (n : ℕ) in atTop,
        scaledStudentKernel U n v =
          1 / (1 + v ^ 2 / ((n + 1 : ℕ) : ℝ)) ^ (n + 2) := by
      filter_upwards [hev] with n hn
      have hn' : v ≤ Real.sqrt ((n : ℝ) + 1) * U := by
        simpa only [Nat.cast_add, Nat.cast_one] using hn
      simp [scaledStudentKernel, rawScaledStudentKernel, hv, hn']
    simpa [halfGaussian, hv] using
      (tendsto_untruncated_scaledStudentKernel v).congr'
        (Filter.EventuallyEq.symm heq)

theorem scaledStudentKernel_measurable (U : ℝ) (n : ℕ) :
    Measurable (scaledStudentKernel U n) := by
  unfold scaledStudentKernel rawScaledStudentKernel
  apply Measurable.ite measurableSet_Icc
  · fun_prop
  · fun_prop

theorem halfGaussian_measurable : Measurable halfGaussian := by
  unfold halfGaussian
  apply Measurable.ite measurableSet_Ici <;> fun_prop

/-- Bernoulli's inequality provides an integrable bound independent of the
band index.  Keeping this estimate on the untruncated kernel is important for
the moving-boundary crossover, where the truncation radius depends on `n`. -/
theorem norm_rawScaledStudentKernel_le_cauchy (n : ℕ) (v : ℝ) :
    ‖rawScaledStudentKernel n v‖ ≤ (1 + v ^ 2)⁻¹ := by
  unfold rawScaledStudentKernel
  rw [Real.norm_eq_abs,
    abs_of_nonneg (by positivity :
      0 ≤ 1 / (1 + v ^ 2 / ((n + 1 : ℕ) : ℝ)) ^ (n + 2))]
  have hm : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hx : 0 ≤ v ^ 2 / ((n + 1 : ℕ) : ℝ) := div_nonneg (sq_nonneg v) hm.le
  have hbern := one_add_mul_le_pow (a := v ^ 2 / ((n + 1 : ℕ) : ℝ))
    (by linarith) (n + 2)
  have hscale : v ^ 2 ≤
      ((n + 2 : ℕ) : ℝ) * (v ^ 2 / ((n + 1 : ℕ) : ℝ)) := by
    calc
      v ^ 2 = ((n + 1 : ℕ) : ℝ) *
          (v ^ 2 / ((n + 1 : ℕ) : ℝ)) := by field_simp
      _ ≤ ((n + 2 : ℕ) : ℝ) *
          (v ^ 2 / ((n + 1 : ℕ) : ℝ)) := by
        exact mul_le_mul_of_nonneg_right (by norm_num) hx
  have hdenom : 1 + v ^ 2 ≤
      (1 + v ^ 2 / ((n + 1 : ℕ) : ℝ)) ^ (n + 2) :=
    (by
      apply le_trans (b := 1 + ((n + 2 : ℕ) : ℝ) *
        (v ^ 2 / ((n + 1 : ℕ) : ℝ)))
      · linarith
      · exact hbern)
  simpa only [inv_eq_one_div] using
    one_div_le_one_div_of_le (by positivity : 0 < 1 + v ^ 2) hdenom

/-- Bernoulli's inequality provides an integrable bound independent of the
band index and of the truncation radius. -/
theorem norm_scaledStudentKernel_le_cauchy (U : ℝ) (n : ℕ) (v : ℝ) :
    ‖scaledStudentKernel U n v‖ ≤ (1 + v ^ 2)⁻¹ := by
  by_cases hmem : v ∈ Set.Icc (0 : ℝ) (Real.sqrt ((n + 1 : ℕ) : ℝ) * U)
  · rw [scaledStudentKernel, if_pos hmem]
    exact norm_rawScaledStudentKernel_le_cauchy n v
  · rw [scaledStudentKernel, if_neg hmem, norm_zero]
    positivity

/-- The whole-line scaled kernel integral is exactly the rescaled truncated
Student integral. -/
theorem integral_scaledStudentKernel_eq {U : ℝ} (n : ℕ) (hU : 0 ≤ U) :
    (∫ v : ℝ, scaledStudentKernel U n v) =
      Real.sqrt ((n + 1 : ℕ) : ℝ) * studentIntegralAt U (n + 1) := by
  let m : ℝ := Real.sqrt ((n + 1 : ℕ) : ℝ)
  have hm : 0 < m := by
    dsimp [m]
    positivity
  have hm0 : m ≠ 0 := ne_of_gt hm
  have hm2 : m ^ 2 = ((n + 1 : ℕ) : ℝ) := by
    dsimp [m]
    exact Real.sq_sqrt (by positivity)
  have hfun : scaledStudentKernel U n =
      (Set.Icc (0 : ℝ) (m * U)).indicator (rawScaledStudentKernel n) := by
    funext v
    simp [scaledStudentKernel, Set.indicator, m]
  have hscale : ∀ u : ℝ,
      rawScaledStudentKernel n (u * m) = studentKernel (n + 1) u := by
    intro u
    unfold rawScaledStudentKernel studentKernel
    have hcast : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [show n + 1 + 1 = n + 2 by omega]
    congr 2
    field_simp
    nlinarith
  calc
    (∫ v : ℝ, scaledStudentKernel U n v) =
        ∫ v in Set.Icc (0 : ℝ) (m * U), rawScaledStudentKernel n v := by
      rw [hfun, MeasureTheory.integral_indicator measurableSet_Icc]
    _ = ∫ v in (0 : ℝ)..m * U, rawScaledStudentKernel n v := by
      rw [intervalIntegral.integral_of_le (mul_nonneg hm.le hU),
        MeasureTheory.integral_Icc_eq_integral_Ioc]
    _ = m * (∫ u in (0 : ℝ)..U, rawScaledStudentKernel n (u * m)) := by
      simpa [mul_comm] using
        (intervalIntegral.mul_integral_comp_mul_right (a := (0 : ℝ))
          (b := U) (f := rawScaledStudentKernel n) m).symm
    _ = m * studentIntegralAt U (n + 1) := by
      unfold studentIntegralAt
      congr 1
      apply intervalIntegral.integral_congr
      intro u _
      exact hscale u
    _ = Real.sqrt ((n + 1 : ℕ) : ℝ) * studentIntegralAt U (n + 1) := rfl

theorem integral_halfGaussian :
    (∫ v : ℝ, halfGaussian v) = Real.sqrt Real.pi / 2 := by
  have hfun : halfGaussian =
      (Set.Ici (0 : ℝ)).indicator (fun v : ℝ => Real.exp (-1 * v ^ 2)) := by
    funext v
    simp [halfGaussian, Set.indicator]
  calc
    (∫ v : ℝ, halfGaussian v) =
        ∫ v in Set.Ici (0 : ℝ), Real.exp (-1 * v ^ 2) := by
      rw [hfun, MeasureTheory.integral_indicator measurableSet_Ici]
    _ = ∫ v in Set.Ioi (0 : ℝ), Real.exp (-1 * v ^ 2) := by
      rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    _ = Real.sqrt (Real.pi / 1) / 2 := integral_gaussian_Ioi 1
    _ = Real.sqrt Real.pi / 2 := by norm_num

theorem tendsto_integral_scaledStudentKernel {U : ℝ} (hU : 0 < U) :
    Tendsto (fun n : ℕ => ∫ v : ℝ, scaledStudentKernel U n v)
      atTop (nhds (Real.sqrt Real.pi / 2)) := by
  have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun v : ℝ => (1 + v ^ 2)⁻¹)
    (fun n => (scaledStudentKernel_measurable U n).aestronglyMeasurable)
    integrable_inv_one_add_sq
    (fun n => Filter.Eventually.of_forall (norm_scaledStudentKernel_le_cauchy U n))
    (Filter.Eventually.of_forall (fun v => tendsto_scaledStudentKernel hU))
  simpa [integral_halfGaussian] using hdom

theorem tendsto_sqrt_mul_studentIntegralAt_shifted {U : ℝ} (hU : 0 < U) :
    Tendsto
      (fun n : ℕ => Real.sqrt ((n + 1 : ℕ) : ℝ) * studentIntegralAt U (n + 1))
      atTop (nhds (Real.sqrt Real.pi / 2)) := by
  exact (tendsto_integral_scaledStudentKernel hU).congr'
    (Filter.Eventually.of_forall (fun n => integral_scaledStudentKernel_eq n hU.le))

/-- Sharp fixed-refresh asymptotic for the exact candidate odd-chaos
multiplier. -/
theorem tendsto_sqrt_mul_oddBandMultiplier_shifted {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto
      (fun n : ℕ => Real.sqrt ((n + 1 : ℕ) : ℝ) *
        VPSP.HermiteFiniteNoiseOrdering.oddBandMultiplier r (n + 1))
      atTop
      (nhds ((r / correlationSine r) * (Real.sqrt Real.pi / 2))) := by
  have hs : 0 < correlationSine r := correlationSine_pos hr0 hr1
  have hU : 0 < correlationSine r / r := div_pos hs hr0
  have hbase :=
    (tendsto_sqrt_mul_studentIntegralAt_shifted hU).const_mul (r / correlationSine r)
  apply hbase.congr'
  apply Filter.Eventually.of_forall
  intro n
  change (r / correlationSine r) *
      (Real.sqrt ((n + 1 : ℕ) : ℝ) *
        studentIntegralAt (correlationSine r / r) (n + 1)) =
    Real.sqrt ((n + 1 : ℕ) : ℝ) *
      VPSP.HermiteFiniteNoiseOrdering.oddBandMultiplier r (n + 1)
  rw [VPSP.HermiteFiniteNoiseBoundaryLayer.oddBandMultiplier_eq_truncatedStudent
    (n + 1) hr0 hr1]
  unfold truncatedStudentIntegral studentIntegralAt
  ring

end VPSP.HermiteBoundaryLayerAsymptotic

#print axioms VPSP.HermiteBoundaryLayerAsymptotic.tendsto_untruncated_scaledStudentKernel
#print axioms VPSP.HermiteBoundaryLayerAsymptotic.expanding_upper_tendsto_atTop
#print axioms VPSP.HermiteBoundaryLayerAsymptotic.tendsto_scaledStudentKernel
#print axioms VPSP.HermiteBoundaryLayerAsymptotic.scaledStudentKernel_measurable
#print axioms VPSP.HermiteBoundaryLayerAsymptotic.halfGaussian_measurable
#print axioms VPSP.HermiteBoundaryLayerAsymptotic.norm_rawScaledStudentKernel_le_cauchy
#print axioms VPSP.HermiteBoundaryLayerAsymptotic.norm_scaledStudentKernel_le_cauchy
#print axioms VPSP.HermiteBoundaryLayerAsymptotic.integral_scaledStudentKernel_eq
#print axioms VPSP.HermiteBoundaryLayerAsymptotic.integral_halfGaussian
#print axioms VPSP.HermiteBoundaryLayerAsymptotic.tendsto_integral_scaledStudentKernel
#print axioms VPSP.HermiteBoundaryLayerAsymptotic.tendsto_sqrt_mul_studentIntegralAt_shifted
#print axioms VPSP.HermiteBoundaryLayerAsymptotic.tendsto_sqrt_mul_oddBandMultiplier_shifted
