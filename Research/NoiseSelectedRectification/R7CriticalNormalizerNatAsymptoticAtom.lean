import Research.NoiseSelectedRectification.R7CriticalMellinSharpLowerAtom
import Research.NoiseSelectedRectification.R7CriticalNormalizerLogBoundsAtom
import Research.NoiseSelectedRectification.R7CriticalRootNatAsymptoticAtom
import Research.NoiseSelectedRectification.R7LogTailCriticalLinearUpperAtom
import Research.NoiseSelectedRectification.R7LogTailCriticalRootGrowthAtom

/-!
# Critical scalar log-tail: natural-cutoff normalizer asymptotic

A sequence of literal nonnegative critical roots at integer cutoffs has
normalizer ratio `K / log n` tending to one.  The proof combines the sharp
finite-head lower bound with the uniform tail upper bound and coarse root
sandwich; it makes no claim about a second-order constant.
-/

namespace VPSP.R7CriticalNormalizerNatAsymptoticAtom

open Filter
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7LogTailCriticalRootGrowthAtom
open VPSP.R7LogTailCriticalLinearUpperAtom
open VPSP.R7CriticalNormalizerLogBoundsAtom
open VPSP.R7CriticalMellinSharpLowerAtom
open VPSP.R7CriticalRootNatAsymptoticAtom

noncomputable section

private theorem tendsto_log_const_mul_add_div_log_nat (c a : ℝ) (hc : c ≠ 0) :
    Tendsto (fun n : ℕ => (Real.log (c * (n : ℝ)) + a) / Real.log (n : ℝ)) atTop (nhds 1) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => (Real.log (n : ℝ))⁻¹) atTop (nhds 0) :=
    hlog.inv_tendsto_atTop
  have hmain : Tendsto (fun n : ℕ => 1 + (Real.log c + a) * (Real.log (n : ℝ))⁻¹)
      atTop (nhds 1) := by
    simpa using (tendsto_const_nhds.add (hinv.const_mul (Real.log c + a)))
  apply hmain.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (lt_trans zero_lt_one hn))
  have hlog0 : Real.log (n : ℝ) ≠ 0 := by
    apply ne_of_gt
    exact Real.log_pos (by exact_mod_cast hn)
  rw [Real.log_mul hc hn0]
  field_simp
  ring_nf

/-- Along any selected nonnegative literal critical roots at natural cutoffs,
the actual equation-(49) normalizer has the unit logarithmic leading ratio. -/
theorem tendsto_critical_normalizer_div_log_nat
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ, scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ => scalarEquation49K (n : ℝ) ((1 : ℝ) / 2) /
      Real.log (n : ℝ)) atTop (nhds 1) := by
  have hlowlim := tendsto_log_const_mul_add_div_log_nat 2 (-2) (by norm_num)
  have huplim := tendsto_log_const_mul_add_div_log_nat 4 6 (by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlowlim huplim
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt hn)
    have hrootlower := two_mul_L_le_of_critical_root (hT n) (hroot n)
    have hTone : 1 ≤ T n := by nlinarith
    have hK := log_sub_two_le_critical_normalizer hTone (hroot n)
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hloglower : Real.log (2 * (n : ℝ)) ≤ Real.log (T n) :=
      Real.strictMonoOn_log.monotoneOn (by show 0 < 2 * (n : ℝ); positivity)
        (by show 0 < T n; linarith) hrootlower
    apply (div_le_div_iff₀ hlogn hlogn).2
    have hprod : 0 ≤ Real.log (n : ℝ) := hlogn.le
    nlinarith [mul_le_mul_of_nonneg_right hK hprod,
      mul_le_mul_of_nonneg_right hloglower hprod]
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt hn)
    have hTone : 1 ≤ T n := by
      have hrootlower := two_mul_L_le_of_critical_root (hT n) (hroot n)
      nlinarith
    have hrootupper := critical_root_le_four_mul_L hn1 (hT n) (hroot n)
    have hK := critical_normalizer_log_upper hTone (hroot n)
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hlogupper : Real.log (T n) ≤ Real.log (4 * (n : ℝ)) :=
      Real.strictMonoOn_log.monotoneOn (by show 0 < T n; linarith)
        (by show 0 < 4 * (n : ℝ); positivity) hrootupper
    apply (div_le_div_iff₀ hlogn hlogn).2
    have hprod : 0 ≤ Real.log (n : ℝ) := hlogn.le
    nlinarith [mul_le_mul_of_nonneg_right hK hprod,
      mul_le_mul_of_nonneg_right hlogupper hprod]

/-- Sharper joint asymptotic: along natural selected literal critical roots,
the product of the two leading ratios — `K(n, 1/2) / log n` and `T n / (2n)` —
tends to one simultaneously with the sum tending to two.  Both limits
combine `tendsto_critical_normalizer_div_log_nat` with
`tendsto_critical_roots_div_two_mul_nat`. -/
theorem critical_normalizer_root_nat_asymptotic_joint
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ, scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ =>
      (scalarEquation49K (n : ℝ) ((1 : ℝ) / 2) / Real.log (n : ℝ)) *
        (T n / (2 * (n : ℝ)))) atTop (nhds 1) ∧
      Tendsto (fun n : ℕ =>
        (scalarEquation49K (n : ℝ) ((1 : ℝ) / 2) / Real.log (n : ℝ)) +
          (T n / (2 * (n : ℝ)))) atTop (nhds 2) := by
  have hK := tendsto_critical_normalizer_div_log_nat T hT hroot
  have hTlim := tendsto_critical_roots_div_two_mul_nat T hT hroot
  refine ⟨?_, ?_⟩
  · have hprod := hK.mul hTlim
    simpa using hprod
  · have hsum := hK.add hTlim
    -- hsum : Tendsto (fun n => K/log n + T/(2n)) atTop (nhds (1 + 1)).
    -- Convert to goal form via: rewrite `2 * n` → `n + n` everywhere, then
    -- convert `nhds (1 + 1)` to `nhds 2`, then revert the function rewrite.
    have hfun : (fun n : ℕ => scalarEquation49K (n : ℝ) ((1 : ℝ) / 2) /
        Real.log (n : ℝ) + T n / (2 * (n : ℝ))) =
      (fun n : ℕ => scalarEquation49K (n : ℝ) ((1 : ℝ) / 2) /
        Real.log (n : ℝ) + T n / ((n : ℝ) + (n : ℝ))) := by
      funext n; rw [two_mul]
    rw [hfun] at hsum
    have hrewrite : (nhds ((1 : ℝ) + 1)) ≤ nhds (2 : ℝ) := by
      rw [show ((1 : ℝ) + 1) = 2 from by norm_num]
    have hsum2 : Tendsto (fun n : ℕ => scalarEquation49K (n : ℝ) ((1 : ℝ) / 2) /
        Real.log (n : ℝ) + T n / ((n : ℝ) + (n : ℝ))) atTop (nhds 2) :=
      hsum.trans hrewrite
    exact hfun ▸ hsum2

end
end VPSP.R7CriticalNormalizerNatAsymptoticAtom

#print axioms VPSP.R7CriticalNormalizerNatAsymptoticAtom.tendsto_critical_normalizer_div_log_nat
#print axioms VPSP.R7CriticalNormalizerNatAsymptoticAtom.critical_normalizer_root_nat_asymptotic_joint
