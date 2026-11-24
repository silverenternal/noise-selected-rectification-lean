import Research.NoiseSelectedRectification.R7CriticalRootNatAsymptoticAtom
import Research.NoiseSelectedRectification.R7LogTailCriticalRootUpperAtom
import Research.NoiseSelectedRectification.R7LogTailCriticalLinearUpperAtom

/-!
# Critical scalar log-tail: second-order natural-cutoff root asymptotic

The literal critical root equation identifies the correction exactly as
`log (1 + T_n)`.  Root sandwich bounds then show that its logarithmic leading
coefficient is one.
-/

namespace VPSP.R7CriticalRootSecondOrderNatAtom

open Filter
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7LogTailCriticalRootGrowthAtom
open VPSP.R7LogTailCriticalLinearUpperAtom
open VPSP.R7LogTailCriticalRootUpperAtom

noncomputable section

private theorem tendsto_log_const_mul_div_log_nat (c : ℝ) (hc : c ≠ 0) :
    Tendsto (fun n : ℕ => Real.log (c * (n : ℝ)) / Real.log (n : ℝ)) atTop (nhds 1) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => (Real.log (n : ℝ))⁻¹) atTop (nhds 0) :=
    hlog.inv_tendsto_atTop
  have hmain : Tendsto (fun n : ℕ => 1 + Real.log c * (Real.log (n : ℝ))⁻¹)
      atTop (nhds 1) := by
    convert (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1)).add
      (hinv.const_mul (Real.log c)) using 1 ; ring_nf
  apply hmain.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (lt_trans zero_lt_one hn))
  have hlog0 : Real.log (n : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by exact_mod_cast hn))
  rw [Real.log_mul hc hn0]
  field_simp
  ring_nf

/-- The correction of every selected nonnegative literal critical root at
natural cutoff has unit logarithmic leading coefficient. -/
theorem tendsto_critical_root_correction_div_log_nat
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ, scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ => (T n - 2 * (n : ℝ)) / Real.log (n : ℝ)) atTop (nhds 1) := by
  have hlowlim := tendsto_log_const_mul_div_log_nat 2 (by norm_num)
  have huplim := tendsto_log_const_mul_div_log_nat 5 (by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlowlim huplim
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt hn)
    have hrootlower := two_mul_L_le_of_critical_root (hT n) (hroot n)
    have hrootupper := critical_root_le_four_mul_L hn1 (hT n) (hroot n)
    have heq : T n - 2 * (n : ℝ) = Real.log (1 + T n) := by
      have h := critical_root_eq_two_mul_L_add_log (hroot n)
      linarith
    have hloglower : Real.log (2 * (n : ℝ)) ≤ Real.log (1 + T n) :=
      Real.strictMonoOn_log.monotoneOn (by show 0 < 2 * (n : ℝ); positivity)
        (by show 0 < 1 + T n; linarith) (by linarith)
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    rw [heq]
    exact (div_le_div_iff₀ hlogn hlogn).2
      (mul_le_mul_of_nonneg_right hloglower hlogn.le)
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt hn)
    have hrootupper := critical_root_le_four_mul_L hn1 (hT n) (hroot n)
    have heq : T n - 2 * (n : ℝ) = Real.log (1 + T n) := by
      have h := critical_root_eq_two_mul_L_add_log (hroot n)
      linarith
    have hlogupper : Real.log (1 + T n) ≤ Real.log (5 * (n : ℝ)) :=
      Real.strictMonoOn_log.monotoneOn (by show 0 < 1 + T n; linarith [hT n])
        (by show 0 < 5 * (n : ℝ); positivity) (by linarith)
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    rw [heq]
    exact (div_le_div_iff₀ hlogn hlogn).2
      (mul_le_mul_of_nonneg_right hlogupper hlogn.le)

end
end VPSP.R7CriticalRootSecondOrderNatAtom

#print axioms VPSP.R7CriticalRootSecondOrderNatAtom.tendsto_critical_root_correction_div_log_nat
