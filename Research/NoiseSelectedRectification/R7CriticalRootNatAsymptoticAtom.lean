import Research.NoiseSelectedRectification.R7CriticalRootAsymptoticBridge

/-!
# Critical scalar log-tail: natural-cutoff root leading asymptotic

Every selected nonnegative literal critical root at cutoff `n` has leading
scale `2n`.  The proof uses the existing explicit logarithmic correction and
the Mathlib little-o logarithm-over-identity theorem.
-/

namespace VPSP.R7CriticalRootNatAsymptoticAtom

open Filter Asymptotics
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7CriticalRootAsymptoticBridge

noncomputable section

private theorem tendsto_log_const_mul_div_nat_zero (c : ℝ) (hc : c ≠ 0) :
    Tendsto (fun n : ℕ => Real.log (c * (n : ℝ)) / (n : ℝ)) atTop (nhds 0) := by
  have hlittle : (fun n : ℕ => Real.log (n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) := by
    change (Real.log ∘ fun n : ℕ => (n : ℝ)) =o[atTop]
      ((fun x : ℝ => x) ∘ fun n : ℕ => (n : ℝ))
    exact Real.isLittleO_log_id_atTop.comp_tendsto (tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hlogdiv := hlittle.tendsto_div_nhds_zero
  have hconst := tendsto_const_div_atTop_nhds_zero_nat (Real.log c)
  have hsum : Tendsto (fun n : ℕ => Real.log c / (n : ℝ) +
      Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    convert hconst.add hlogdiv using 1 ; norm_num
  apply hsum.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [Real.log_mul hc hn0]
  ring

/-- Natural selected literal critical roots have leading scale `2n`. -/
theorem tendsto_critical_roots_div_two_mul_nat
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ, scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ => T n / (2 * (n : ℝ))) atTop (nhds 1) := by
  have hupperlim : Tendsto (fun n : ℕ => 1 +
      Real.log (5 * (n : ℝ)) / (2 * (n : ℝ))) atTop (nhds 1) := by
    have h := tendsto_log_const_mul_div_nat_zero 5 (by norm_num)
    have hscaled := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1)).add
      (h.const_mul ((1 : ℝ) / 2))
    have hscaled' : Tendsto (fun n : ℕ => 1 + ((1 : ℝ) / 2) *
        (Real.log (5 * (n : ℝ)) / (n : ℝ))) atTop (nhds 1) := by
      simpa using hscaled
    apply hscaled'.congr'
    filter_upwards [] with n
    simp [div_eq_mul_inv, mul_inv_rev]
    ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupperlim
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hrootlower := VPSP.R7LogTailCriticalRootGrowthAtom.two_mul_L_le_of_critical_root
      (hT n) (hroot n)
    apply (le_div_iff₀ (by positivity : 0 < 2 * (n : ℝ))).2
    linarith
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt hn)
    have hcorr := critical_root_logarithmic_correction hn1 (hT n) (hroot n)
    have harg : 1 + 4 * (n : ℝ) ≤ 5 * (n : ℝ) := by linarith
    have hlog : Real.log (1 + 4 * (n : ℝ)) ≤ Real.log (5 * (n : ℝ)) :=
      Real.strictMonoOn_log.monotoneOn (by show 0 < 1 + 4 * (n : ℝ); linarith)
        (by show 0 < 5 * (n : ℝ); positivity) harg
    have hden : 0 < 2 * (n : ℝ) := by positivity
    have heq : 1 + Real.log (5 * (n : ℝ)) / (2 * (n : ℝ)) =
        (2 * (n : ℝ) + Real.log (5 * (n : ℝ))) / (2 * (n : ℝ)) := by
      field_simp
    rw [heq]
    apply (div_le_div_iff₀ hden hden).2
    nlinarith [hcorr.2]

end
end VPSP.R7CriticalRootNatAsymptoticAtom

#print axioms VPSP.R7CriticalRootNatAsymptoticAtom.tendsto_critical_roots_div_two_mul_nat
