import Research.NoiseSelectedRectification.R7CriticalRootNatAsymptoticAtom
import Research.NoiseSelectedRectification.R7LogTailCriticalRootGrowthAtom

/-!
# Critical scalar log-tail: reciprocal root scale

Combining the leading critical-root scale `T n/(2 n) → 1` with inversion
produces the reciprocal normalization `n/T n → 1/2`.  This is a literal
fixed scalar equation-(49) result for selected nonnegative roots at natural
cutoffs.  It does not assert an NSR-S phase bridge or a posterior limit.
-/

namespace VPSP.R7CriticalRootReciprocalScale20260919

open Filter Topology
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7CriticalRootNatAsymptoticAtom
open VPSP.R7LogTailCriticalRootGrowthAtom

noncomputable section

/-- The reciprocal critical root scale converges to one half. -/
theorem tendsto_nat_div_critical_root
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ, scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ => (n : ℝ) / T n) atTop (nhds ((1 : ℝ) / 2)) := by
  have hratio := tendsto_critical_roots_div_two_mul_nat T hT hroot
  have hinv : Tendsto (fun n : ℕ => (T n / (2 * (n : ℝ)))⁻¹)
      atTop (nhds (1 : ℝ)) := by
    simpa using hratio.inv₀ (by norm_num)
  have hhalf : Tendsto (fun _ : ℕ => (1 : ℝ) / 2)
      atTop (nhds ((1 : ℝ) / 2)) := tendsto_const_nhds
  have hprod : Tendsto
      (fun n : ℕ => ((1 : ℝ) / 2) * (T n / (2 * (n : ℝ)))⁻¹)
      atTop (nhds ((1 : ℝ) / 2)) := by
    simpa using hhalf.mul hinv
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrootlower := two_mul_L_le_of_critical_root (hT n) (hroot n)
  have hTpos : (0 : ℝ) < T n := lt_of_lt_of_le (by positivity) hrootlower
  field_simp

end
end VPSP.R7CriticalRootReciprocalScale20260919

#print axioms VPSP.R7CriticalRootReciprocalScale20260919.tendsto_nat_div_critical_root
