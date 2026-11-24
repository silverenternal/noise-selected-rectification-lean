import Research.NoiseSelectedRectification.R7CriticalRootExpCounterterm20260919

/-!
# Critical scalar log-tail: multiplicative exponentiated correction

The additive exponentiated counterterm is upgraded to a multiplicative
normalization identity.  For the fixed scalar critical-root family, the ratio
`T n/(2n)` times the inverse exponential counterterm tends to one; the
corresponding reciprocal product also tends to one.  These are scalar
asymptotics only and do not assert a general NSR-S phase or posterior theorem.
-/

namespace VPSP.R7CriticalRootExpMultiplicative20260919

open Filter Topology
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7CriticalRootNatAsymptoticAtom
open VPSP.R7CriticalRootExpCounterterm20260919

noncomputable section

private theorem tendsto_critical_root_exp_counterterm
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ =>
      Real.exp (Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))))
      atTop (nhds 1) := by
  have hratio := tendsto_critical_roots_div_two_mul_nat T hT hroot
  have hdiff := tendsto_critical_root_ratio_sub_exp_counterterm T hT hroot
  have hsub := hratio.sub hdiff
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hsub

/-- The critical-root ratio is asymptotic to the exponential counterterm
multiplicatively. -/
theorem tendsto_critical_root_ratio_mul_exp_neg_counterterm
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ =>
      (T n / (2 * (n : ℝ))) *
        Real.exp (-(Real.log (2 * (n : ℝ)) / (2 * (n : ℝ)))))
      atTop (nhds 1) := by
  have hratio := tendsto_critical_roots_div_two_mul_nat T hT hroot
  have hexpc := tendsto_critical_root_exp_counterterm T hT hroot
  have hexpn : Tendsto (fun n : ℕ =>
      (Real.exp (Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))))⁻¹)
      atTop (nhds (1 : ℝ)) := by
    simpa using hexpc.inv₀ (by norm_num)
  have hprod := hratio.mul hexpn
  simpa [Real.exp_neg] using hprod

/-- The reciprocal critical-root ratio has the reciprocal exponential
counterterm asymptotically, again in a multiplicative form. -/
theorem tendsto_critical_root_reciprocal_mul_exp_counterterm
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ =>
      ((2 * (n : ℝ)) / T n) *
        Real.exp (Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))))
      atTop (nhds 1) := by
  have hratio := tendsto_critical_roots_div_two_mul_nat T hT hroot
  have hratinv : Tendsto (fun n : ℕ =>
      (T n / (2 * (n : ℝ)))⁻¹) atTop (nhds (1 : ℝ)) := by
    simpa using hratio.inv₀ (by norm_num)
  have hexpc := tendsto_critical_root_exp_counterterm T hT hroot
  have hprod := hratinv.mul hexpc
  have hprod' : Tendsto (fun n : ℕ =>
      (T n / (2 * (n : ℝ)))⁻¹ *
        Real.exp (Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))))
      atTop (nhds (1 * 1)) := by simpa using hprod
  have hprod0 : Tendsto (fun n : ℕ =>
      (T n / (2 * (n : ℝ)))⁻¹ *
        Real.exp (Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))))
      atTop (nhds 1) := by simpa using hprod'
  apply hprod0.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrootlower :=
    VPSP.R7LogTailCriticalRootGrowthAtom.two_mul_L_le_of_critical_root
      (hT n) (hroot n)
  have hTpos : (0 : ℝ) < T n := by linarith
  field_simp

end
end VPSP.R7CriticalRootExpMultiplicative20260919

#print axioms VPSP.R7CriticalRootExpMultiplicative20260919.tendsto_critical_root_ratio_mul_exp_neg_counterterm
#print axioms VPSP.R7CriticalRootExpMultiplicative20260919.tendsto_critical_root_reciprocal_mul_exp_counterterm
