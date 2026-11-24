import Research.NoiseSelectedRectification.R7CriticalRootSecondOrderRefinedAtom20260919
import Research.NoiseSelectedRectification.R7CriticalRootReciprocalScale20260919

/-!
# Critical scalar log-tail: normalized second-order composition

The additive root expansion and the natural reciprocal scale combine into a
scale-free second-order statement:
`T/(2 n) - 1 - log (2 n)/(2 n) -> 0`.
This is still a literal fixed scalar-family theorem for selected roots; it
makes no claim about the general NSR-S phase or posterior limits.
-/

namespace VPSP.R7CriticalRootSecondOrderComposition20260919

open Filter Topology
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7CriticalRootSecondOrderRefinedAtom

noncomputable section

/-- The additive second-order critical-root expansion survives normalization by
`2 n`; equivalently, the leading ratio has the explicit logarithmic correction.
-/
theorem tendsto_critical_root_normalized_second_order
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ, scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ =>
      T n / (2 * (n : ℝ)) - 1 -
        Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))) atTop (nhds 0) := by
  have hmain := tendsto_critical_root_sub_linear_sub_log_nat T hT hroot
  have hden : Tendsto (fun n : ℕ => 2 * (n : ℝ)) atTop atTop := by
    refine Filter.tendsto_atTop.2 (fun a => ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt a
    filter_upwards [eventually_ge_atTop N] with n hn
    have hnreal : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hquot : Tendsto (fun n : ℕ =>
      ((T n - 2 * (n : ℝ)) - Real.log (2 * (n : ℝ))) /
        (2 * (n : ℝ))) atTop (nhds 0) := by
    simpa using hmain.div_atTop hden
  apply hquot.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  field_simp

/-- An exact reciprocal-scale composition: after multiplying the reciprocal
correction by the root itself, the logarithmic counterterm has vanishing
remainder. -/
theorem tendsto_critical_root_reciprocal_second_order
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ, scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ =>
      T n * ((n : ℝ) / T n - (1 : ℝ) / 2) +
        Real.log (2 * (n : ℝ)) / 2) atTop (nhds 0) := by
  have hmain := tendsto_critical_root_sub_linear_sub_log_nat T hT hroot
  have hscaled : Tendsto (fun n : ℕ =>
      (-((1 : ℝ) / 2)) * ((T n - 2 * (n : ℝ)) - Real.log (2 * (n : ℝ))))
      atTop (nhds 0) := by
    simpa using hmain.const_mul (-((1 : ℝ) / 2))
  apply hscaled.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrootlower :=
    VPSP.R7LogTailCriticalRootGrowthAtom.two_mul_L_le_of_critical_root
      (hT n) (hroot n)
  have hTpos : (0 : ℝ) < T n := by linarith
  field_simp
  ring

end
end VPSP.R7CriticalRootSecondOrderComposition20260919

#print axioms VPSP.R7CriticalRootSecondOrderComposition20260919.tendsto_critical_root_normalized_second_order
#print axioms VPSP.R7CriticalRootSecondOrderComposition20260919.tendsto_critical_root_reciprocal_second_order
