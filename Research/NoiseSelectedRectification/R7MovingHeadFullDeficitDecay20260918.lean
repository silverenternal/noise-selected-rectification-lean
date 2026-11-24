import Research.NoiseSelectedRectification.R7MovingHeadDeficitSplitCriterion20260918
import Research.NoiseSelectedRectification.R7MovingHeadFirstHalfExponentialBound20260918
import Research.NoiseSelectedRectification.R7MovingHeadSecondHalfDecay20260918
import Research.NoiseSelectedRectification.CausticGaussianTail

/-!
# Full moving-head deficit decay from the two quantitative halves

This file records the first unconditional combination of the two hard R7
boundary estimates.  The only remaining physical input is a root sequence
whose cutoff tends to infinity; no normalizer or phase identification is
silently folded into this scalar statement.
-/
namespace VPSP.R7MovingHeadFullDeficitDecay20260918

open Filter MeasureTheory Set Topology
open VPSP.R7MovingHeadDeficitSplitCriterion20260918
open VPSP.R7MovingHeadFirstHalfExponentialBound20260918
open VPSP.R7MovingHeadSecondHalfDecay20260918
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7LogTailCriticalFullHeadAtom
open VPSP.R7LogTailCriticalUniformHeadKernelIntegrableAtom
open VPSP.R7LogTailCriticalHeadComparisonAtom
open VPSP.CausticGaussianTail

noncomputable section

private theorem tendsto_linear_exp_neg_half_atTop :
    Tendsto (fun x : ℝ => (1 + x) * Real.exp (-x / 2)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun x : ℝ => x * Real.exp (-x / 2)) atTop (𝓝 0) := by
    have h := tendsto_pow_mul_exp_neg_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) (N := 1)
    apply h.congr'
    filter_upwards [] with x
    simp only [pow_one]
    congr 2
    ring
  have hexp : Tendsto (fun x : ℝ => Real.exp (-x / 2)) atTop (𝓝 0) := by
    have harg₀ : Tendsto (fun x : ℝ => (-1 / 2 : ℝ) * x) atTop atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg
        (by norm_num : (-1 / 2 : ℝ) < 0) tendsto_id
    have harg : Tendsto (fun x : ℝ => -x / 2) atTop atBot := by
      apply harg₀.congr'
      filter_upwards [] with x
      ring
    exact (Real.tendsto_exp_atBot.comp harg)
  have hsum : Tendsto (fun x : ℝ =>
      x * Real.exp (-x / 2) + Real.exp (-x / 2)) atTop (𝓝 0) := by
    simpa using hlin.add hexp
  apply hsum.congr'
  filter_upwards [] with x
  ring

private theorem tendsto_firstHalf_bound_zero
    (T : ℕ → ℝ) (hT_atTop : Tendsto T atTop atTop) :
    Tendsto (fun n : ℕ =>
      ((1 + T n) * Real.exp (-T n / 2) / 2) * criticalUniformHeadMass)
      atTop (𝓝 0) := by
  have hbase := tendsto_linear_exp_neg_half_atTop.comp hT_atTop
  have hscaled := hbase.const_mul (criticalUniformHeadMass / 2)
  simpa [Function.comp_apply, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
    using hscaled

theorem tendsto_movingHeadDeficit_zero
    (L T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hT_atTop : Tendsto T atTop atTop)
    (hroot : ∀ n, scalarLogTailPhase 1 (L n) ((1 : ℝ) / 2) (T n) = 0)
    (hsecond : Tendsto (fun n =>
      ∫ t in Ioc (T n / 2) (T n), criticalWeightedDeficit (L n) t)
      atTop (𝓝 0)) :
    Tendsto (fun n => movingHeadDeficit (L n) (T n)) atTop (𝓝 0) := by
  have hfirst_bound : ∀ n,
      (∫ t in Ioc 0 (T n / 2), criticalWeightedDeficit (L n) t) ≤
        ((1 + T n) * Real.exp (-T n / 2) / 2) * criticalUniformHeadMass := by
    intro n
    exact criticalWeightedDeficit_firstHalf_setIntegral_le_exp_decay
      (hT_nonneg n) (hroot n)
  have hfirst_nonneg : ∀ n, 0 ≤
      (∫ t in Ioc 0 (T n / 2), criticalWeightedDeficit (L n) t) := by
    intro n
    exact setIntegral_nonneg measurableSet_Ioc (fun t ht =>
      (critical_root_weighted_head_deficit_le (L := L n) (T := T n) (t := t)
        (hT_nonneg n) ht.1.le (by nlinarith [hT_nonneg n, ht.2]) (hroot n)).1)
  have hbound := tendsto_firstHalf_bound_zero T hT_atTop
  have hfirst : Tendsto (fun n =>
      ∫ t in Ioc 0 (T n / 2), criticalWeightedDeficit (L n) t)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hbound
    · filter_upwards [] with n
      exact hfirst_nonneg n
    · filter_upwards [] with n
      exact hfirst_bound n
  exact tendsto_movingHeadDeficit_zero_of_halves L T hT_nonneg hroot hfirst hsecond

/-! A direct natural-parameter corollary: the second-half theorem already
provides the required boundary-layer limit when the physical level is `L=n`.
This keeps the scalar result readily usable without repeating that estimate.
-/
theorem tendsto_movingHeadDeficit_nat_root_zero
    (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hT_atTop : Tendsto T atTop atTop)
    (hroot : ∀ n : ℕ, scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun k : ℕ => movingHeadDeficit (k : ℝ) (T k)) atTop (𝓝 0) := by
  exact tendsto_movingHeadDeficit_zero (fun n => (n : ℝ)) T hT_nonneg hT_atTop hroot
    (tendsto_criticalWeightedDeficit_secondHalf_nat_atTop_zero T hT_nonneg hroot)

end
end VPSP.R7MovingHeadFullDeficitDecay20260918

#print axioms VPSP.R7MovingHeadFullDeficitDecay20260918.tendsto_movingHeadDeficit_zero
