import Research.NoiseSelectedRectification.R7LogTailCriticalHeadComparisonAtom

/-!
# Critical scalar log-tail: uniform early-head kernel atom

On the first half of a critical-root head, the root-normalized cutoff loss is
bounded by a kernel independent of the root.  This is a pointwise estimate;
the remaining task is to formalize an improper-integral bound for this kernel
and to combine it with the second-half head.
-/

namespace VPSP.R7LogTailCriticalUniformHeadKernelAtom

open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7LogTailCriticalHeadComparisonAtom

noncomputable section

/-- The elementary root coefficient is uniformly controlled after its
negative half-root exponential factor is included. -/
theorem one_add_mul_exp_neg_half_le_two {T : ℝ} :
    (1 + T) * Real.exp (-T / 2) ≤ 2 := by
  have hexp : 1 + T / 2 ≤ Real.exp (T / 2) := by
    simpa [add_comm] using Real.add_one_le_exp (T / 2)
  have hlin : 1 + T ≤ 2 * (1 + T / 2) := by linarith
  have hmain : 1 + T ≤ 2 * Real.exp (T / 2) := hlin.trans (by gcongr)
  have hmul := mul_le_mul_of_nonneg_right hmain (Real.exp_pos (-T / 2)).le
  have hcancel : Real.exp (T / 2) * Real.exp (-T / 2) = 1 := by
    rw [← Real.exp_add]
    have : T / 2 + -T / 2 = 0 := by ring
    rw [this, Real.exp_zero]
  nlinarith [hmul]

/-- On `0 ≤ t ≤ T/2`, the actual critical weighted cutoff deficit is bounded
by the root-free head kernel `w(t)/(1+t)`. -/
theorem critical_root_weighted_head_deficit_le_uniform_kernel
    {L T t : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t) (htT : t ≤ T / 2)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    scalarEquation49Weight ((1 : ℝ) / 2) t *
      (1 - scalarEquation49SoftCutoff
        (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L
          ((1 : ℝ) / 2) (Real.sqrt t))) ≤
      scalarEquation49Weight ((1 : ℝ) / 2) t / (1 + t) := by
  have htT' : t ≤ T := by linarith
  have hbase := (critical_root_weighted_head_deficit_le hT ht htT' rootT).2
  have hphase : t - T ≤ -T / 2 := by linarith
  have hexp : Real.exp (t - T) ≤ Real.exp (-T / 2) :=
    Real.exp_le_exp.mpr hphase
  have hcoeff : Real.exp (t - T) * (1 + T) ≤ 2 := by
    calc
      Real.exp (t - T) * (1 + T) ≤ Real.exp (-T / 2) * (1 + T) := by
        gcongr
      _ = (1 + T) * Real.exp (-T / 2) := by ring
      _ ≤ 2 := one_add_mul_exp_neg_half_le_two
  have hden : 0 < 1 + t := by linarith
  have hfactor : Real.exp (t - T) * (1 + T) / (2 * (1 + t)) ≤ 1 / (1 + t) := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (1 + t))).2
    field_simp
    nlinarith
  have hw : 0 ≤ scalarEquation49Weight ((1 : ℝ) / 2) t := by
    unfold scalarEquation49Weight
    positivity
  calc
    scalarEquation49Weight ((1 : ℝ) / 2) t *
        (1 - scalarEquation49SoftCutoff
          (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L
            ((1 : ℝ) / 2) (Real.sqrt t))) ≤
      scalarEquation49Weight ((1 : ℝ) / 2) t *
        (Real.exp (t - T) * (1 + T) / (2 * (1 + t))) := hbase
    _ ≤ scalarEquation49Weight ((1 : ℝ) / 2) t * (1 / (1 + t)) :=
      mul_le_mul_of_nonneg_left hfactor hw
    _ = scalarEquation49Weight ((1 : ℝ) / 2) t / (1 + t) := by ring

end

end VPSP.R7LogTailCriticalUniformHeadKernelAtom

#print axioms VPSP.R7LogTailCriticalUniformHeadKernelAtom.one_add_mul_exp_neg_half_le_two
#print axioms VPSP.R7LogTailCriticalUniformHeadKernelAtom.critical_root_weighted_head_deficit_le_uniform_kernel
