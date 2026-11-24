import Research.NoiseSelectedRectification.R7CriticalNormalizerHeadBridgeAtom
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Critical scalar log-tail: initial Mellin segment mass

Exact and upper-bound controls for the `t ∈ (0,1]` segment of the critical
untruncated Mellin weight.  No tail or cutoff assertion is made here.
-/

namespace VPSP.R7CriticalMellinInitialSegmentAtom

open MeasureTheory Set
open VPSP.R7LogTailScalarEquation49Normalizer

noncomputable section

/-- Exact mass of the square-root singularity on the unit initial segment. -/
theorem setIntegral_rpow_neg_half_Ioc_zero_one :
    (∫ t in Ioc (0 : ℝ) 1, t ^ (-((1 : ℝ) / 2))) = 2 := by
  rw [← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  rw [integral_rpow (a := (0 : ℝ)) (b := (1 : ℝ))
    (r := -((1 : ℝ) / 2)) (Or.inl (by norm_num))]
  norm_num

/-- On the unit initial segment, the critical Mellin weight is bounded by
its square-root singularity. -/
theorem criticalMellinWeight_le_rpow_neg_half_Ioc_zero_one
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    scalarEquation49Weight ((1 : ℝ) / 2) t ≤ t ^ (-((1 : ℝ) / 2) : ℝ) := by
  have ht0 : 0 < t := ht.1
  have h1t : 1 ≤ 1 + t := by linarith
  have hfactor0 : 0 ≤ (1 + t) ^ (-((1 : ℝ) / 2) : ℝ) := by positivity
  have hfactor : (1 + t) ^ (-((1 : ℝ) / 2) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h1t (by norm_num)
  unfold scalarEquation49Weight
  calc
    t ^ (-((1 : ℝ) / 2)) * (1 + t) ^ (-((1 : ℝ) / 2)) ≤
        t ^ (-((1 : ℝ) / 2)) * 1 :=
      mul_le_mul_of_nonneg_left hfactor (by positivity)
    _ = t ^ (-((1 : ℝ) / 2)) := by ring

/-- The critical Mellin mass on `(0,1]` is at most two. -/
theorem setIntegral_criticalMellinWeight_Ioc_zero_one_le_two :
    (∫ t in Ioc (0 : ℝ) 1, scalarEquation49Weight ((1 : ℝ) / 2) t) ≤ 2 := by
  have hweight : IntegrableOn (scalarEquation49Weight ((1 : ℝ) / 2)) (Ioc (0 : ℝ) 1) :=
    VPSP.R7CriticalNormalizerHeadBridgeAtom.integrableOn_criticalMellinWeight_Ioc (by norm_num)
  have hbase : IntegrableOn (fun t : ℝ => t ^ (-((1 : ℝ) / 2))) (Ioc (0 : ℝ) 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
    exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  calc
    (∫ t in Ioc (0 : ℝ) 1, scalarEquation49Weight ((1 : ℝ) / 2) t) ≤
        ∫ t in Ioc (0 : ℝ) 1, t ^ (-((1 : ℝ) / 2)) := by
      apply integral_mono_ae hweight hbase
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact criticalMellinWeight_le_rpow_neg_half_Ioc_zero_one ht
    _ = 2 := setIntegral_rpow_neg_half_Ioc_zero_one

end
end VPSP.R7CriticalMellinInitialSegmentAtom

#print axioms VPSP.R7CriticalMellinInitialSegmentAtom.setIntegral_rpow_neg_half_Ioc_zero_one
#print axioms VPSP.R7CriticalMellinInitialSegmentAtom.criticalMellinWeight_le_rpow_neg_half_Ioc_zero_one
#print axioms VPSP.R7CriticalMellinInitialSegmentAtom.setIntegral_criticalMellinWeight_Ioc_zero_one_le_two