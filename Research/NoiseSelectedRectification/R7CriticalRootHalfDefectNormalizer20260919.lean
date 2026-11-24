import Research.NoiseSelectedRectification.R7CriticalRootSecondOrderComposition20260919

/-!
# Critical scalar log-tail: half-root normalizer defect

The reciprocal weighted correction can be rewritten without a quotient by the
exact identity `T * (n/T - 1/2) = n - T/2` (at positive roots).  This gives a
convenient additive normalizer defect:
`n - T n / 2 + log (2 n) / 2 -> 0`.
It remains a fixed scalar critical-root statement and does not assert a general
NSR-S normalizer or posterior phase theorem.
-/

namespace VPSP.R7CriticalRootHalfDefectNormalizer20260919

open Filter Topology
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7CriticalRootSecondOrderComposition20260919

noncomputable section

/-- The additive half-root defect has the logarithmic normalizer correction. -/
theorem tendsto_critical_root_half_defect_add_log
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ =>
      (n : ℝ) - T n / 2 + Real.log (2 * (n : ℝ)) / 2)
      atTop (nhds 0) := by
  have hmain := tendsto_critical_root_reciprocal_second_order T hT hroot
  apply hmain.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrootlower :=
    VPSP.R7LogTailCriticalRootGrowthAtom.two_mul_L_le_of_critical_root
      (hT n) (hroot n)
  have hTpos : (0 : ℝ) < T n := by linarith
  field_simp

end
end VPSP.R7CriticalRootHalfDefectNormalizer20260919

#print axioms VPSP.R7CriticalRootHalfDefectNormalizer20260919.tendsto_critical_root_half_defect_add_log
