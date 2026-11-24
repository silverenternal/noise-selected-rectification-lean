import Research.NoiseSelectedRectification.R7PhysicalNormalizerPhaseBridge20260918
import Research.NoiseSelectedRectification.R7MovingHeadExactNormalizerLimit20260918

namespace VPSP.R7PhysicalScaledNormalizerLimit20260919

open Filter Topology
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7PhysicalNormalizerPhaseBridge20260918
open VPSP.R7MovingHeadExactNormalizerLimit20260918

noncomputable section

theorem tendsto_scaled_scalarPhysicalIteratedNormalizer_sub_log_cutoff
    (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hT_one : ∀ n, 1 ≤ T n)
    (hT_atTop : Tendsto T atTop atTop)
    (hroot : ∀ n : ℕ,
      VPSP.R7LogTailScalarPhaseRootAtoms.scalarLogTailPhase
        1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ =>
      (Real.sqrt (2 * Real.pi) * Real.exp (n : ℝ)) *
          scalarPhysicalIteratedNormalizer (n : ℝ) ((1 : ℝ) / 2) -
        Real.log (T n)) atTop (𝓝 (Real.log 4)) := by
  have hK := tendsto_scalarEquation49K_sub_log_cutoff_of_critical_roots
    T hT_nonneg hT_one hT_atTop hroot
  apply hK.congr'
  filter_upwards [] with n
  rw [scalarPhysicalIteratedNormalizer_eq_exp_neg_scale_mul_K]
  have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have hexp : Real.exp (n : ℝ) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hpi, hexp]
  rw [mul_assoc, ← Real.exp_add]
  simp

end
end VPSP.R7PhysicalScaledNormalizerLimit20260919

#print axioms VPSP.R7PhysicalScaledNormalizerLimit20260919.tendsto_scaled_scalarPhysicalIteratedNormalizer_sub_log_cutoff
