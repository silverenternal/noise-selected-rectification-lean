import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.Instances.ENNReal.Lemmas
namespace VPSP.P2ENNRealDistortionScalarLimit
open Filter Topology Set Topology
open scoped ENNReal
noncomputable section

theorem tendsto_inverse_affine :
    Tendsto (fun δ : ℝ => (ENNReal.ofReal (1 - δ))⁻¹) (𝓝 0) (𝓝 1) := by
  have ha : Tendsto (fun δ : ℝ => 1 - δ) (𝓝 0) (𝓝 1) := by
    convert ((continuousAt_const : ContinuousAt (fun _ : ℝ => (1 : ℝ)) 0).sub continuousAt_id).tendsto using 1 <;> (try norm_num) <;> (try (funext δ; simp))
  exact (by simpa [Function.comp_def] using (tendsto_inv_iff.mpr ((ENNReal.continuous_ofReal.tendsto 1).comp ha)))

theorem tendsto_rpow_affine (k : ℕ) :
    Tendsto (fun δ : ℝ => (Real.toNNReal (1 + δ) : ℝ≥0∞) ^ (k : ℝ)) (𝓝 0) (𝓝 1) := by
  have ha : Continuous (fun δ : ℝ => Real.toNNReal (1 + δ)) :=
    continuous_real_toNNReal.comp (continuous_const.add continuous_id)
  have ha0 : Tendsto (fun δ : ℝ => Real.toNNReal (1 + δ)) (𝓝 0) (𝓝 1) := by simpa using ha.tendsto 0
  have hb := (ENNReal.continuous_coe.tendsto 1).comp ha0
  have hp := (ENNReal.continuous_rpow_const (y := (k : ℝ))).tendsto 1
  simpa [Function.comp_def] using hp.comp hb

theorem tendsto_upper_distortion_factor (k : ℕ) :
    Tendsto (fun δ : ℝ =>
      (Real.toNNReal (1 + δ) : ℝ≥0∞) ^ (k : ℝ) *
        (ENNReal.ofReal (1 - δ))⁻¹) (𝓝 0) (𝓝 1) := by
  simpa using ENNReal.Tendsto.mul (tendsto_rpow_affine k) (Or.inl one_ne_zero) tendsto_inverse_affine (Or.inl one_ne_zero)

end
end VPSP.P2ENNRealDistortionScalarLimit
#print axioms VPSP.P2ENNRealDistortionScalarLimit.tendsto_upper_distortion_factor

namespace VPSP.P2ENNRealDistortionScalarLimit
open Filter Topology Set Topology
open scoped ENNReal
noncomputable section

theorem tendsto_lower_rpow_affine (k : ℕ) :
    Tendsto (fun δ : ℝ => (Real.toNNReal ((1 - δ)⁻¹) : ℝ≥0∞) ^ (k : ℝ)) (𝓝 0) (𝓝 1) := by
  have hi : ContinuousAt (fun δ : ℝ => (1 - δ)⁻¹) 0 :=
    (continuousAt_const.sub continuousAt_id).inv₀ (by norm_num)
  have ha : ContinuousAt (fun δ : ℝ => Real.toNNReal ((1 - δ)⁻¹)) 0 :=
    continuous_real_toNNReal.continuousAt.comp hi
  have ha0 : Tendsto (fun δ : ℝ => Real.toNNReal ((1 - δ)⁻¹)) (𝓝 0) (𝓝 1) := by
    simpa using ha.tendsto
  have hb : Tendsto (fun δ : ℝ => (Real.toNNReal ((1 - δ)⁻¹) : ℝ≥0∞)) (𝓝 0) (𝓝 1) := by
    simpa [Function.comp_def] using (ENNReal.continuous_coe.tendsto 1).comp ha0
  have hp := (ENNReal.continuous_rpow_const (y := (k : ℝ))).tendsto 1
  simpa [Function.comp_def] using hp.comp hb

theorem tendsto_lower_distortion_factor (k : ℕ) :
    Tendsto (fun δ : ℝ => ENNReal.ofReal (1 + δ) *
      (Real.toNNReal ((1 - δ)⁻¹) : ℝ≥0∞) ^ (k : ℝ)) (𝓝 0) (𝓝 1) := by
  have ha : Tendsto (fun δ : ℝ => ENNReal.ofReal (1 + δ)) (𝓝 0) (𝓝 1) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 1).comp
      (show Tendsto (fun δ : ℝ => 1 + δ) (𝓝 0) (𝓝 1) by
        convert ((continuousAt_const : ContinuousAt (fun _ : ℝ => (1 : ℝ)) 0).add continuousAt_id).tendsto using 1 <;> (try norm_num) <;> (try (funext δ; simp)))
  simpa using ENNReal.Tendsto.mul ha (Or.inl one_ne_zero)
    (tendsto_lower_rpow_affine k) (Or.inl one_ne_zero)

end
end VPSP.P2ENNRealDistortionScalarLimit
#print axioms VPSP.P2ENNRealDistortionScalarLimit.tendsto_lower_distortion_factor

namespace VPSP.P2ENNRealDistortionScalarLimit
open Filter Topology Set
open scoped ENNReal
noncomputable section

theorem tendsto_upper_distortion_factor_nhdsWithin_nonneg (k : ℕ) :
    Tendsto (fun δ : ℝ =>
      (Real.toNNReal (1 + δ) : ℝ≥0∞) ^ (k : ℝ) *
        (ENNReal.ofReal (1 - δ))⁻¹) (nhdsWithin 0 (Ici 0)) (𝓝 1) := by
  exact tendsto_upper_distortion_factor k |>.mono_left inf_le_left

theorem tendsto_lower_distortion_factor_nhdsWithin_nonneg (k : ℕ) :
    Tendsto (fun δ : ℝ => ENNReal.ofReal (1 + δ) *
      (Real.toNNReal ((1 - δ)⁻¹) : ℝ≥0∞) ^ (k : ℝ)) (nhdsWithin 0 (Ici 0)) (𝓝 1) := by
  exact tendsto_lower_distortion_factor k |>.mono_left inf_le_left

end
end VPSP.P2ENNRealDistortionScalarLimit
#print axioms VPSP.P2ENNRealDistortionScalarLimit.tendsto_upper_distortion_factor_nhdsWithin_nonneg
