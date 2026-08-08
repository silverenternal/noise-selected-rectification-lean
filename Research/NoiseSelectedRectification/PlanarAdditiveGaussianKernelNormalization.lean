import Research.NoiseSelectedRectification.PlanarGaussianAffineKernelDisintegration

/-!
# Planar additive-Gaussian kernel normalization

The posterior code uses a real-valued planar additive kernel, while the
measure-level affine-Gaussian theorem is stated through its `ENNReal`
density.  This file connects those two exact normalizations at positive
variance.  It is deliberately independent of the radial-twist geometry.
-/

namespace VPSP.PlanarAdditiveGaussianKernelNormalization

open Set MeasureTheory ProbabilityTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistProbability
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.PlanarGaussianAffineKernelDisintegration

noncomputable section

private theorem measurable_additiveGaussianKernel (v : ℝ) (m : ℝ × ℝ) :
    Measurable (additiveGaussianKernel v m) := by
  unfold additiveGaussianKernel additiveGaussianKernelReal radiusSquared
  fun_prop

private theorem additiveGaussianKernelReal_nonneg' {v : ℝ} (hv : 0 < v)
    (m z : ℝ × ℝ) :
    0 ≤ additiveGaussianKernelReal v m z := by
  unfold additiveGaussianKernelReal
  exact mul_nonneg (inv_pos.mpr (by positivity)).le (Real.exp_pos _).le

/-- The real planar additive Gaussian is integrable at every strictly
positive scalar covariance.  The proof obtains its finite `L¹` mass from the
already-certified affine pushforward probability law, rather than treating a
formal density identity as a law. -/
theorem integrable_additiveGaussianKernelReal
    {v : ℝ} (hv : 0 < v) (m : ℝ × ℝ) :
    Integrable (fun z => additiveGaussianKernelReal v m z) volume := by
  let s : ℝ := Real.sqrt v
  have hs : s ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hv)
  have hsq : s ^ 2 = v := by
    dsimp [s]
    rw [Real.sq_sqrt hv.le]
  have hmap := map_affine_standardGaussianMeasure hs m
  rw [hsq] at hmap
  letI : IsProbabilityMeasure
      (volume.withDensity (additiveGaussianKernel v m)) := by
    exact ⟨by
      rw [← hmap]
      exact (Measure.isProbabilityMeasure_map
        (show AEMeasurable (fun w : ℝ × ℝ => m + s • w) standardGaussianMeasure from
          (show Continuous (fun w : ℝ × ℝ => m + s • w) by fun_prop).measurable.aemeasurable)).measure_univ⟩
  have hlin : ∫⁻ z, additiveGaussianKernel v m z ∂volume = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply (additiveGaussianKernel v m)
      MeasurableSet.univ]
    simp
  have hlin_fin : ∫⁻ z, additiveGaussianKernel v m z ∂volume ≠ (⊤ : ENNReal) := by
    rw [hlin]
    simp
  have htoReal : Integrable (fun z => (additiveGaussianKernel v m z).toReal)
      volume :=
    integrable_toReal_of_lintegral_ne_top
      (measurable_additiveGaussianKernel v m).aemeasurable hlin_fin
  convert htoReal using 1
  funext z
  unfold additiveGaussianKernel
  rw [ENNReal.toReal_ofReal]
  exact additiveGaussianKernelReal_nonneg' hv m z

/-- Exact full-space normalization of the real planar additive kernel. -/
theorem integral_additiveGaussianKernelReal_eq_one
    {v : ℝ} (hv : 0 < v) (m : ℝ × ℝ) :
    ∫ z, additiveGaussianKernelReal v m z ∂volume = 1 := by
  let s : ℝ := Real.sqrt v
  have hs : s ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hv)
  have hsq : s ^ 2 = v := by
    dsimp [s]
    rw [Real.sq_sqrt hv.le]
  have hmap := map_affine_standardGaussianMeasure hs m
  rw [hsq] at hmap
  letI : IsProbabilityMeasure
      (volume.withDensity (additiveGaussianKernel v m)) := by
    exact ⟨by
      rw [← hmap]
      exact (Measure.isProbabilityMeasure_map
        (show AEMeasurable (fun w : ℝ × ℝ => m + s • w) standardGaussianMeasure from
          (show Continuous (fun w : ℝ × ℝ => m + s • w) by fun_prop).measurable.aemeasurable)).measure_univ⟩
  have hlin : ∫⁻ z, additiveGaussianKernel v m z ∂volume = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply (additiveGaussianKernel v m)
      MeasurableSet.univ]
    simp
  have hInt := integrable_additiveGaussianKernelReal hv m
  apply (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun z => additiveGaussianKernelReal_nonneg' hv m z)
    zero_le_one).mp
  rw [ofReal_integral_eq_lintegral_ofReal hInt
    (ae_of_all _ fun z => additiveGaussianKernelReal_nonneg' hv m z)]
  calc
    (∫⁻ z, ENNReal.ofReal (additiveGaussianKernelReal v m z) ∂volume) =
        ∫⁻ z, additiveGaussianKernel v m z ∂volume := by
      apply lintegral_congr
      intro z
      rfl
    _ = 1 := hlin
    _ = ENNReal.ofReal 1 := by norm_num

/-- Every measurable target region captures at most unit mass of the real
planar additive Gaussian. -/
theorem setIntegral_additiveGaussianKernelReal_le_one
    {v : ℝ} (hv : 0 < v) (m : ℝ × ℝ) (S : Set (ℝ × ℝ)) :
    ∫ z in S, additiveGaussianKernelReal v m z ∂volume ≤ 1 := by
  calc
    (∫ z in S, additiveGaussianKernelReal v m z ∂volume) ≤
        ∫ z, additiveGaussianKernelReal v m z ∂volume :=
      setIntegral_le_integral (integrable_additiveGaussianKernelReal hv m)
        (ae_of_all _ fun z => additiveGaussianKernelReal_nonneg' hv m z)
    _ = 1 := integral_additiveGaussianKernelReal_eq_one hv m

end

end VPSP.PlanarAdditiveGaussianKernelNormalization

#print axioms
  VPSP.PlanarAdditiveGaussianKernelNormalization.integrable_additiveGaussianKernelReal
#print axioms
  VPSP.PlanarAdditiveGaussianKernelNormalization.integral_additiveGaussianKernelReal_eq_one
#print axioms
  VPSP.PlanarAdditiveGaussianKernelNormalization.setIntegral_additiveGaussianKernelReal_le_one
