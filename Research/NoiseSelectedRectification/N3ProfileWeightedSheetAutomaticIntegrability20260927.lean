import Research.NoiseSelectedRectification.N3ProfileWeightedSheetDifferenceQuotient20260927

/-! Automatic integrability of the two odd first-variation terms for a
bounded continuous observable with bounded continuous normal derivative. -/

namespace VPSP.N3ProfileWeightedSheetAutomaticIntegrability20260927

open Filter MeasureTheory Set Topology
open VPSP.P1PeriodicCleanFibreClass
open VPSP.N2ProfileClassSheetSecondOrder20260927
open VPSP.N2ProfileClassFGeometry20260927
open VPSP.N2PeriodicExplicitSheetSecondOrderAtoms20260927
open VPSP.P1PeriodicMixedCodimensionRescaledSheet
open VPSP.N3ProfileWeightedSheetDifferenceQuotient20260927

noncomputable section

theorem integrable_sheetVariation_mul_bounded_trace
    (profile : PeriodicSimpleRootProfile) (f : ℝ × ℝ → ℝ)
    (hf : Continuous f) {M : ℝ} (hbound : ∀ z, |f z| ≤ M) :
    Integrable (fun p : ℝ × ℝ => sheetVariation profile p * f (p.1, 0)) volume := by
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ => sheetVariation profile p * f (p.1, 0)) volume := by
    have hf0 : Continuous (fun p : ℝ × ℝ => f (p.1, 0)) := by
      apply hf.comp
      fun_prop
    have hvar : Continuous (sheetVariation profile) := by
      unfold sheetVariation sheetLimit sheetScaledKernel
      have hg : Continuous profile.g := profile.contDiff_three.continuous
      fun_prop
    exact (hvar.mul hf0).aestronglyMeasurable
  refine (integrable_sheetVariation profile).norm.const_mul M |>.mono' hmeas ?_
  filter_upwards with p
  rw [Real.norm_eq_abs, abs_mul]
  have h := mul_le_mul_of_nonneg_left (hbound (p.1, 0))
    (abs_nonneg (sheetVariation profile p))
  simpa only [Real.norm_eq_abs, mul_comm] using h

theorem integrable_sheetLimit_normal_mul_bounded_trace
    (profile : PeriodicSimpleRootProfile) (df : ℝ → ℝ)
    (hdf : Continuous df) {D : ℝ} (hbound : ∀ s, |df s| ≤ D) :
    Integrable (fun p : ℝ × ℝ => sheetLimit profile p * p.2 * df p.1) volume := by
  have hG : Integrable (fun s : ℝ => Real.exp (-(s ^ 2) / 2)) volume := by
    convert integrable_exp_neg_mul_sq (by norm_num : 0 < (1 / 2 : ℝ)) using 1
    ext s
    congr 1
    ring
  have hg : Integrable (fun u : ℝ => |u| * Real.exp (-(u ^ 2) / 8)) volume := by
    convert integrable_abs_pow_mul_gaussian 1 (1 / 8) (by norm_num) using 1
    funext u
    simp only [pow_one]
    congr 1
    ring
  have hprod : Integrable (fun p : ℝ × ℝ =>
      D * (Real.exp (-(p.1 ^ 2) / 2) *
        (|p.2| * Real.exp (-(p.2 ^ 2) / 8)))) volume := by
    rw [Measure.volume_eq_prod]
    exact (hG.mul_prod hg).const_mul D
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ => sheetLimit profile p * p.2 * df p.1) volume := by
    have hlim : Continuous (sheetLimit profile) := by
      unfold sheetLimit sheetScaledKernel
      have hgp : Continuous profile.g := profile.contDiff_three.continuous
      fun_prop
    have hdfp : Continuous (fun p : ℝ × ℝ => df p.1) := hdf.comp continuous_fst
    exact ((hlim.mul continuous_snd).mul hdfp).aestronglyMeasurable
  refine hprod.mono' hmeas ?_
  filter_upwards with p
  have hlim := sheetLimit_nonneg_le_gaussian profile p
  have hD : 0 ≤ D := (abs_nonneg (df p.1)).trans (hbound p.1)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hlim.1]
  have h1 : sheetLimit profile p * |p.2| * |df p.1| ≤
      (Real.exp (-(p.1 ^ 2) / 2) * Real.exp (-(p.2 ^ 2) / 8)) *
        |p.2| * D := by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_right hlim.2 (abs_nonneg p.2)
    · exact hbound p.1
    · positivity
    · positivity
  simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity :
    0 ≤ D * (Real.exp (-(p.1 ^ 2) / 2) *
      (|p.2| * Real.exp (-(p.2 ^ 2) / 8)))), mul_assoc, mul_comm, mul_left_comm]
    using h1

/-- No caller-supplied `h₀`/`h₁` integrability remains: bounded continuous
observable and bounded continuous normal trace derivative imply both. -/
theorem weightedProfileSheetDifferenceQuotient_integral_tendsto_zero_of_bounded_trace
    (profile : PeriodicSimpleRootProfile) (f : ℝ × ℝ → ℝ)
    (df : ℝ → ℝ)
    (hf : Continuous f) (hdf : Continuous df)
    {M D : ℝ} (hbound : ∀ z, |f z| ≤ M)
    (hdfbound : ∀ s, |df s| ≤ D)
    (hLip : ∀ s h : ℝ, |f (s, h) - f (s, 0)| ≤ D * |h|)
    (hderiv : ∀ s : ℝ, HasDerivAt (fun h : ℝ => f (s, h)) (df s) 0) :
    Tendsto (fun ε : ℝ =>
      ∫ p : ℝ × ℝ, weightedProfileSheetDifferenceQuotient profile f ε p ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hD : 0 ≤ D := (abs_nonneg (df 0)).trans (hdfbound 0)
  exact weightedProfileSheetDifferenceQuotient_integral_tendsto_zero
    profile f df hf hD hbound hLip hderiv
    (integrable_sheetVariation_mul_bounded_trace profile f hf hbound)
    (integrable_sheetLimit_normal_mul_bounded_trace profile df hdf hdfbound)

end
end VPSP.N3ProfileWeightedSheetAutomaticIntegrability20260927

#print axioms VPSP.N3ProfileWeightedSheetAutomaticIntegrability20260927.integrable_sheetVariation_mul_bounded_trace
#print axioms VPSP.N3ProfileWeightedSheetAutomaticIntegrability20260927.integrable_sheetLimit_normal_mul_bounded_trace
#print axioms VPSP.N3ProfileWeightedSheetAutomaticIntegrability20260927.weightedProfileSheetDifferenceQuotient_integral_tendsto_zero_of_bounded_trace
