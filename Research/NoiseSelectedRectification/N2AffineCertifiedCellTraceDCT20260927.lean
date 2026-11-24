import Research.NoiseSelectedRectification.N2AffineCertifiedPhysicalCoefficient20260927
import Research.NoiseSelectedRectification.N3AffineActualSelectedCellGaussianDCT20260926

/-! A DCT producer for affine physical cells with an explicit a.e. normal-ray
trace. Arbitrary Borel certified cells do not automatically supply this trace. -/

namespace VPSP.N2AffineCertifiedCellTraceDCT20260927

open Set Filter Topology MeasureTheory ProbabilityTheory
open VPSP.P2NormalOnlyAffineRescaling

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Minimal indicator convergence required by the Gaussian DCT. -/
def HasAENormalIndicatorTrace (C : Set (ℝ × ℝ)) : Prop :=
  ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod volume),
    Tendsto (fun epsilon : ℝ =>
      if normalAffine 0 epsilon p ∈ C then (1 : ℝ) else 0)
      (𝓝[>] (0 : ℝ))
      (𝓝 (if (0, p.2) ∈ C then (1 : ℝ) else 0))

/-- A full normal window times any measurable tangent set has the trace
property pointwise; no tangent-boundary nullity is needed. -/
theorem hasAENormalIndicatorTrace_normalWindow_prod
    (a b : ℝ) (ha : a < 0) (hb : 0 < b) (T : Set ℝ) :
    HasAENormalIndicatorTrace (Set.Ioo a b ×ˢ T) := by
  apply ae_of_all
  intro p
  have hε : Tendsto (fun epsilon : ℝ => epsilon * p.1)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hid : Tendsto (fun epsilon : ℝ => epsilon)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hid.mul_const p.1
  have hinside : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      epsilon * p.1 ∈ Set.Ioo a b :=
    hε.eventually (Ioo_mem_nhds ha hb)
  apply tendsto_const_nhds.congr'
  filter_upwards [hinside] with epsilon he
  simp [normalAffine, Set.mem_prod, he, ha, hb]

/-- Dominated convergence for any measurable affine physical cell whose
moving normal-ray indicator has the stated a.e. zero-section trace. -/
theorem tendsto_affine_movingCell_integral_of_ae_trace
    (C : Set (ℝ × ℝ)) (hC : MeasurableSet C)
    (htrace : HasAENormalIndicatorTrace C) :
    Tendsto (fun epsilon : ℝ =>
      ∫ p : ℝ × ℝ,
        (if normalAffine 0 epsilon p ∈ C then (1 : ℝ) else 0) *
          ((gaussianPDFReal 0 1 (epsilon * p.1) *
            Real.exp (-(p.1 ^ 2) / 2)) * gaussianPDFReal 0 1 p.2)
        ∂((volume : Measure ℝ).prod volume))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ,
        (if (0, p.2) ∈ C then (1 : ℝ) else 0) *
          ((gaussianPDFReal 0 1 0 * Real.exp (-(p.1 ^ 2) / 2)) *
            gaussianPDFReal 0 1 p.2)
        ∂((volume : Measure ℝ).prod volume))) := by
  let W : ℝ → ℝ × ℝ → ℝ := fun epsilon p =>
    (gaussianPDFReal 0 1 (epsilon * p.1) * Real.exp (-(p.1 ^ 2) / 2)) *
      gaussianPDFReal 0 1 p.2
  let B : ℝ × ℝ → ℝ := fun p =>
    (gaussianPDFReal 0 1 0 * Real.exp (-(p.1 ^ 2) / 2)) *
      gaussianPDFReal 0 1 p.2
  let F : ℝ → ℝ × ℝ → ℝ := fun epsilon p =>
    (if normalAffine 0 epsilon p ∈ C then (1 : ℝ) else 0) * W epsilon p
  let L : ℝ × ℝ → ℝ := fun p =>
    (if (0, p.2) ∈ C then (1 : ℝ) else 0) * B p
  have hB : Integrable B ((volume : Measure ℝ).prod volume) := by
    have hg : Integrable (fun a : ℝ => Real.exp (-(a ^ 2) / 2)) volume := by
      convert integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2) using 1
      funext a
      congr 1
      ring
    exact (hg.const_mul (gaussianPDFReal 0 1 0)).mul_prod
      (integrable_gaussianPDFReal 0 1)
  have hmeas : ∀ epsilon : ℝ,
      AEStronglyMeasurable (F epsilon) ((volume : Measure ℝ).prod volume) := by
    intro epsilon
    have hc : Measurable (normalAffine (0 : ℝ) epsilon : ℝ × ℝ → ℝ × ℝ) := by
      change Measurable (fun p : ℝ × ℝ => ((0 : ℝ) + epsilon • p.1, p.2))
      fun_prop
    have hW : Measurable (W epsilon) := by
      dsimp [W]
      fun_prop
    have hi : Measurable (fun p : ℝ × ℝ =>
        if normalAffine 0 epsilon p ∈ C then (1 : ℝ) else 0) := by
      exact measurable_const.ite (hC.preimage hc) measurable_const
    exact (hi.mul hW).aestronglyMeasurable
  have hnormal (a : ℝ) : gaussianPDFReal 0 1 a ≤ gaussianPDFReal 0 1 0 := by
    unfold gaussianPDFReal
    simp only [NNReal.coe_one, mul_one, sub_zero, zero_pow (by norm_num : 2 ≠ 0),
      neg_zero, zero_div, Real.exp_zero, mul_one]
    have hexp : Real.exp (-a ^ 2 / 2) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg a))
        (by positivity)
    simpa using mul_le_mul_of_nonneg_left hexp
      (inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi)))
  have hdom : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod volume),
        ‖F epsilon p‖ ≤ B p := by
    apply Eventually.of_forall
    intro epsilon
    apply ae_of_all
    intro p
    have hposW : 0 ≤ W epsilon p := by
      dsimp [W]
      exact mul_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 1 _)
        (Real.exp_nonneg _)) (gaussianPDFReal_nonneg 0 1 _)
    have hleW : W epsilon p ≤ B p := by
      dsimp [W, B]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hnormal _) (Real.exp_nonneg _))
        (gaussianPDFReal_nonneg 0 1 _)
    by_cases hp : normalAffine 0 epsilon p ∈ C
    · simpa [F, hp, Real.norm_eq_abs, abs_of_nonneg hposW] using hleW
    · have hBpos : 0 ≤ B p := by
        dsimp [B]
        exact mul_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 1 _)
          (Real.exp_nonneg _)) (gaussianPDFReal_nonneg 0 1 _)
      simpa [F, hp] using hBpos
  have hlim : ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod volume),
      Tendsto (fun epsilon : ℝ => F epsilon p)
        (𝓝[>] (0 : ℝ)) (𝓝 (L p)) := by
    filter_upwards [htrace] with p hp
    have hpdfCont : Continuous (gaussianPDFReal 0 1) := by
      unfold gaussianPDFReal
      fun_prop
    have hid : Tendsto (fun epsilon : ℝ => epsilon)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hpdf : Tendsto (fun epsilon : ℝ => gaussianPDFReal 0 1 (epsilon * p.1))
        (𝓝[>] (0 : ℝ)) (𝓝 (gaussianPDFReal 0 1 0)) := by
      apply hpdfCont.continuousAt.tendsto.comp
      simpa using hid.mul_const p.1
    have hW : Tendsto (fun epsilon : ℝ => W epsilon p)
        (𝓝[>] (0 : ℝ)) (𝓝 (B p)) :=
      (hpdf.mul tendsto_const_nhds).mul tendsto_const_nhds
    exact hp.mul hW
  simpa only [F, L, W, B] using
    tendsto_integral_filter_of_dominated_convergence B
      (Eventually.of_forall hmeas) hdom hB hlim

end
end VPSP.N2AffineCertifiedCellTraceDCT20260927

#print axioms VPSP.N2AffineCertifiedCellTraceDCT20260927.hasAENormalIndicatorTrace_normalWindow_prod
#print axioms VPSP.N2AffineCertifiedCellTraceDCT20260927.tendsto_affine_movingCell_integral_of_ae_trace
