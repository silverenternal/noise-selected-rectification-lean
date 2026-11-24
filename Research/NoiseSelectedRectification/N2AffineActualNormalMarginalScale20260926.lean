import Research.NoiseSelectedRectification.N2AffineGlobalPhysicalProductDensity20260926
import Research.NoiseSelectedRectification.P2CompactCellGaussianScaling
import Research.NoiseSelectedRectification.P1EnergyGapComplement
import Research.NoiseSelectedRectification.N2PhysicalDensityAbsoluteContinuityProducer20260926

/-! Scalar marginal estimates for the actual affine Gaussian likelihood. -/

namespace VPSP.N2AffineActualNormalMarginalScale20260926

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
open VPSP.N2AffineGlobalPhysicalProductDensity20260926
open VPSP.P2CompactCellGaussianScaling
open VPSP.P1EnergyGapComplement
open VPSP.N2PhysicalDensityAbsoluteContinuityProducer20260926

noncomputable section

private def normalLikelihoodReal (epsilon a : ℝ) : ℝ :=
  gaussianPDFReal 0 1 a * Real.exp (-(a ^ 2) / (2 * epsilon ^ 2))

private theorem normalLikelihoodReal_nonneg (epsilon a : ℝ) :
    0 ≤ normalLikelihoodReal epsilon a :=
  mul_nonneg (gaussianPDFReal_nonneg 0 1 a) (Real.exp_nonneg _)

private theorem normalLikelihoodReal_integrable (epsilon : ℝ) :
    Integrable (normalLikelihoodReal epsilon) volume := by
  apply Integrable.mono' (integrable_gaussianPDFReal 0 1)
  · unfold normalLikelihoodReal
    fun_prop
  · filter_upwards [] with a
    have hle : Real.exp (-(a ^ 2) / (2 * epsilon ^ 2)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg (normalLikelihoodReal_nonneg epsilon a)]
    simpa [normalLikelihoodReal] using
      mul_le_mul_of_nonneg_left hle (gaussianPDFReal_nonneg 0 1 a)

/-- The full normal likelihood marginal has the same real mass as the scalar
Gaussian-prior integral. -/
theorem normalFactor_mass_eq_realIntegral (epsilon : ℝ) :
    (affineActualNormalLikelihoodFactor epsilon Set.univ).toReal =
      ∫ a : ℝ, normalLikelihoodReal epsilon a ∂volume := by
  rw [affineActualNormalLikelihoodFactor_eq_expDensity]
  rw [gaussianReal_of_var_ne_zero (μ := 0) (v := 1) (by norm_num)]
  have hpdf : Measurable (gaussianPDF 0 1) := measurable_gaussianPDF 0 1
  have hlike : Measurable (fun a : ℝ => ENNReal.ofReal
      (Real.exp (-(a ^ 2) / (2 * epsilon ^ 2)))) := by fun_prop
  rw [← withDensity_mul volume hpdf hlike]
  rw [withDensity_apply _ MeasurableSet.univ]
  simp only [MeasureTheory.setLIntegral_univ]
  have hintegrand :
      (∫⁻ a : ℝ, (gaussianPDF 0 1 * fun a => ENNReal.ofReal
        (Real.exp (-(a ^ 2) / (2 * epsilon ^ 2)))) a ∂volume) =
      ∫⁻ a : ℝ, ENNReal.ofReal (normalLikelihoodReal epsilon a) ∂volume := by
    apply lintegral_congr
    intro a
    simp [normalLikelihoodReal, gaussianPDF,
      ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 a)]
  rw [hintegrand]
  have hnonneg : 0 ≤ᵐ[volume] normalLikelihoodReal epsilon :=
    Filter.Eventually.of_forall (normalLikelihoodReal_nonneg epsilon)
  rw [← ofReal_integral_eq_lintegral_ofReal
    (normalLikelihoodReal_integrable epsilon) hnonneg]
  simp only [ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonneg)]

theorem normalFactor_set_toReal_eq_realIntegral
    (epsilon : ℝ) (S : Set ℝ) (hS : MeasurableSet S) :
    (affineActualNormalLikelihoodFactor epsilon S).toReal =
      ∫ a in S, normalLikelihoodReal epsilon a ∂volume := by
  rw [affineActualNormalLikelihoodFactor_eq_expDensity]
  rw [gaussianReal_of_var_ne_zero (μ := 0) (v := 1) (by norm_num)]
  have hpdf : Measurable (gaussianPDF 0 1) := measurable_gaussianPDF 0 1
  have hlike : Measurable (fun a : ℝ => ENNReal.ofReal
      (Real.exp (-(a ^ 2) / (2 * epsilon ^ 2)))) := by fun_prop
  rw [← withDensity_mul volume hpdf hlike]
  rw [withDensity_apply _ hS]
  have hintegrand :
      (∫⁻ a in S, (gaussianPDF 0 1 * fun a => ENNReal.ofReal
        (Real.exp (-(a ^ 2) / (2 * epsilon ^ 2)))) a ∂volume) =
      ∫⁻ a in S, ENNReal.ofReal (normalLikelihoodReal epsilon a) ∂volume := by
    apply lintegral_congr
    intro a
    simp [normalLikelihoodReal, gaussianPDF,
      ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 a)]
  rw [hintegrand]
  have hnonneg : 0 ≤ᵐ[volume.restrict S] normalLikelihoodReal epsilon :=
    Filter.Eventually.of_forall (normalLikelihoodReal_nonneg epsilon)
  rw [← ofReal_integral_eq_lintegral_ofReal
    (normalLikelihoodReal_integrable epsilon).integrableOn hnonneg]
  simp only [ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonneg)]

private theorem gaussianPDFReal_standard_le_at_zero (a : ℝ) :
    gaussianPDFReal 0 1 a ≤ gaussianPDFReal 0 1 0 := by
  unfold gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero, zero_pow (by norm_num : 2 ≠ 0),
    neg_zero, zero_div, Real.exp_zero, mul_one]
  have hexp : Real.exp (-a ^ 2 / 2) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg a))
      (by positivity)
  simpa using mul_le_mul_of_nonneg_left hexp
    (inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi)))

/-- The complete normal factor, unlike a selected-cell submass, is itself
bounded by a constant times the one-dimensional noise scale. -/
theorem normalFactor_total_toReal_le_noiseScale
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (affineActualNormalLikelihoodFactor epsilon Set.univ).toReal ≤
      gaussianPDFReal 0 1 0 *
        (epsilon * ∫ a : ℝ, Real.exp (-‖a‖ ^ 2 / 2)) := by
  rw [normalFactor_mass_eq_realIntegral]
  let g : ℝ → ℝ := fun a => Real.exp (-(a ^ 2) / (2 * epsilon ^ 2))
  have hg : Integrable g volume := by
    simpa only [g, sub_zero, Real.norm_eq_abs, sq_abs] using
      (integrable_shiftedGaussian (A := ℝ) 0 hepsilon)
  have hpoint : ∀ a, normalLikelihoodReal epsilon a ≤
      gaussianPDFReal 0 1 0 * g a := by
    intro a
    exact mul_le_mul_of_nonneg_right
      (gaussianPDFReal_standard_le_at_zero a) (Real.exp_nonneg _)
  have hle : (∫ a : ℝ, normalLikelihoodReal epsilon a) ≤
      ∫ a : ℝ, gaussianPDFReal 0 1 0 * g a :=
    integral_mono (normalLikelihoodReal_integrable epsilon)
      (hg.const_mul _) hpoint
  rw [integral_const_mul] at hle
  have hscale : (∫ a : ℝ, g a) =
      epsilon * ∫ a : ℝ, Real.exp (-‖a‖ ^ 2 / 2) := by
    simpa only [g, sub_zero, Real.norm_eq_abs, sq_abs, Module.finrank_self,
      pow_one] using (integral_shiftedGaussian_eq_noise_pow (A := ℝ) 0 hepsilon)
  rwa [hscale] at hle

/-- Outside a fixed normal tube, the one-dimensional likelihood enjoys the
raw exponential gap bound under the standard Gaussian probability prior. -/
theorem normalFactor_outside_toReal_le_gap
    {epsilon δ : ℝ} (hepsilon : 0 < epsilon) (hδ : 0 < δ) :
    (affineActualNormalLikelihoodFactor epsilon
      (Metric.ball (0 : ℝ) δ)ᶜ).toReal ≤
      Real.exp (-(δ ^ 2) / (2 * epsilon ^ 2)) := by
  let S : Set ℝ := (Metric.ball (0 : ℝ) δ)ᶜ
  have hS : MeasurableSet S := Metric.isOpen_ball.measurableSet.compl
  rw [normalFactor_set_toReal_eq_realIntegral epsilon S hS]
  let E : ℝ := Real.exp (-(δ ^ 2) / (2 * epsilon ^ 2))
  have hpoint : ∀ a ∈ S, normalLikelihoodReal epsilon a ≤
      E * gaussianPDFReal 0 1 a := by
    intro a ha
    have haAbs : δ ≤ |a| := by
      have hnot : ¬ dist a 0 < δ := ha
      simpa [Real.dist_eq, abs_sub_comm] using le_of_not_gt hnot
    have hsq : δ ^ 2 ≤ a ^ 2 := by
      nlinarith [sq_abs a, sq_nonneg (|a| - δ), abs_nonneg a]
    have hexp : Real.exp (-(a ^ 2) / (2 * epsilon ^ 2)) ≤ E := by
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right (by linarith) (by positivity)
    unfold normalLikelihoodReal
    exact (mul_le_mul_of_nonneg_left hexp
      (gaussianPDFReal_nonneg 0 1 a)).trans_eq (by ring)
  have hle : (∫ a in S, normalLikelihoodReal epsilon a ∂volume) ≤
      ∫ a in S, E * gaussianPDFReal 0 1 a ∂volume :=
    setIntegral_mono_on (normalLikelihoodReal_integrable epsilon).integrableOn
      ((integrable_gaussianPDFReal 0 1).const_mul E).integrableOn hS hpoint
  rw [integral_const_mul] at hle
  have hpdf : (∫ a in S, gaussianPDFReal 0 1 a ∂volume) ≤ 1 := by
    calc
      (∫ a in S, gaussianPDFReal 0 1 a ∂volume) ≤
          ∫ a : ℝ, gaussianPDFReal 0 1 a ∂volume :=
        setIntegral_le_integral (integrable_gaussianPDFReal 0 1)
          (Filter.Eventually.of_forall (gaussianPDFReal_nonneg 0 1))
      _ = 1 := integral_gaussianPDFReal_eq_one (μ := 0) (v := 1) (by norm_num)
  have hE : 0 ≤ E := Real.exp_nonneg _
  dsimp [E] at hle ⊢
  nlinarith [mul_le_mul_of_nonneg_left hpdf hE]

/-- The normal marginal outside every fixed positive tube is negligible
after division by the one-dimensional noise scale. -/
theorem normalFactor_outside_div_noise_tendsto_zero
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun epsilon : ℝ =>
      (affineActualNormalLikelihoodFactor epsilon
        (Metric.ball (0 : ℝ) δ)ᶜ).toReal / epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hgap : Tendsto (fun epsilon : ℝ =>
      Real.exp (-(δ ^ 2) / (2 * epsilon ^ 2)) / epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [pow_one, neg_div] using
      (rescaled_energyGap_tail_tendsto_zero (sq_pos_of_pos hδ) 1)
  apply squeeze_zero'
    (by
      filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
      exact div_nonneg ENNReal.toReal_nonneg hepsilon.le)
    ?_ hgap
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  exact div_le_div_of_nonneg_right
    (normalFactor_outside_toReal_le_gap hepsilon hδ) hepsilon.le

theorem normalFactor_measure_le_prior (epsilon : ℝ)
    (S : Set ℝ) (hS : MeasurableSet S) :
    affineActualNormalLikelihoodFactor epsilon S ≤ (gaussianReal 0 1) S := by
  rw [affineActualNormalLikelihoodFactor_eq_expDensity]
  have hbound : ∀ᵐ a ∂(gaussianReal 0 1),
      ENNReal.ofReal (Real.exp (-(a ^ 2) / (2 * epsilon ^ 2))) ≤ 1 := by
    filter_upwards [] with a
    apply ENNReal.ofReal_le_one.mpr
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg a)) (by positivity)
  simpa using (withDensity_measure_le_const_mul (μ := gaussianReal 0 1)
    (C := 1) hbound hS)

/-- The unchanged tangent standard Gaussian admits compact cores of
arbitrarily small complementary mass. -/
theorem exists_compact_tangentGaussian_tail_le
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ K : Set ℝ, IsCompact K ∧ (gaussianReal 0 1) Kᶜ ≤ η := by
  obtain ⟨K, hK, htail⟩ :=
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := gaussianReal 0 1))) η hη
  exact ⟨K, hK, htail _ (Set.mem_singleton _)⟩

#print axioms normalFactor_total_toReal_le_noiseScale
#print axioms normalFactor_outside_div_noise_tendsto_zero
#print axioms exists_compact_tangentGaussian_tail_le

end
end VPSP.N2AffineActualNormalMarginalScale20260926
