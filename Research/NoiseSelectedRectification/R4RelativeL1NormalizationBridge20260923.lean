import Research.NoiseSelectedRectification.R4RelativeEvidenceNormalizerAtom20260923

/-!
# Relative `L¹` normalized-density bridge for R4

A relative raw-density `L¹` estimate controls the normalized densities after
one proves positivity of the actual evidence.  This is the algebraic part of
the R4 `(Erel) → (TVrel)` step; it does not establish the kernel estimate
that supplies the raw `L¹` hypothesis.
-/

namespace VPSP.R4RelativeL1NormalizationBridge20260923

noncomputable section

open MeasureTheory
open VPSP.R4RelativeEvidenceNormalizerAtom20260923

/-- A relative raw `L¹` error gives the corresponding relative error of the
literal normalizing constants. -/
theorem relative_l1_error_normalizer_ratio
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f g : X → ℝ) (θ : ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (herror : ∫ x, |f x - g x| ∂μ ≤ θ * ∫ x, g x ∂μ)
    (hreference : 0 < ∫ x, g x ∂μ) :
    |(∫ x, f x ∂μ) / (∫ x, g x ∂μ) - 1| ≤ θ := by
  have hnorm : |∫ x, f x ∂μ - ∫ x, g x ∂μ| ≤ ∫ x, |f x - g x| ∂μ := by
    rw [← integral_sub hf hg]
    exact norm_integral_le_integral_norm (f - g)
  have hdiv : |(∫ x, f x ∂μ - ∫ x, g x ∂μ) / (∫ x, g x ∂μ)| ≤ θ := by
    rw [abs_div, abs_of_pos hreference]
    exact (div_le_iff₀ hreference).2 (hnorm.trans herror)
  have heq : (∫ x, f x ∂μ) / (∫ x, g x ∂μ) - 1 =
      ((∫ x, f x ∂μ) - ∫ x, g x ∂μ) / (∫ x, g x ∂μ) := by
    field_simp [ne_of_gt hreference]
  rw [heq]
  exact hdiv

/-- The literal difference of normalized densities splits into a transported
raw error and a scalar normalizer error. -/
theorem normalized_density_difference_decomposition
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f g : X → ℝ) (hactual : (∫ x, f x ∂μ) ≠ 0)
    (hreference : (∫ x, g x ∂μ) ≠ 0) (x : X) :
    f x / (∫ x, f x ∂μ) - g x / (∫ x, g x ∂μ) =
      (f x - g x) / (∫ x, f x ∂μ) +
        ((∫ x, g x ∂μ) - ∫ x, f x ∂μ) / (∫ x, f x ∂μ) *
          (g x / (∫ x, g x ∂μ)) := by
  field_simp
  ring


/-- The normalized `L¹` discrepancy is bounded by its two explicit terms:
the transported raw discrepancy and the change of normalizing constant.  The
statement is intentionally exact about both literal evidences. -/
theorem normalized_density_l1_le_transport_plus_normalizer
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f g : X → ℝ) (hactual : (∫ x, f x ∂μ) ≠ 0)
    (hreference : (∫ x, g x ∂μ) ≠ 0)
    (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, |f x / (∫ x, f x ∂μ) - g x / (∫ x, g x ∂μ)| ∂μ) ≤
      (∫ x, |(f x - g x) / (∫ x, f x ∂μ)| ∂μ) +
        ∫ x, |((∫ x, g x ∂μ) - ∫ x, f x ∂μ) /
          (∫ x, f x ∂μ) * (g x / (∫ x, g x ∂μ))| ∂μ := by
  let u : X → ℝ := fun x => (f x - g x) / (∫ x, f x ∂μ)
  let v : X → ℝ := fun x =>
    ((∫ x, g x ∂μ) - ∫ x, f x ∂μ) / (∫ x, f x ∂μ) *
      (g x / (∫ x, g x ∂μ))
  have hu : Integrable u μ := (hf.sub hg).div_const _
  have hv : Integrable v μ :=
    ((hg.div_const _).const_mul _)
  have hpoint : ∀ x : X,
      |f x / (∫ x, f x ∂μ) - g x / (∫ x, g x ∂μ)| ≤ |u x| + |v x| := by
    intro x
    rw [normalized_density_difference_decomposition μ f g hactual hreference x]
    exact abs_add_le _ _
  calc
    (∫ x, |f x / (∫ x, f x ∂μ) - g x / (∫ x, g x ∂μ)| ∂μ) ≤
        ∫ x, (|u x| + |v x|) ∂μ :=
      integral_mono ((hf.div_const _).sub (hg.div_const _)).norm
        (hu.norm.add hv.norm) hpoint
    _ = (∫ x, |u x| ∂μ) + ∫ x, |v x| ∂μ := integral_add hu.norm hv.norm
    _ = (∫ x, |(f x - g x) / (∫ x, f x ∂μ)| ∂μ) +
        ∫ x, |((∫ x, g x ∂μ) - ∫ x, f x ∂μ) /
          (∫ x, f x ∂μ) * (g x / (∫ x, g x ∂μ))| ∂μ := rfl


/-- Once both literal evidences are positive and the reference density is
nonnegative, normalized `L¹` error is at most twice the raw error divided by
the actual evidence. -/
theorem normalized_density_l1_le_two_mul_raw_over_actual
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f g : X → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hactual : 0 < ∫ x, f x ∂μ) (hreference : 0 < ∫ x, g x ∂μ)
    (hg_nonneg : ∀ x, 0 ≤ g x) :
    (∫ x, |f x / (∫ x, f x ∂μ) - g x / (∫ x, g x ∂μ)| ∂μ) ≤
      2 * (∫ x, |f x - g x| ∂μ) / (∫ x, f x ∂μ) := by
  have hAne : (∫ x, f x ∂μ) ≠ 0 := ne_of_gt hactual
  have hCne : (∫ x, g x ∂μ) ≠ 0 := ne_of_gt hreference
  have hbase := normalized_density_l1_le_transport_plus_normalizer
    μ f g hAne hCne hf hg
  have htransport :
      (∫ x, |(f x - g x) / (∫ x, f x ∂μ)| ∂μ) =
        (∫ x, |f x - g x| ∂μ) / (∫ x, f x ∂μ) := by
    simp_rw [abs_div, abs_of_pos hactual]
    exact integral_div _ _
  have hgnorm_nonneg : ∀ x, 0 ≤ g x / (∫ x, g x ∂μ) := by
    intro x
    exact div_nonneg (hg_nonneg x) hreference.le
  have hpointabs : ∀ x : X,
      |((∫ x, g x ∂μ) - ∫ x, f x ∂μ) /
          (∫ x, f x ∂μ) * (g x / (∫ x, g x ∂μ))| =
        (|(∫ x, g x ∂μ) - ∫ x, f x ∂μ| / (∫ x, f x ∂μ)) *
          (g x / (∫ x, g x ∂μ)) := by
    intro x
    rw [abs_mul, abs_div, abs_of_pos hactual, abs_of_nonneg (hgnorm_nonneg x)]
  have hnormalizer :
      (∫ x, |((∫ x, g x ∂μ) - ∫ x, f x ∂μ) /
          (∫ x, f x ∂μ) * (g x / (∫ x, g x ∂μ))| ∂μ) =
        |(∫ x, g x ∂μ) - ∫ x, f x ∂μ| / (∫ x, f x ∂μ) := by
    simp_rw [hpointabs]
    rw [integral_const_mul, integral_div]
    field_simp
  have hraw : |(∫ x, g x ∂μ) - ∫ x, f x ∂μ| ≤
      ∫ x, |f x - g x| ∂μ := by
    rw [← abs_sub_comm, ← integral_sub hf hg]
    exact norm_integral_le_integral_norm (f - g)
  rw [htransport, hnormalizer] at hbase
  have hdivide : |(∫ x, g x ∂μ) - ∫ x, f x ∂μ| / (∫ x, f x ∂μ) ≤
      (∫ x, |f x - g x| ∂μ) / (∫ x, f x ∂μ) :=
    div_le_div_of_nonneg_right hraw hactual.le
  calc
    (∫ x, |f x / (∫ x, f x ∂μ) - g x / (∫ x, g x ∂μ)| ∂μ) ≤
        (∫ x, |f x - g x| ∂μ) / (∫ x, f x ∂μ) +
          |(∫ x, g x ∂μ) - ∫ x, f x ∂μ| / (∫ x, f x ∂μ) := hbase
    _ ≤ (∫ x, |f x - g x| ∂μ) / (∫ x, f x ∂μ) +
          (∫ x, |f x - g x| ∂μ) / (∫ x, f x ∂μ) :=
      add_le_add_right hdivide _
    _ = 2 * (∫ x, |f x - g x| ∂μ) / (∫ x, f x ∂μ) := by ring



/-- A pointwise weighted envelope and its relative moment estimate supply the
raw relative `L¹` premise required by the normalization theorems. -/
theorem weighted_envelope_gives_relative_l1_error
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f g e : X → ℝ) (θ : ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (he : Integrable e μ)
    (hpoint : ∀ x, |f x - g x| ≤ e x)
    (hmoment : ∫ x, e x ∂μ ≤ θ * ∫ x, g x ∂μ) :
    ∫ x, |f x - g x| ∂μ ≤ θ * ∫ x, g x ∂μ := by
  exact (integral_mono (hf.sub hg).norm he hpoint).trans hmoment

/-- The complete algebraic R4 normalization step.  A raw relative `L¹`
bound with margin `theta < 1` yields the normalized-density bound
`2 theta / (1-theta)`.  Proving the raw hypothesis remains the analytic
kernel-moment obligation. -/
theorem relative_l1_error_normalized_density_bound
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f g : X → ℝ) (θ : ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (herror : ∫ x, |f x - g x| ∂μ ≤ θ * ∫ x, g x ∂μ)
    (hθ : θ < 1) (hreference : 0 < ∫ x, g x ∂μ)
    (hg_nonneg : ∀ x, 0 ≤ g x) :
    (∫ x, |f x / (∫ x, f x ∂μ) - g x / (∫ x, g x ∂μ)| ∂μ) ≤
      2 * θ / (1 - θ) := by
  have hactual : 0 < ∫ x, f x ∂μ :=
    relative_l1_error_actual_evidence_pos μ f g θ hf hg herror hθ hreference
  have hraw_nonneg : 0 ≤ ∫ x, |f x - g x| ∂μ :=
    integral_nonneg fun x => abs_nonneg _
  have hθ_nonneg : 0 ≤ θ := by
    have : 0 ≤ θ * ∫ x, g x ∂μ := hraw_nonneg.trans herror
    exact nonneg_of_mul_nonneg_right (by simpa [mul_comm] using this) hreference
  have hmargin : 0 < 1 - θ := sub_pos.mpr hθ
  have hlower : (1 - θ) * (∫ x, g x ∂μ) ≤ ∫ x, f x ∂μ :=
    relative_l1_error_gives_actual_evidence_lower μ f g θ hf hg herror
  have hraw_bound : 2 * (∫ x, |f x - g x| ∂μ) ≤
      2 * θ * (∫ x, g x ∂μ) := by nlinarith
  have hfactor_nonneg : 0 ≤ 2 * θ / (1 - θ) := by positivity
  have hfactor : 2 * θ * (∫ x, g x ∂μ) ≤
      (2 * θ / (1 - θ)) * (∫ x, f x ∂μ) := by
    calc
      2 * θ * (∫ x, g x ∂μ) =
          (2 * θ / (1 - θ)) * ((1 - θ) * (∫ x, g x ∂μ)) := by
        field_simp
      _ ≤ (2 * θ / (1 - θ)) * (∫ x, f x ∂μ) :=
        mul_le_mul_of_nonneg_left hlower hfactor_nonneg
  have hquotient : 2 * (∫ x, |f x - g x| ∂μ) / (∫ x, f x ∂μ) ≤
      2 * θ / (1 - θ) := by
    apply (div_le_iff₀ hactual).2
    exact hraw_bound.trans hfactor
  exact (normalized_density_l1_le_two_mul_raw_over_actual μ f g hf hg hactual
    hreference hg_nonneg).trans hquotient

/-- A weighted relative-moment certificate therefore gives the R4 normalized
`L¹` estimate after the stated positivity and margin conditions. -/
theorem weighted_envelope_gives_normalized_density_bound
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f g e : X → ℝ) (θ : ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (he : Integrable e μ)
    (hpoint : ∀ x, |f x - g x| ≤ e x)
    (hmoment : ∫ x, e x ∂μ ≤ θ * ∫ x, g x ∂μ)
    (hθ : θ < 1) (hreference : 0 < ∫ x, g x ∂μ)
    (hg_nonneg : ∀ x, 0 ≤ g x) :
    (∫ x, |f x / (∫ x, f x ∂μ) - g x / (∫ x, g x ∂μ)| ∂μ) ≤
      2 * θ / (1 - θ) := by
  exact relative_l1_error_normalized_density_bound μ f g θ hf hg
    (weighted_envelope_gives_relative_l1_error μ f g e θ hf hg he hpoint hmoment)
    hθ hreference hg_nonneg


#print axioms weighted_envelope_gives_relative_l1_error
#print axioms weighted_envelope_gives_normalized_density_bound
#print axioms relative_l1_error_normalizer_ratio
#print axioms normalized_density_difference_decomposition
#print axioms normalized_density_l1_le_transport_plus_normalizer
#print axioms normalized_density_l1_le_two_mul_raw_over_actual
#print axioms relative_l1_error_normalized_density_bound

end
end VPSP.R4RelativeL1NormalizationBridge20260923
