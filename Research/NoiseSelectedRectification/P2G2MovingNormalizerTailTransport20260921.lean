import Research.NoiseSelectedRectification.P2G2NormalizedPosteriorTailFromEnvelopeSubset20260918

/-!
# Moving-normalizer tail transport

The earlier normalized-tail atom divides by one fixed scalar.  A small-noise
posterior instead normally has an evidence `Z ε` that changes with ε and may
itself tend to zero.  The correct sufficient condition is relative: a raw tail
bound `b ε` must satisfy `b ε / Z ε → 0`, with eventual positivity of `Z ε`.
This module proves exactly that transport and does not manufacture either the
raw bound or the evidence lower scale from NSR-S geometry.
-/

namespace VPSP.P2G2MovingNormalizerTailTransport20260921

open Filter MeasureTheory Set Topology

noncomputable section

variable {X : Type*} [MeasurableSpace X]

/-- A raw tail integral bounded by a quantity negligible relative to a moving
positive normalizer has vanishing normalized posterior tail mass.  The result
is stated for arbitrary measurable tail sets and makes no allocation,
regularity, or finite-measure claim. -/
theorem tendsto_normalized_tail_integral_zero_of_moving_normalizer_bound
    (mu : Measure X) (density posterior : ℝ → X → ℝ)
    (tail : ℝ → Set X) (normalizer bound : ℝ → ℝ)
    (hposterior : ∀ epsilon x,
      posterior epsilon x = density epsilon x / normalizer epsilon)
    (hdensity_nonneg : ∀ epsilon x, 0 ≤ density epsilon x)
    (hnormalizer_pos : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      0 < normalizer epsilon)
    (htail_bound : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ x in tail epsilon, density epsilon x ∂mu) ≤ bound epsilon)
    (hbound_relative_zero : Tendsto
      (fun epsilon : ℝ => bound epsilon / normalizer epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun epsilon : ℝ =>
      ∫ x in tail epsilon, posterior epsilon x ∂mu)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hratio_nonneg : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ (∫ x in tail epsilon, density epsilon x ∂mu) / normalizer epsilon := by
    filter_upwards [hnormalizer_pos] with epsilon hZ
    exact div_nonneg (integral_nonneg fun x => hdensity_nonneg epsilon x) hZ.le
  have hratio_le : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ x in tail epsilon, density epsilon x ∂mu) / normalizer epsilon ≤
        bound epsilon / normalizer epsilon := by
    filter_upwards [hnormalizer_pos, htail_bound] with epsilon hZ hbound
    exact (div_le_div_iff_of_pos_right hZ).2 hbound
  have hratio_zero : Tendsto (fun epsilon : ℝ =>
      (∫ x in tail epsilon, density epsilon x ∂mu) / normalizer epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply squeeze_zero' hratio_nonneg hratio_le hbound_relative_zero
  apply hratio_zero.congr'
  filter_upwards with epsilon
  simp_rw [hposterior epsilon]
  rw [integral_div]

/-- The exact-ratio form isolates the normalization step when a preceding
analytic argument has already proved the raw-tail/evidence ratio tends to
zero. -/
theorem tendsto_normalized_tail_integral_zero_of_moving_normalizer_ratio
    (mu : Measure X) (density posterior : ℝ → X → ℝ)
    (tail : ℝ → Set X) (normalizer : ℝ → ℝ)
    (hposterior : ∀ epsilon x,
      posterior epsilon x = density epsilon x / normalizer epsilon)
    (hratio_zero : Tendsto (fun epsilon : ℝ =>
      (∫ x in tail epsilon, density epsilon x ∂mu) / normalizer epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun epsilon : ℝ =>
      ∫ x in tail epsilon, posterior epsilon x ∂mu)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply hratio_zero.congr'
  filter_upwards with epsilon
  simp_rw [hposterior epsilon]
  rw [integral_div]

end
end VPSP.P2G2MovingNormalizerTailTransport20260921

#print axioms VPSP.P2G2MovingNormalizerTailTransport20260921.tendsto_normalized_tail_integral_zero_of_moving_normalizer_bound
#print axioms VPSP.P2G2MovingNormalizerTailTransport20260921.tendsto_normalized_tail_integral_zero_of_moving_normalizer_ratio
