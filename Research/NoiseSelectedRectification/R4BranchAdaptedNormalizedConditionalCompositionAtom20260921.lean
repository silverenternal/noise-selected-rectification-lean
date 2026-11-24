import Research.NoiseSelectedRectification.R4BranchAdaptedNormalizedConditionalRatioAtom20260919

/-!
# Fixed-scale normalized conditional branch-composition atom

For two disjoint measurable positive-mass branches, conditioning the literal
normalized nearest-contact Gaussian on their union is the mass-weighted sum of
the two branchwise conditional probabilities. This is an exact fixed-scale
Bayes composition identity. It does not supply a moving-scale limit, identify
an NSR-S posterior, or assert a manuscript-level conclusion.
-/

namespace VPSP.R4BranchAdaptedNormalizedConditionalCompositionAtom

noncomputable section

open MeasureTheory Set
open VPSP.R4BranchAdaptedWeightedGaussianProbabilityBridge

/-- Conditional probability through a disjoint two-branch decomposition is
    the branch-mass-weighted composition of the two conditional probabilities. -/
theorem normalized_weightedNearestGaussianEnvelope_conditional_union_compose
    {ρ : ℝ → ℝ} {δ σ l μ M : ℝ} (s t u : Set ℝ)
    (hs : MeasurableSet s) (_ht : MeasurableSet t) (hu : MeasurableSet u)
    (hdisj : Disjoint t u)
    (hσ : 0 < σ) (hμ : 0 < μ)
    (h0lo : μ ≤ ρ 0) (hllo : μ ≤ ρ (δ * l))
    (h0M : ρ 0 ≤ M) (hlM : ρ (δ * l) ≤ M)
    (htpos : 0 < ∫ y in t, normalizedWeightedNearestGaussianEnvelope ρ δ σ l y)
    (hupos : 0 < ∫ y in u, normalizedWeightedNearestGaussianEnvelope ρ δ σ l y) :
    (∫ y in s ∩ (t ∪ u), normalizedWeightedNearestGaussianEnvelope ρ δ σ l y) /
        (∫ y in t ∪ u, normalizedWeightedNearestGaussianEnvelope ρ δ σ l y) =
      ((∫ y in s ∩ t, normalizedWeightedNearestGaussianEnvelope ρ δ σ l y) /
          (∫ y in t, normalizedWeightedNearestGaussianEnvelope ρ δ σ l y)) *
        ((∫ y in t, normalizedWeightedNearestGaussianEnvelope ρ δ σ l y) /
          (∫ y in t ∪ u, normalizedWeightedNearestGaussianEnvelope ρ δ σ l y)) +
      ((∫ y in s ∩ u, normalizedWeightedNearestGaussianEnvelope ρ δ σ l y) /
          (∫ y in u, normalizedWeightedNearestGaussianEnvelope ρ δ σ l y)) *
        ((∫ y in u, normalizedWeightedNearestGaussianEnvelope ρ δ σ l y) /
          (∫ y in t ∪ u, normalizedWeightedNearestGaussianEnvelope ρ δ σ l y)) := by
  let f : ℝ → ℝ := normalizedWeightedNearestGaussianEnvelope ρ δ σ l
  have hprob := normalized_weightedNearestGaussianEnvelope_probability
    hσ hμ h0lo hllo h0M hlM
  have hi : Integrable f volume := hprob.1
  have hst_disj : Disjoint (s ∩ t) (s ∩ u) := by
    refine Set.disjoint_left.2 ?_
    intro x hxt hxu
    exact Set.disjoint_left.1 hdisj hxt.2 hxu.2
  have hnum : (∫ y in s ∩ (t ∪ u), f y) =
      (∫ y in s ∩ t, f y) + (∫ y in s ∩ u, f y) := by
    rw [show s ∩ (t ∪ u) = (s ∩ t) ∪ (s ∩ u) by ext; simp [and_or_left]]
    exact setIntegral_union hst_disj (hs.inter hu) hi.integrableOn hi.integrableOn
  have hden : (∫ y in t ∪ u, f y) =
      (∫ y in t, f y) + (∫ y in u, f y) := by
    exact setIntegral_union hdisj hu hi.integrableOn hi.integrableOn
  have hdenpos : 0 < ∫ y in t ∪ u, f y := by
    rw [hden]
    positivity
  change (∫ y in s ∩ (t ∪ u), f y) / (∫ y in t ∪ u, f y) = _
  rw [hnum, hden]
  field_simp [ne_of_gt htpos, ne_of_gt hupos]
  ring

#print axioms normalized_weightedNearestGaussianEnvelope_conditional_union_compose

end
end VPSP.R4BranchAdaptedNormalizedConditionalCompositionAtom
