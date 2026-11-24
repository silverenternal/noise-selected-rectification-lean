import Research.NoiseSelectedRectification.R4BranchAdaptedNormalizedConditionalCompositionAtom20260921

/-!
# Fixed-scale conditional branch partition atom

For a positive-mass measurable conditioning window, a measurable event and its
relative complement split the conditional mass of the literal normalized
nearest-contact Gaussian exactly. This supplies the local good/bad branch
bookkeeping used by the coalescing comparison, without asserting a
moving-scale limit or an NSR-S conclusion.
-/

namespace VPSP.R4BranchAdaptedNormalizedConditionalPartitionAtom

noncomputable section

open MeasureTheory Set
open VPSP.R4BranchAdaptedWeightedGaussianProbabilityBridge

/-- Inside a positive-mass conditioning window, an event and its relative
    complement have conditional probabilities summing to one. -/
theorem normalized_weightedNearestGaussianEnvelope_conditional_partition_add
    {ρ : ℝ → ℝ} {δ σ l μ M : ℝ} (s t : Set ℝ)
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hσ : 0 < σ) (hμ : 0 < μ)
    (h0lo : μ ≤ ρ 0) (hllo : μ ≤ ρ (δ * l))
    (h0M : ρ 0 ≤ M) (hlM : ρ (δ * l) ≤ M)
    (htpos : 0 < ∫ y in t, normalizedWeightedNearestGaussianEnvelope ρ δ σ l y) :
    (∫ y in s ∩ t, normalizedWeightedNearestGaussianEnvelope ρ δ σ l y) /
        (∫ y in t, normalizedWeightedNearestGaussianEnvelope ρ δ σ l y) +
      (∫ y in t \ s, normalizedWeightedNearestGaussianEnvelope ρ δ σ l y) /
        (∫ y in t, normalizedWeightedNearestGaussianEnvelope ρ δ σ l y) = 1 := by
  let f : ℝ → ℝ := normalizedWeightedNearestGaussianEnvelope ρ δ σ l
  have hprob := normalized_weightedNearestGaussianEnvelope_probability
    hσ hμ h0lo hllo h0M hlM
  have hi : Integrable f volume := hprob.1
  have hdisj : Disjoint (s ∩ t) (t \ s) := by
    refine Set.disjoint_left.2 ?_
    intro y hst hts
    exact hts.2 hst.1
  have hcover : (s ∩ t) ∪ (t \ s) = t := by
    ext y
    constructor
    · intro hy
      rcases hy with hy | hy
      · exact hy.2
      · exact hy.1
    · intro hty
      by_cases hsy : y ∈ s
      · exact Or.inl ⟨hsy, hty⟩
      · exact Or.inr ⟨hty, hsy⟩
  have hsplit : (∫ y in s ∩ t, f y) + (∫ y in t \ s, f y) = ∫ y in t, f y := by
    calc
      (∫ y in s ∩ t, f y) + (∫ y in t \ s, f y) =
          ∫ y in (s ∩ t) ∪ (t \ s), f y :=
        (setIntegral_union hdisj (ht.diff hs) hi.integrableOn hi.integrableOn).symm
      _ = ∫ y in t, f y := by rw [hcover]
  change (∫ y in s ∩ t, f y) / (∫ y in t, f y) +
      (∫ y in t \ s, f y) / (∫ y in t, f y) = 1
  rw [← add_div]
  rw [hsplit]
  exact div_self (ne_of_gt htpos)

#print axioms normalized_weightedNearestGaussianEnvelope_conditional_partition_add

end
end VPSP.R4BranchAdaptedNormalizedConditionalPartitionAtom
