import Research.NoiseSelectedRectification.R4BranchAdaptedNormalizedWindowProbabilityAtom20260919

/-!
# Fixed-scale normalized branch-window partition atom

The normalized branch-adapted Gaussian assigns complementary measurable
windows masses which add exactly to one, and assigns disjoint measurable
windows by finite additive composition.  This is a fixed-scale measure
identity; no moving-scale or NSR-S conclusion is asserted.
-/

namespace VPSP.R4BranchAdaptedNormalizedPartitionAtom

noncomputable section

open MeasureTheory Set
open VPSP.R4BranchAdaptedWeightedGaussianProbabilityBridge

/-- Normalized masses of two disjoint measurable windows add under union. -/
theorem normalized_weightedNearestGaussianEnvelope_setIntegral_union_add
    {ρ : ℝ → ℝ} {δ σ l μ M : ℝ} {s t : Set ℝ}
    (_hs : MeasurableSet s) (ht : MeasurableSet t) (hdisj : Disjoint s t)
    (hσ : 0 < σ) (hμ : 0 < μ)
    (h0lo : μ ≤ ρ 0) (hllo : μ ≤ ρ (δ * l))
    (h0M : ρ 0 ≤ M) (hlM : ρ (δ * l) ≤ M) :
    (∫ y in s ∪ t, normalizedWeightedNearestGaussianEnvelope ρ δ σ l y) =
      (∫ y in s, normalizedWeightedNearestGaussianEnvelope ρ δ σ l y) +
        (∫ y in t, normalizedWeightedNearestGaussianEnvelope ρ δ σ l y) := by
  have h0 : 0 ≤ ρ 0 := le_trans hμ.le h0lo
  have hl : 0 ≤ ρ (δ * l) := le_trans hμ.le hllo
  have hprob := normalized_weightedNearestGaussianEnvelope_probability
    hσ hμ h0lo hllo h0M hlM
  have hi : Integrable
      (normalizedWeightedNearestGaussianEnvelope ρ δ σ l) volume := hprob.1
  exact setIntegral_union hdisj ht hi.integrableOn hi.integrableOn

/-- Every measurable window and its complement form a normalized probability
    partition. -/
theorem normalized_weightedNearestGaussianEnvelope_setIntegral_compl_add
    {ρ : ℝ → ℝ} {δ σ l μ M : ℝ} {s : Set ℝ}
    (hs : MeasurableSet s)
    (hσ : 0 < σ) (hμ : 0 < μ)
    (h0lo : μ ≤ ρ 0) (hllo : μ ≤ ρ (δ * l))
    (h0M : ρ 0 ≤ M) (hlM : ρ (δ * l) ≤ M) :
    (∫ y in s, normalizedWeightedNearestGaussianEnvelope ρ δ σ l y) +
        (∫ y in sᶜ, normalizedWeightedNearestGaussianEnvelope ρ δ σ l y) = 1 := by
  have h0 : 0 ≤ ρ 0 := le_trans hμ.le h0lo
  have hl : 0 ≤ ρ (δ * l) := le_trans hμ.le hllo
  have hprob := normalized_weightedNearestGaussianEnvelope_probability
    hσ hμ h0lo hllo h0M hlM
  have hi : Integrable
      (normalizedWeightedNearestGaussianEnvelope ρ δ σ l) volume := hprob.1
  have hsplit := setIntegral_union (f := normalizedWeightedNearestGaussianEnvelope ρ δ σ l)
    (μ := volume) (s := s) (t := sᶜ)
    (Set.disjoint_left.2 (by
      intro y hys hyc
      exact hyc hys)) hs.compl hi.integrableOn hi.integrableOn
  have huniv : s ∪ sᶜ = (Set.univ : Set ℝ) := by
    exact union_compl_self s
  rw [huniv, setIntegral_univ] at hsplit
  rw [hprob.2] at hsplit
  exact hsplit.symm

#print axioms normalized_weightedNearestGaussianEnvelope_setIntegral_union_add
#print axioms normalized_weightedNearestGaussianEnvelope_setIntegral_compl_add

end
end VPSP.R4BranchAdaptedNormalizedPartitionAtom
