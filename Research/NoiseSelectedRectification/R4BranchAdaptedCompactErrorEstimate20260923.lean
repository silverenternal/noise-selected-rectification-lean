import Research.NoiseSelectedRectification.R4BranchAdaptedCompactUniformRelativeFirstMoment20260923
import Research.NoiseSelectedRectification.R4RelativeL1NormalizationBridge20260923
import Research.NoiseSelectedRectification.R4BranchAdaptedWeightedGaussianProbabilityBridge

/-!
# Concrete compact-regime R4 normalized error estimate

This file connects the literal branch-adapted nearest-contact Gaussian
reference density to the R4 normalized `L¹` quotient machinery.  On a compact
rescaled-separation range, a pointwise physical-kernel error bounded by
`ε (1 + |y|)` times the literal envelope yields the explicit normalized error
bound `2 ε (1+B) / (1-ε(1+B))`, where `B` is the already proved compact
relative first-moment constant.  The pointwise physical error remains an
explicit hypothesis; this theorem does not identify it from an NSR posterior.
-/

namespace VPSP.R4BranchAdaptedCompactErrorEstimate20260923

noncomputable section

open MeasureTheory
open VPSP.R4BranchAdaptedCanonicalGeometryAtom
open VPSP.R4BranchAdaptedNearestContactWeightAtom
open VPSP.R4BranchAdaptedTwoContactGaussianEnvelopeAtom
open VPSP.R4BranchAdaptedTwoContactGaussianIntegrabilityAtom
open VPSP.R4BranchAdaptedWeightedGaussianMassBoundsAtom
open VPSP.R4BranchAdaptedWeightedGaussianLowerMassAtom
open VPSP.R4BranchAdaptedWeightedGaussianFirstMomentAtom20260923
open VPSP.R4BranchAdaptedCompactUniformRelativeFirstMoment20260923
open VPSP.R4BranchAdaptedWeightedGaussianProbabilityBridge
open VPSP.R4RelativeL1NormalizationBridge20260923

/-- A literal compact R4 error estimate.  The output compares the normalized
physical candidate `f` with the actual normalized branch-adapted envelope.
The rate is explicit once the pointwise weighted error coefficient `ε` is
available. -/
theorem exists_compact_normalized_error_bound
    {ρ f : ℝ → ℝ} {δ σ μ M L ε : ℝ}
    (hσ : 0 < σ) (hμ : 0 < μ) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (h0lo : μ ≤ ρ 0) (hLlo : μ ≤ ρ (δ * L))
    (h0M : ρ 0 ≤ M) (hLM : ρ (δ * L) ≤ M)
    (hf : Integrable f volume) (hε : 0 ≤ ε)
    (hpoint : ∀ y : ℝ, |f y - weightedNearestGaussianEnvelope ρ δ σ L y| ≤
      ε * ((1 + |y|) * weightedNearestGaussianEnvelope ρ δ σ L y)) :
    ∃ B : ℝ, 0 ≤ B ∧ (ε * (1 + B) < 1 →
      (∫ y : ℝ, |f y / (∫ z : ℝ, f z) -
        normalizedWeightedNearestGaussianEnvelope ρ δ σ L y|) ≤
        2 * (ε * (1 + B)) / (1 - ε * (1 + B))) := by
  obtain ⟨B, hB, hBmoment⟩ :=
    exists_compact_uniform_relative_firstMoment (ρ := ρ) (δ := δ)
      (σ := σ) (μ := μ) (M := M) (L := L) hσ hμ hM hL
  refine ⟨B, hB, ?_⟩
  intro hmargin
  let g : ℝ → ℝ := weightedNearestGaussianEnvelope ρ δ σ L
  have h0 : 0 ≤ ρ 0 := hμ.le.trans h0lo
  have hL' : 0 ≤ ρ (δ * L) := hμ.le.trans hLlo
  have hg : Integrable g volume :=
    integrable_weightedNearestGaussianEnvelope hσ h0 hL' h0M hLM
  have hone : Integrable (fun y : ℝ => (1 + |y|) * g y) volume := by
    exact integrable_one_add_abs_mul_weightedNearestGaussianEnvelope hσ h0 hL' h0M hLM
  have he : Integrable (fun y : ℝ => ε * ((1 + |y|) * g y)) volume :=
    hone.const_mul ε
  have hrelative :
      (∫ y : ℝ, ε * ((1 + |y|) * g y)) ≤
        (ε * (1 + B)) * ∫ y : ℝ, g y := by
    rw [integral_const_mul]
    let Z : ℝ := ∫ y : ℝ, g y
    let A : ℝ := ∫ y : ℝ, |y| * g y
    have hfirst' : A ≤ B * Z := by
      simpa [A, Z, g] using hBmoment L (by rw [abs_of_nonneg hL]) h0lo hLlo h0M hLM
    have habs : Integrable (fun y : ℝ => |y| * g y) volume := by
      simpa [g] using
        (integrable_abs_mul_weightedNearestGaussianEnvelope hσ h0 hL' h0M hLM)
    have hsplit : (∫ y : ℝ, (1 + |y|) * g y) = Z + A := by
      calc
        (∫ y : ℝ, (1 + |y|) * g y) = ∫ y : ℝ, (g y + |y| * g y) := by
          apply integral_congr_ae
          filter_upwards with y
          ring
        _ = Z + A := by simp only [Z, A, integral_add hg habs]
    rw [hsplit]
    calc
      ε * (Z + A) ≤ ε * (Z + B * Z) := by gcongr
      _ = (ε * (1 + B)) * Z := by ring
  have hreference : 0 < ∫ y : ℝ, g y :=
    lt_of_lt_of_le (mul_pos hμ (by positivity))
      (integral_weightedNearestGaussianEnvelope_lower hσ hμ h0lo hLlo h0M hLM)
  have hgnonneg : ∀ y : ℝ, 0 ≤ g y :=
    fun y => weightedNearestGaussianEnvelope_nonneg h0 hL'
  have hbound := weighted_envelope_gives_normalized_density_bound volume f g
    (fun y => ε * ((1 + |y|) * g y)) (ε * (1 + B)) hf hg he
    (by simpa [g] using hpoint) hrelative hmargin hreference hgnonneg
  simpa [normalizedWeightedNearestGaussianEnvelope, g] using hbound

#print axioms exists_compact_normalized_error_bound

end
end VPSP.R4BranchAdaptedCompactErrorEstimate20260923
