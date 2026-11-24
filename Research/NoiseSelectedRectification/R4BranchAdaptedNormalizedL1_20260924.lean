import Mathlib
import Research.NoiseSelectedRectification.R4BranchAdaptedRelativeRawL1_20260924
import Research.NoiseSelectedRectification.R4RelativeL1NormalizationBridge20260923

namespace VPSP.R4BranchAdaptedNormalizedL1_20260924
noncomputable section
open MeasureTheory
open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924
open VPSP.R4BranchAdaptedNearestContactWeightAtom
open VPSP.R4BranchWeightLowerNormalizer20260924
open VPSP.R4BranchSelectedWeightInterface20260924
open VPSP.R4BranchAdaptedRelativeRawL1_20260924
open VPSP.R4RelativeL1NormalizationBridge20260923
open VPSP.R4AllSeparationUniformRatio20260924
open VPSP.R4PositiveSeparationUniformRatio20260924

/-- The raw R4 evidence is relatively close to the selected-contact evidence. -/
theorem rawEvidence_ratio_sub_one_le_theta
    {m n : ℕ} {ρ : ℝ → ℝ} {A α δ L τ M : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hρ : Measurable ρ) (hbound : ∀ x : ℝ, ‖ρ x‖ ≤ M)
    (hholder : ∀ x z : ℝ, |ρ x - ρ z| ≤ A * |x - z| ^ α)
    (hA : 0 < A) (hα : 0 < α) (hδ : 0 ≤ δ) (hρ0 : 0 < ρ 0)
    (hτeq : τ = δ * L) (hτsmall : |τ| ≤ (ρ 0 / (2 * A)) ^ (1 / α)) :
    |(∫ y : ℝ, ρ (δ * y) * h m n L y) /
        (∫ y : ℝ, nearestContactWeight ρ δ L y * h m n L y) - 1| ≤
      2 * A * δ ^ α * max (compactPositiveUniformConstant m n α)
        (largePositiveUniformConstant m n α) / ρ 0 := by
  let θ := 2 * A * δ ^ α * max (compactPositiveUniformConstant m n α)
    (largePositiveUniformConstant m n α) / ρ 0
  have hf := integrable_prior_scaled_mul_h (ρ := ρ) (δ := δ) (L := L) (M := M) hm hn hρ hbound
  have hg := integrable_nearestContactWeight_mul_h (ρ := ρ) (δ := δ) (L := L) hm hn
  have hraw := raw_l1_le_relative_selected_normalizer (ρ := ρ) (A := A) (α := α)
    (δ := δ) (L := L) (τ := τ) (M := M) hm hn hρ hbound hholder hA hα hδ hρ0 hτeq hτsmall
  have href := integral_nearestContactWeight_mul_h_pos_of_holder_radius
    (ρ := ρ) (δ := δ) (L := L) (τ := τ) hm hn hτeq hholder hA hα hρ0 hτsmall hg
  simpa [θ, mul_assoc] using relative_l1_error_normalizer_ratio volume _ _ θ hf hg hraw href

/-- The normalized literal R4 density and selected-contact density have the
stated L1 bound when the explicit relative-error margin is below one. -/
theorem normalized_density_l1_le_selected_theta
    {m n : ℕ} {ρ : ℝ → ℝ} {A α δ L τ M : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hρ : Measurable ρ) (hbound : ∀ x : ℝ, ‖ρ x‖ ≤ M)
    (hholder : ∀ x z : ℝ, |ρ x - ρ z| ≤ A * |x - z| ^ α)
    (hA : 0 < A) (hα : 0 < α) (hδ : 0 ≤ δ) (hρ0 : 0 < ρ 0)
    (hτeq : τ = δ * L) (hτsmall : |τ| ≤ (ρ 0 / (2 * A)) ^ (1 / α))
    (hmargin : 2 * A * δ ^ α * max (compactPositiveUniformConstant m n α)
      (largePositiveUniformConstant m n α) / ρ 0 < 1) :
    (∫ y : ℝ, |(ρ (δ * y) * h m n L y) / (∫ z : ℝ, ρ (δ * z) * h m n L z) -
      (nearestContactWeight ρ δ L y * h m n L y) /
        (∫ z : ℝ, nearestContactWeight ρ δ L z * h m n L z)|) ≤
      2 * (2 * A * δ ^ α * max (compactPositiveUniformConstant m n α)
        (largePositiveUniformConstant m n α) / ρ 0) /
        (1 - (2 * A * δ ^ α * max (compactPositiveUniformConstant m n α)
          (largePositiveUniformConstant m n α) / ρ 0)) := by
  let θ := 2 * A * δ ^ α * max (compactPositiveUniformConstant m n α)
    (largePositiveUniformConstant m n α) / ρ 0
  have hf := integrable_prior_scaled_mul_h (ρ := ρ) (δ := δ) (L := L) (M := M) hm hn hρ hbound
  have hg := integrable_nearestContactWeight_mul_h (ρ := ρ) (δ := δ) (L := L) hm hn
  have hraw := raw_l1_le_relative_selected_normalizer (ρ := ρ) (A := A) (α := α)
    (δ := δ) (L := L) (τ := τ) (M := M) hm hn hρ hbound hholder hA hα hδ hρ0 hτeq hτsmall
  have href := integral_nearestContactWeight_mul_h_pos_of_holder_radius
    (ρ := ρ) (δ := δ) (L := L) (τ := τ) hm hn hτeq hholder hA hα hρ0 hτsmall hg
  have hfloor : ∀ y : ℝ, ρ 0 / 2 ≤ nearestContactWeight ρ δ L y := by
    intro y
    exact nearestContactWeight_floor (ρ := ρ) (δ := δ) (L := L) (τ := τ)
      (c := ρ 0 / 2) (y := y) hτeq (by linarith)
      (rho_half_le_rho_of_holder_radius hholder hA hα hρ0 hτsmall)
  have hnonneg : ∀ y : ℝ, 0 ≤ nearestContactWeight ρ δ L y := fun y =>
    le_trans (by linarith) (hfloor y)
  have hgkernel_nonneg : ∀ y : ℝ, 0 ≤ nearestContactWeight ρ δ L y * h m n L y :=
    fun y => mul_nonneg (hnonneg y) (h_nonneg m n L y)
  simpa [θ, mul_assoc] using relative_l1_error_normalized_density_bound volume _ _ θ hf hg hraw (by simpa [θ] using hmargin) href hgkernel_nonneg

#print axioms rawEvidence_ratio_sub_one_le_theta
#print axioms normalized_density_l1_le_selected_theta
end
end VPSP.R4BranchAdaptedNormalizedL1_20260924
