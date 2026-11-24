import Mathlib
import Research.NoiseSelectedRectification.R4BranchAdaptedRawErrorMomentBridge20260924
import Research.NoiseSelectedRectification.R4BranchAdaptedHolderSelectedContactError20260924
import Research.NoiseSelectedRectification.R4BranchSelectedWeightInterface20260924
import Research.NoiseSelectedRectification.R4BranchWeightLowerNormalizer20260924
import Research.NoiseSelectedRectification.R4AllSeparationWeightedKernelIntegrability20260924
import Research.NoiseSelectedRectification.R4UniformConstantNonneg20260924

namespace VPSP.R4BranchAdaptedRelativeRawL1_20260924
noncomputable section
open MeasureTheory
open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924
open VPSP.R4BranchAdaptedCanonicalGeometryAtom
open VPSP.R4BranchAdaptedTwoRootHLowerBoundAtom20260924
open VPSP.R4BranchAdaptedNearestContactWeightAtom
open VPSP.R4BranchAdaptedHolderSelectedContactError20260924
open VPSP.R4BranchSelectedWeightInterface20260924
open VPSP.R4BranchWeightLowerNormalizer20260924
open VPSP.R4AllSeparationWeightedKernelIntegrability20260924
open VPSP.R4AllSeparationUniformRatio20260924
open VPSP.R4PositiveSeparationUniformRatio20260924
open VPSP.R4BranchAdaptedRawErrorMomentBridge20260924
open VPSP.R4UniformConstantNonneg20260924

/-- A bounded measurable prior times the literal R4 kernel is integrable. -/
theorem integrable_prior_scaled_mul_h {ρ : ℝ → ℝ} {δ L M : ℝ} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hρ : Measurable ρ)
    (hbound : ∀ x : ℝ, ‖ρ x‖ ≤ M) :
    Integrable (fun y : ℝ => ρ (δ * y) * h m n L y) volume := by
  refine (R4BranchAdaptedAlgebraicKernelIntegrability20260924.integrable_h hm hn L).bdd_mul
    ((hρ.comp (measurable_const.mul measurable_id)).aestronglyMeasurable) (c := M) ?_
  filter_upwards with y
  exact hbound (δ * y)

/-- The exact raw branch-error relative to the selected weighted normalizer. -/
theorem raw_l1_le_relative_selected_normalizer
    {m n : ℕ} {ρ : ℝ → ℝ} {A α δ L τ M : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hρ : Measurable ρ) (hbound : ∀ x : ℝ, ‖ρ x‖ ≤ M)
    (hholder : ∀ x z : ℝ, |ρ x - ρ z| ≤ A * |x - z| ^ α)
    (hA : 0 < A) (hα : 0 < α) (hδ : 0 ≤ δ) (hρ0 : 0 < ρ 0)
    (hτeq : τ = δ * L)
    (hτsmall : |τ| ≤ (ρ 0 / (2 * A)) ^ (1 / α)) :
    (∫ y : ℝ, |ρ (δ * y) * h m n L y -
      nearestContactWeight ρ δ L y * h m n L y|) ≤
      (2 * A * δ ^ α *
        max (compactPositiveUniformConstant m n α) (largePositiveUniformConstant m n α) / ρ 0) *
        (∫ y : ℝ, nearestContactWeight ρ δ L y * h m n L y) := by
  let C := max (compactPositiveUniformConstant m n α) (largePositiveUniformConstant m n α)
  have hf := integrable_prior_scaled_mul_h (ρ := ρ) (δ := δ) (L := L) (M := M) hm hn hρ hbound
  have hg := integrable_nearestContactWeight_mul_h (ρ := ρ) (δ := δ) (L := L) hm hn
  have hw := integrable_twoContactDistance_rpow_mul_h_allSeparation (m := m) (n := n) (α := α) (L := L) hm hn hα.le
  have hmoment := integral_twoContactDistance_rpow_mul_h_le_allSeparationUniformConstant_mul_H
    (m := m) (n := n) (α := α) (L := L) hm hn hα.le
  have hraw := integral_rawError_le_contactMoment (ρ := ρ)
    (q := nearestContactWeight ρ δ L) (A := A) (C := C) (δ := δ)
    (hAδ := mul_nonneg hA.le (Real.rpow_nonneg hδ α)) hf hg hw
    (fun y => abs_sub_nearestContactWeight_le_holder_error hholder hδ hα.le) hmoment
  have hlower := rho_half_mul_H_le_integral_nearestContactWeight_mul_h_of_holder_radius
    (ρ := ρ) (δ := δ) (L := L) (τ := τ) hm hn hτeq hholder hA hα hρ0 hτsmall hg
  have htheta : 0 ≤ 2 * A * δ ^ α * C / ρ 0 := by
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA.le) (Real.rpow_nonneg hδ α)) (by simpa [C] using allSeparationUniformConstant_nonneg m n α)
    · exact hρ0.le
  calc
    _ ≤ (A * δ ^ α * C) * H m n L := by simpa [C, mul_assoc] using hraw
    _ = (2 * A * δ ^ α * C / ρ 0) * ((ρ 0 / 2) * H m n L) := by field_simp
    _ ≤ (2 * A * δ ^ α * C / ρ 0) *
        (∫ y : ℝ, nearestContactWeight ρ δ L y * h m n L y) :=
      mul_le_mul_of_nonneg_left hlower htheta
    _ = _ := by simp [C, mul_assoc]

#print axioms integrable_prior_scaled_mul_h
#print axioms raw_l1_le_relative_selected_normalizer
end
end VPSP.R4BranchAdaptedRelativeRawL1_20260924
