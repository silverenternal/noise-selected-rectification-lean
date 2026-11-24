import Mathlib
import Research.NoiseSelectedRectification.R4BranchAdaptedNormalizedL1_20260924

/-!
# Probability-density certificates for the R4 display-(14) densities

This module adds the manuscript's pointwise prior nonnegativity assumption to
the already verified R4 relative-error and lower-normalizer interfaces.  It
proves that both literal normalizers are positive and that both normalized
functions are nonnegative Lebesgue densities of integral one.

These are density certificates only.  They do not identify the resulting
measures with a conventional supremum-over-events total variation distance.
-/

namespace VPSP.R4BranchAdaptedProbabilityDensityCertificates20260924

noncomputable section

open MeasureTheory
open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924
open VPSP.R4BranchAdaptedCanonicalGeometryAtom
open VPSP.R4BranchAdaptedNearestContactWeightAtom
open VPSP.R4BranchAdaptedRelativeRawL1_20260924
open VPSP.R4BranchWeightLowerNormalizer20260924
open VPSP.R4BranchSelectedWeightInterface20260924
open VPSP.R4AllSeparationUniformRatio20260924
open VPSP.R4PositiveSeparationUniformRatio20260924
open VPSP.R4RelativeEvidenceNormalizerAtom20260923

/-- A concrete probability-density certificate on the literal Lebesgue
reference.  This records exactly the three facts used below; it carries no
claim about a supremum-over-events distance. -/
structure LebesgueProbabilityDensityCertificate (p : ℝ → ℝ) : Prop where
  integrable : Integrable p volume
  nonneg : ∀ y : ℝ, 0 ≤ p y
  integral_eq_one : (∫ y : ℝ, p y) = 1

/-- The literal raw R4 kernel is pointwise nonnegative under the manuscript's
global nonnegativity assumption on the prior. -/
theorem rawKernel_nonneg
    {m n : ℕ} {ρ : ℝ → ℝ} {δ L : ℝ}
    (hρnonneg : ∀ x : ℝ, 0 ≤ ρ x) (y : ℝ) :
    0 ≤ ρ (δ * y) * h m n L y :=
  mul_nonneg (hρnonneg (δ * y)) (h_nonneg m n L y)

/-- The literal selected-contact R4 kernel is pointwise nonnegative under the
same global prior premise. -/
theorem selectedKernel_nonneg
    {m n : ℕ} {ρ : ℝ → ℝ} {δ L : ℝ}
    (hρnonneg : ∀ x : ℝ, 0 ≤ ρ x) (y : ℝ) :
    0 ≤ nearestContactWeight ρ δ L y * h m n L y :=
  mul_nonneg (hρnonneg (δ * nearestContact L y)) (h_nonneg m n L y)

/-- The raw evidence is strictly positive under the exact display-(14)
relative-error margin.  The global prior nonnegativity premise is retained
explicitly because this theorem is the probability-density interface. -/
theorem rawNormalizer_pos
    {m n : ℕ} {ρ : ℝ → ℝ} {A α δ L τ M : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hρ : Measurable ρ)
    (hρnonneg : ∀ x : ℝ, 0 ≤ ρ x) (hbound : ∀ x : ℝ, ‖ρ x‖ ≤ M)
    (hholder : ∀ x z : ℝ, |ρ x - ρ z| ≤ A * |x - z| ^ α)
    (hA : 0 < A) (hα : 0 < α) (hδ : 0 ≤ δ) (hρ0 : 0 < ρ 0)
    (hτeq : τ = δ * L)
    (hτsmall : |τ| ≤ (ρ 0 / (2 * A)) ^ (1 / α))
    (hmargin : 2 * A * δ ^ α * max (compactPositiveUniformConstant m n α)
      (largePositiveUniformConstant m n α) / ρ 0 < 1) :
    0 < ∫ y : ℝ, ρ (δ * y) * h m n L y := by
  let θ := 2 * A * δ ^ α * max (compactPositiveUniformConstant m n α)
    (largePositiveUniformConstant m n α) / ρ 0
  have hf := integrable_prior_scaled_mul_h (ρ := ρ) (δ := δ) (L := L)
    (M := M) hm hn hρ hbound
  have hg := integrable_nearestContactWeight_mul_h
    (ρ := ρ) (δ := δ) (L := L) hm hn
  have herror := raw_l1_le_relative_selected_normalizer
    (ρ := ρ) (A := A) (α := α) (δ := δ) (L := L) (τ := τ) (M := M)
    hm hn hρ hbound hholder hA hα hδ hρ0 hτeq hτsmall
  have href := integral_nearestContactWeight_mul_h_pos_of_holder_radius
    (ρ := ρ) (δ := δ) (L := L) (τ := τ)
    hm hn hτeq hholder hA hα hρ0 hτsmall hg
  have _hraw_nonneg : ∀ y : ℝ, 0 ≤ ρ (δ * y) * h m n L y :=
    rawKernel_nonneg hρnonneg
  exact relative_l1_error_actual_evidence_pos volume _ _ θ hf hg
    (by simpa [θ] using herror) (by simpa [θ] using hmargin) href

/-- The selected-contact evidence is strictly positive under the verified
Hölder half-floor hypotheses. -/
theorem selectedNormalizer_pos
    {m n : ℕ} {ρ : ℝ → ℝ} {A α δ L τ : ℝ}
    (hm : 0 < m) (hn : 0 < n)
    (hholder : ∀ x z : ℝ, |ρ x - ρ z| ≤ A * |x - z| ^ α)
    (hA : 0 < A) (hα : 0 < α) (hρ0 : 0 < ρ 0)
    (hτeq : τ = δ * L)
    (hτsmall : |τ| ≤ (ρ 0 / (2 * A)) ^ (1 / α)) :
    0 < ∫ y : ℝ, nearestContactWeight ρ δ L y * h m n L y := by
  exact integral_nearestContactWeight_mul_h_pos_of_holder_radius
    hm hn hτeq hholder hA hα hρ0 hτsmall
    (integrable_nearestContactWeight_mul_h hm hn)

/-- Dividing the raw kernel by its positive evidence preserves pointwise
nonnegativity. -/
theorem normalizedRawDensity_nonneg
    {m n : ℕ} {ρ : ℝ → ℝ} {δ L : ℝ}
    (hρnonneg : ∀ x : ℝ, 0 ≤ ρ x)
    (hZ : 0 < ∫ z : ℝ, ρ (δ * z) * h m n L z) (y : ℝ) :
    0 ≤ (ρ (δ * y) * h m n L y) /
      (∫ z : ℝ, ρ (δ * z) * h m n L z) :=
  div_nonneg (rawKernel_nonneg hρnonneg y) hZ.le

/-- Dividing the selected-contact kernel by its positive evidence preserves
pointwise nonnegativity. -/
theorem normalizedSelectedDensity_nonneg
    {m n : ℕ} {ρ : ℝ → ℝ} {δ L : ℝ}
    (hρnonneg : ∀ x : ℝ, 0 ≤ ρ x)
    (hZ : 0 < ∫ z : ℝ, nearestContactWeight ρ δ L z * h m n L z)
    (y : ℝ) :
    0 ≤ (nearestContactWeight ρ δ L y * h m n L y) /
      (∫ z : ℝ, nearestContactWeight ρ δ L z * h m n L z) :=
  div_nonneg (selectedKernel_nonneg hρnonneg y) hZ.le

/-- The normalized raw R4 density has Lebesgue integral one. -/
theorem integral_normalizedRawDensity_eq_one
    {m n : ℕ} {ρ : ℝ → ℝ} {δ L : ℝ}
    (hZ : 0 < ∫ z : ℝ, ρ (δ * z) * h m n L z) :
    (∫ y : ℝ, (ρ (δ * y) * h m n L y) /
      (∫ z : ℝ, ρ (δ * z) * h m n L z)) = 1 := by
  rw [integral_div, div_self (ne_of_gt hZ)]

/-- The normalized selected-contact R4 density has Lebesgue integral one. -/
theorem integral_normalizedSelectedDensity_eq_one
    {m n : ℕ} {ρ : ℝ → ℝ} {δ L : ℝ}
    (hZ : 0 < ∫ z : ℝ, nearestContactWeight ρ δ L z * h m n L z) :
    (∫ y : ℝ, (nearestContactWeight ρ δ L y * h m n L y) /
      (∫ z : ℝ, nearestContactWeight ρ δ L z * h m n L z)) = 1 := by
  rw [integral_div, div_self (ne_of_gt hZ)]

/-- Under the exact display-(14) hypotheses, including the manuscript's
global prior nonnegativity premise, the normalized raw expression is a
Lebesgue probability density. -/
theorem rawProbabilityDensityCertificate
    {m n : ℕ} {ρ : ℝ → ℝ} {A α δ L τ M : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hρ : Measurable ρ)
    (hρnonneg : ∀ x : ℝ, 0 ≤ ρ x) (hbound : ∀ x : ℝ, ‖ρ x‖ ≤ M)
    (hholder : ∀ x z : ℝ, |ρ x - ρ z| ≤ A * |x - z| ^ α)
    (hA : 0 < A) (hα : 0 < α) (hδ : 0 ≤ δ) (hρ0 : 0 < ρ 0)
    (hτeq : τ = δ * L)
    (hτsmall : |τ| ≤ (ρ 0 / (2 * A)) ^ (1 / α))
    (hmargin : 2 * A * δ ^ α * max (compactPositiveUniformConstant m n α)
      (largePositiveUniformConstant m n α) / ρ 0 < 1) :
    LebesgueProbabilityDensityCertificate
      (fun y : ℝ => (ρ (δ * y) * h m n L y) /
        (∫ z : ℝ, ρ (δ * z) * h m n L z)) := by
  have hZ := rawNormalizer_pos hm hn hρ hρnonneg hbound hholder hA hα hδ
    hρ0 hτeq hτsmall hmargin
  refine ⟨?_, normalizedRawDensity_nonneg hρnonneg hZ,
    integral_normalizedRawDensity_eq_one hZ⟩
  exact (integrable_prior_scaled_mul_h hm hn hρ hbound).div_const _

/-- Under the same manuscript assumptions, the normalized selected-contact
expression is a Lebesgue probability density. -/
theorem selectedProbabilityDensityCertificate
    {m n : ℕ} {ρ : ℝ → ℝ} {A α δ L τ : ℝ}
    (hm : 0 < m) (hn : 0 < n)
    (hρnonneg : ∀ x : ℝ, 0 ≤ ρ x)
    (hholder : ∀ x z : ℝ, |ρ x - ρ z| ≤ A * |x - z| ^ α)
    (hA : 0 < A) (hα : 0 < α) (hρ0 : 0 < ρ 0)
    (hτeq : τ = δ * L)
    (hτsmall : |τ| ≤ (ρ 0 / (2 * A)) ^ (1 / α)) :
    LebesgueProbabilityDensityCertificate
      (fun y : ℝ => (nearestContactWeight ρ δ L y * h m n L y) /
        (∫ z : ℝ, nearestContactWeight ρ δ L z * h m n L z)) := by
  have hZ := selectedNormalizer_pos hm hn hholder hA hα hρ0 hτeq hτsmall
  refine ⟨?_, normalizedSelectedDensity_nonneg hρnonneg hZ,
    integral_normalizedSelectedDensity_eq_one hZ⟩
  exact (integrable_nearestContactWeight_mul_h hm hn).div_const _

#print axioms rawKernel_nonneg
#print axioms selectedKernel_nonneg
#print axioms rawNormalizer_pos
#print axioms selectedNormalizer_pos
#print axioms normalizedRawDensity_nonneg
#print axioms normalizedSelectedDensity_nonneg
#print axioms integral_normalizedRawDensity_eq_one
#print axioms integral_normalizedSelectedDensity_eq_one
#print axioms rawProbabilityDensityCertificate
#print axioms selectedProbabilityDensityCertificate

end

end VPSP.R4BranchAdaptedProbabilityDensityCertificates20260924
