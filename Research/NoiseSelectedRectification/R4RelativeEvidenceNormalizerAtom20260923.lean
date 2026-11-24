import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Relative `L¹` evidence normalization atom for the R4 route

This is the normalization step in the moving-parameter R4 argument.  A
relative `L¹` comparison with a positive reference evidence gives a lower
bound, and hence strict positivity, for the *actual* evidence.  It is an
algebraic/integral bridge only: it does not prove the required kernel-moment
bound or a total-variation limit.
-/

namespace VPSP.R4RelativeEvidenceNormalizerAtom20260923

noncomputable section

open MeasureTheory

/-- A relative `L¹` error bound controls the actual evidence from below.

The two densities need not be nonnegative for this inequality.  Applications
to R4 use the nonnegative physical and canonical kernels afterwards. -/
theorem relative_l1_error_gives_actual_evidence_lower
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f g : X → ℝ) (θ : ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (herror : ∫ x, |f x - g x| ∂μ ≤ θ * ∫ x, g x ∂μ) :
    (1 - θ) * (∫ x, g x ∂μ) ≤ ∫ x, f x ∂μ := by
  have herror' : ∫ x, |g x - f x| ∂μ ≤ θ * ∫ x, g x ∂μ := by
    simpa [abs_sub_comm] using herror
  have hnorm : |∫ x, g x - f x ∂μ| ≤ ∫ x, |g x - f x| ∂μ := by
    exact norm_integral_le_integral_norm (g - f)
  calc
    (1 - θ) * (∫ x, g x ∂μ) =
        (∫ x, g x ∂μ) - θ * (∫ x, g x ∂μ) := by ring
    _ ≤ (∫ x, g x ∂μ) - ∫ x, |g x - f x| ∂μ := by
      exact sub_le_sub_left herror' _
    _ ≤ (∫ x, g x ∂μ) - |∫ x, g x - f x ∂μ| := by
      exact sub_le_sub_left hnorm _
    _ ≤ (∫ x, g x ∂μ) - ∫ x, g x - f x ∂μ := by
      exact sub_le_sub_left (le_abs_self _) _
    _ = ∫ x, f x ∂μ := by
      rw [integral_sub hg hf]
      ring

/-- If the reference evidence and relative-error margin are positive, the
actual evidence is positive.  This is the normalizer floor needed before
dividing an R4 physical density by its own evidence. -/
theorem relative_l1_error_actual_evidence_pos
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f g : X → ℝ) (θ : ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (herror : ∫ x, |f x - g x| ∂μ ≤ θ * ∫ x, g x ∂μ)
    (hθ : θ < 1) (hreference : 0 < ∫ x, g x ∂μ) :
    0 < ∫ x, f x ∂μ := by
  have hlower := relative_l1_error_gives_actual_evidence_lower μ f g θ hf hg herror
  exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hθ) hreference) hlower

#print axioms relative_l1_error_gives_actual_evidence_lower
#print axioms relative_l1_error_actual_evidence_pos

end
end VPSP.R4RelativeEvidenceNormalizerAtom20260923
