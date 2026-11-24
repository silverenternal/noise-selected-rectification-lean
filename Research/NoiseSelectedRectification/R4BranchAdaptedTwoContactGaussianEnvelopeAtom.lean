import Mathlib
import Research.NoiseSelectedRectification.R4BranchAdaptedCanonicalGeometryAtom

/-!
# Two-contact Gaussian envelope atom

The literal nearest-contact Gaussian envelope dominates each of the two
single-contact Gaussian profiles and is bounded above by their sum.  This is a
pointwise estimate only; no integral, Holder bound, normalization, limiting
law, or manuscript claim is made here.
-/

namespace VPSP.R4BranchAdaptedTwoContactGaussianEnvelopeAtom

noncomputable section

open VPSP.R4BranchAdaptedCanonicalGeometryAtom

/-- Gaussian profile at displacement `u`, with a positive scale parameter. -/
def gaussianProfile (σ u : ℝ) : ℝ := Real.exp (-u ^ 2 / (2 * σ ^ 2))

/-- The literal Gaussian profile at the nearer of contacts `0` and `l`. -/
def nearestGaussianEnvelope (σ l y : ℝ) : ℝ :=
  gaussianProfile σ (twoContactDistance l y)

lemma twoContactDistance_nonneg (l y : ℝ) : 0 ≤ twoContactDistance l y := by
  exact le_min (abs_nonneg y) (abs_nonneg (y - l))

lemma twoContactDistance_le_left (l y : ℝ) : twoContactDistance l y ≤ |y| := by
  exact min_le_left _ _

lemma twoContactDistance_le_right (l y : ℝ) : twoContactDistance l y ≤ |y - l| := by
  exact min_le_right _ _

lemma gaussianProfile_le_of_sq_le {σ u v : ℝ} (hσ : 0 < σ)
    (h : u ^ 2 ≤ v ^ 2) : gaussianProfile σ v ≤ gaussianProfile σ u := by
  unfold gaussianProfile
  apply Real.exp_le_exp.mpr
  have hσsq : 0 < 2 * σ ^ 2 := by positivity
  apply (div_le_div_iff_of_pos_right hσsq).mpr
  linarith

/-- The nearest-contact envelope dominates the zero-contact profile. -/
theorem gaussianProfile_left_le_nearestGaussianEnvelope {σ l y : ℝ} (hσ : 0 < σ) :
    gaussianProfile σ y ≤ nearestGaussianEnvelope σ l y := by
  apply gaussianProfile_le_of_sq_le hσ
  have hnonneg := twoContactDistance_nonneg l y
  have hle := twoContactDistance_le_left l y
  have hsquare : twoContactDistance l y ^ 2 ≤ |y| ^ 2 :=
    (sq_le_sq₀ hnonneg (abs_nonneg y)).mpr hle
  simpa only [sq_abs] using hsquare

/-- The nearest-contact envelope dominates the `l`-contact profile. -/
theorem gaussianProfile_right_le_nearestGaussianEnvelope {σ l y : ℝ} (hσ : 0 < σ) :
    gaussianProfile σ (y - l) ≤ nearestGaussianEnvelope σ l y := by
  apply gaussianProfile_le_of_sq_le hσ
  have hnonneg := twoContactDistance_nonneg l y
  have hle := twoContactDistance_le_right l y
  have hsquare : twoContactDistance l y ^ 2 ≤ |y - l| ^ 2 :=
    (sq_le_sq₀ hnonneg (abs_nonneg (y - l))).mpr hle
  simpa only [sq_abs] using hsquare

/-- The nearest-contact envelope is exactly one of the two profiles. -/
theorem nearestGaussianEnvelope_eq_left_or_right (σ l y : ℝ) :
    nearestGaussianEnvelope σ l y = gaussianProfile σ y ∨
      nearestGaussianEnvelope σ l y = gaussianProfile σ (y - l) := by
  unfold nearestGaussianEnvelope twoContactDistance
  by_cases h : |y| ≤ |y - l|
  · left
    rw [min_eq_left h]
    unfold gaussianProfile
    rw [sq_abs]
  · right
    have h' : |y - l| ≤ |y| := le_of_lt (lt_of_not_ge h)
    rw [min_eq_right h']
    unfold gaussianProfile
    rw [sq_abs]

/-- A two-contact sum is a pointwise upper envelope for the nearest profile. -/
theorem nearestGaussianEnvelope_le_twoContactSum (σ l y : ℝ) :
    nearestGaussianEnvelope σ l y ≤ gaussianProfile σ y + gaussianProfile σ (y - l) := by
  rcases nearestGaussianEnvelope_eq_left_or_right σ l y with h | h
  · rw [h]
    exact le_add_of_nonneg_right (Real.exp_nonneg _)
  · rw [h]
    exact le_add_of_nonneg_left (Real.exp_nonneg _)

/-- The two-contact sum is at most twice the nearest-contact envelope. -/
theorem twoContactSum_le_two_mul_nearestGaussianEnvelope {σ l y : ℝ} (hσ : 0 < σ) :
    gaussianProfile σ y + gaussianProfile σ (y - l) ≤ 2 * nearestGaussianEnvelope σ l y := by
  nlinarith [gaussianProfile_left_le_nearestGaussianEnvelope hσ (l := l) (y := y),
    gaussianProfile_right_le_nearestGaussianEnvelope hσ (l := l) (y := y)]

#print axioms gaussianProfile_left_le_nearestGaussianEnvelope
#print axioms gaussianProfile_right_le_nearestGaussianEnvelope
#print axioms nearestGaussianEnvelope_eq_left_or_right
#print axioms nearestGaussianEnvelope_le_twoContactSum
#print axioms twoContactSum_le_two_mul_nearestGaussianEnvelope

end
end VPSP.R4BranchAdaptedTwoContactGaussianEnvelopeAtom
