import Research.NoiseSelectedRectification.R4BranchAdaptedNearestContactWeightAtom
import Research.NoiseSelectedRectification.R4BranchAdaptedTwoContactGaussianExactMassAtom

/-!
# Fixed-scale mass bounds for a branch-adapted Gaussian envelope

When the two physical contact values of a branch-selected weight lie in
`[0, M]`, the weighted nearest-contact Gaussian has an integrable fixed-scale
majorant.  The displayed bounds use only the two Gaussian contact masses.
They make no normalization, asymptotic, total-variation, or manuscript claim.
-/

namespace VPSP.R4BranchAdaptedWeightedGaussianMassBoundsAtom

noncomputable section

open MeasureTheory
open VPSP.R4BranchAdaptedNearestContactWeightAtom
open VPSP.R4BranchAdaptedCanonicalGeometryAtom
open VPSP.R4BranchAdaptedTwoContactGaussianEnvelopeAtom
open VPSP.R4BranchAdaptedTwoContactGaussianIntegrabilityAtom
open VPSP.R4BranchAdaptedTwoContactGaussianExactMassAtom

/-- The branch-adapted nearest-contact Gaussian density at fixed scale. -/
def weightedNearestGaussianEnvelope (ρ : ℝ → ℝ) (δ σ l y : ℝ) : ℝ :=
  nearestContactWeight ρ δ l y * nearestGaussianEnvelope σ l y

lemma weightedNearestGaussianEnvelope_nonneg {ρ : ℝ → ℝ} {δ σ l y : ℝ}
    (h0 : 0 ≤ ρ 0) (hl : 0 ≤ ρ (δ * l)) :
    0 ≤ weightedNearestGaussianEnvelope ρ δ σ l y := by
  unfold weightedNearestGaussianEnvelope
  apply mul_nonneg
  · by_cases h : |y| ≤ |y - l|
    · rw [nearestContactWeight_eq_zero h]
      exact h0
    · rw [nearestContactWeight_eq_second (lt_of_not_ge h)]
      exact hl
  · unfold nearestGaussianEnvelope gaussianProfile
    exact Real.exp_nonneg _

/-- The pointwise branch-weight majorant is integrable at every positive fixed
Gaussian scale. -/
theorem integrable_weightedNearestGaussianEnvelope {ρ : ℝ → ℝ} {δ σ l M : ℝ}
    (hσ : 0 < σ) (h0 : 0 ≤ ρ 0) (hl : 0 ≤ ρ (δ * l))
    (h0M : ρ 0 ≤ M) (hlM : ρ (δ * l) ≤ M) :
    Integrable (fun y : ℝ => weightedNearestGaussianEnvelope ρ δ σ l y) volume := by
  have hM0 : 0 ≤ M := le_trans h0 h0M
  apply Integrable.mono' ((integrable_twoContactGaussianSum (l := l) hσ).const_mul M)
  · have hleft : Measurable fun y : ℝ => |y| := continuous_abs.measurable
    have hright : Measurable fun y : ℝ => |y - l| :=
      (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
    have hwindow : MeasurableSet {y : ℝ | |y| ≤ |y - l|} :=
      measurableSet_le hleft hright
    have hweight_eq : (fun y : ℝ => nearestContactWeight ρ δ l y) =
        fun y => if |y| ≤ |y - l| then ρ 0 else ρ (δ * l) := by
      funext y
      unfold nearestContactWeight nearestContact
      split_ifs <;> simp
    have hweight : Measurable fun y : ℝ => nearestContactWeight ρ δ l y := by
      rw [hweight_eq]
      exact Measurable.ite hwindow measurable_const measurable_const
    have henv : Measurable fun y : ℝ => nearestGaussianEnvelope σ l y := by
      unfold nearestGaussianEnvelope gaussianProfile twoContactDistance
      fun_prop
    exact (hweight.mul henv).aestronglyMeasurable
  · filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · change nearestContactWeight ρ δ l y * nearestGaussianEnvelope σ l y ≤
        M * (gaussianProfile σ y + gaussianProfile σ (y - l))
      exact weighted_nearestGaussianEnvelope_le_twoContactMajorant h0 hl h0M hlM
    · exact weightedNearestGaussianEnvelope_nonneg h0 hl

/-- The whole-line weighted envelope has an explicit fixed-scale Gaussian mass
bound under the two-contact value cap. -/
theorem integral_weightedNearestGaussianEnvelope_le {ρ : ℝ → ℝ} {δ σ l M : ℝ}
    (hσ : 0 < σ) (h0 : 0 ≤ ρ 0) (hl : 0 ≤ ρ (δ * l))
    (h0M : ρ 0 ≤ M) (hlM : ρ (δ * l) ≤ M) :
    (∫ y : ℝ, weightedNearestGaussianEnvelope ρ δ σ l y) ≤
      M * (2 * Real.sqrt (Real.pi / (1 / (2 * σ ^ 2)))) := by
  have hM0 : 0 ≤ M := le_trans h0 h0M
  have hmajorant : Integrable (fun y : ℝ =>
      M * (gaussianProfile σ y + gaussianProfile σ (y - l))) volume :=
    (integrable_twoContactGaussianSum (l := l) hσ).const_mul M
  calc
    (∫ y : ℝ, weightedNearestGaussianEnvelope ρ δ σ l y) ≤
        ∫ y : ℝ, M * (gaussianProfile σ y + gaussianProfile σ (y - l)) := by
      apply integral_mono (integrable_weightedNearestGaussianEnvelope hσ h0 hl h0M hlM)
        hmajorant
      intro y
      exact weighted_nearestGaussianEnvelope_le_twoContactMajorant h0 hl h0M hlM
    _ = M * (2 * Real.sqrt (Real.pi / (1 / (2 * σ ^ 2)))) := by
      rw [integral_const_mul, integral_twoContactGaussianSum (l := l) hσ]

/-- Every measurable region has an explicit absolute weighted-envelope mass
bound at the same fixed scale. -/
theorem abs_setIntegral_weightedNearestGaussianEnvelope_le {ρ : ℝ → ℝ}
    {δ σ l M : ℝ} (s : Set ℝ) (hσ : 0 < σ)
    (h0 : 0 ≤ ρ 0) (hl : 0 ≤ ρ (δ * l))
    (h0M : ρ 0 ≤ M) (hlM : ρ (δ * l) ≤ M) :
    |∫ y in s, weightedNearestGaussianEnvelope ρ δ σ l y| ≤
      M * (2 * Real.sqrt (Real.pi / (1 / (2 * σ ^ 2)))) := by
  have hnonneg : ∀ y : ℝ, 0 ≤ weightedNearestGaussianEnvelope ρ δ σ l y :=
    fun y => weightedNearestGaussianEnvelope_nonneg h0 hl
  have hset_nonneg : 0 ≤ ∫ y in s, weightedNearestGaussianEnvelope ρ δ σ l y :=
    setIntegral_nonneg_of_ae (ae_of_all volume hnonneg)
  rw [abs_of_nonneg hset_nonneg]
  calc
    (∫ y in s, weightedNearestGaussianEnvelope ρ δ σ l y) ≤
        ∫ y : ℝ, weightedNearestGaussianEnvelope ρ δ σ l y :=
      setIntegral_le_integral (integrable_weightedNearestGaussianEnvelope hσ h0 hl h0M hlM)
        (ae_of_all volume hnonneg)
    _ ≤ M * (2 * Real.sqrt (Real.pi / (1 / (2 * σ ^ 2)))) :=
      integral_weightedNearestGaussianEnvelope_le hσ h0 hl h0M hlM

#print axioms integrable_weightedNearestGaussianEnvelope
#print axioms integral_weightedNearestGaussianEnvelope_le
#print axioms abs_setIntegral_weightedNearestGaussianEnvelope_le

end
end VPSP.R4BranchAdaptedWeightedGaussianMassBoundsAtom
