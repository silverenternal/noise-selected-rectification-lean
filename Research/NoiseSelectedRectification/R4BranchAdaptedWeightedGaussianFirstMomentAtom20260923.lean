import Research.NoiseSelectedRectification.R4BranchAdaptedWeightedGaussianMassBoundsAtom

/-!
# First moment of the literal branch-adapted Gaussian envelope

The R4 branch-adapted kernel already has a two-contact Gaussian majorant.
This atom proves a genuine, unconditional consequence of that *literal*
majorant: at every fixed positive scale its first absolute coordinate moment
is finite, under the same two contact-value cap.  It does not provide the
parameter-uniform relative moment estimate needed for the moving R4 quotient.
-/

namespace VPSP.R4BranchAdaptedWeightedGaussianFirstMomentAtom20260923

noncomputable section

open MeasureTheory
open VPSP.R4BranchAdaptedCanonicalGeometryAtom
open VPSP.R4BranchAdaptedNearestContactWeightAtom
open VPSP.R4BranchAdaptedTwoContactGaussianEnvelopeAtom
open VPSP.R4BranchAdaptedTwoContactGaussianIntegrabilityAtom
open VPSP.R4BranchAdaptedWeightedGaussianMassBoundsAtom

/-- The absolute first moment of one literal Gaussian profile is integrable. -/
theorem integrable_abs_mul_gaussianProfile {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun y : ℝ => |y| * gaussianProfile σ y) volume := by
  have hbase : Integrable (fun y : ℝ =>
      y * Real.exp (-(1 / (2 * σ ^ 2)) * y ^ 2)) volume :=
    integrable_mul_exp_neg_mul_sq (by positivity)
  have hnorm := hbase.norm
  convert hnorm using 1
  funext y
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
  unfold gaussianProfile
  congr 2
  field_simp

/-- Translation preserves the absolute first moment around the translated
contact. -/
theorem integrable_abs_sub_mul_gaussianProfile_sub {σ l : ℝ} (hσ : 0 < σ) :
    Integrable (fun y : ℝ => |y - l| * gaussianProfile σ (y - l)) volume := by
  exact (integrable_abs_mul_gaussianProfile hσ).comp_sub_right l

/-- The coordinate first moment of a translated Gaussian profile is finite. -/
theorem integrable_abs_mul_gaussianProfile_sub {σ l : ℝ} (hσ : 0 < σ) :
    Integrable (fun y : ℝ => |y| * gaussianProfile σ (y - l)) volume := by
  have hnear := integrable_abs_sub_mul_gaussianProfile_sub (l := l) hσ
  have hplain := (integrable_gaussianProfile_sub (l := l) hσ).const_mul |l|
  apply Integrable.mono' (hnear.add hplain)
  · apply Continuous.aestronglyMeasurable
    unfold gaussianProfile
    fun_prop
  · filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · calc
        |y| * gaussianProfile σ (y - l) ≤
            (|y - l| + |l|) * gaussianProfile σ (y - l) := by
              apply mul_le_mul_of_nonneg_right
                (show |y| ≤ |y - l| + |l| by
                  calc
                    |y| = |(y - l) + l| := by congr 1; ring
                    _ ≤ |y - l| + |l| := abs_add_le (y - l) l)
                (by unfold gaussianProfile; positivity)
        _ = |y - l| * gaussianProfile σ (y - l) +
            |l| * gaussianProfile σ (y - l) := by ring
    · exact mul_nonneg (abs_nonneg _) (by unfold gaussianProfile; positivity)

private theorem measurable_weightedNearestGaussianEnvelope
    (ρ : ℝ → ℝ) (δ σ l : ℝ) :
    Measurable (fun y : ℝ => weightedNearestGaussianEnvelope ρ δ σ l y) := by
  have hleft : Measurable fun y : ℝ => |y| := continuous_abs.measurable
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
  exact hweight.mul henv

/-- Under the literal two-contact value cap, the branch-adapted Gaussian
kernel has a finite first absolute coordinate moment at every fixed positive
scale. -/
theorem integrable_abs_mul_weightedNearestGaussianEnvelope
    {ρ : ℝ → ℝ} {δ σ l M : ℝ}
    (hσ : 0 < σ) (h0 : 0 ≤ ρ 0) (hl : 0 ≤ ρ (δ * l))
    (h0M : ρ 0 ≤ M) (hlM : ρ (δ * l) ≤ M) :
    Integrable (fun y : ℝ => |y| * weightedNearestGaussianEnvelope ρ δ σ l y) volume := by
  have hM0 : 0 ≤ M := le_trans h0 h0M
  have hmajorant : Integrable (fun y : ℝ =>
      M * (|y| * gaussianProfile σ y + |y| * gaussianProfile σ (y - l))) volume :=
    ((integrable_abs_mul_gaussianProfile hσ).add
      (integrable_abs_mul_gaussianProfile_sub (l := l) hσ)).const_mul M
  apply Integrable.mono' hmajorant
  · exact (continuous_abs.measurable.mul
      (measurable_weightedNearestGaussianEnvelope ρ δ σ l)).aestronglyMeasurable
  · filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · calc
        |y| * weightedNearestGaussianEnvelope ρ δ σ l y ≤
            |y| * (M * (gaussianProfile σ y + gaussianProfile σ (y - l))) := by
              exact mul_le_mul_of_nonneg_left
                (by
                  change nearestContactWeight ρ δ l y * nearestGaussianEnvelope σ l y ≤
                    M * (gaussianProfile σ y + gaussianProfile σ (y - l))
                  exact weighted_nearestGaussianEnvelope_le_twoContactMajorant h0 hl h0M hlM)
                (abs_nonneg _)
        _ = M * (|y| * gaussianProfile σ y + |y| * gaussianProfile σ (y - l)) := by ring
    · exact mul_nonneg (abs_nonneg _)
        (weightedNearestGaussianEnvelope_nonneg h0 hl)

/-- The preceding integrability result supplies a finite literal first
moment; it is deliberately a fixed-parameter statement. -/
theorem hasFiniteIntegral_abs_mul_weightedNearestGaussianEnvelope
    {ρ : ℝ → ℝ} {δ σ l M : ℝ}
    (hσ : 0 < σ) (h0 : 0 ≤ ρ 0) (hl : 0 ≤ ρ (δ * l))
    (h0M : ρ 0 ≤ M) (hlM : ρ (δ * l) ≤ M) :
    HasFiniteIntegral (fun y : ℝ => |y| * weightedNearestGaussianEnvelope ρ δ σ l y) volume :=
  (integrable_abs_mul_weightedNearestGaussianEnvelope hσ h0 hl h0M hlM).hasFiniteIntegral

/-- Thus the literal branch-adapted kernel has the fixed-scale weighted
envelope `1 + |y|` in `L¹`.  This is a global fixed-parameter moment conclusion from the present
two-contact Gaussian definitions alone. -/
theorem integrable_one_add_abs_mul_weightedNearestGaussianEnvelope
    {ρ : ℝ → ℝ} {δ σ l M : ℝ}
    (hσ : 0 < σ) (h0 : 0 ≤ ρ 0) (hl : 0 ≤ ρ (δ * l))
    (h0M : ρ 0 ≤ M) (hlM : ρ (δ * l) ≤ M) :
    Integrable (fun y : ℝ => (1 + |y|) *
      weightedNearestGaussianEnvelope ρ δ σ l y) volume := by
  have hzero := integrable_weightedNearestGaussianEnvelope hσ h0 hl h0M hlM
  have hone := integrable_abs_mul_weightedNearestGaussianEnvelope hσ h0 hl h0M hlM
  apply (hzero.add hone).congr
  filter_upwards with y
  change weightedNearestGaussianEnvelope ρ δ σ l y +
      |y| * weightedNearestGaussianEnvelope ρ δ σ l y =
    (1 + |y|) * weightedNearestGaussianEnvelope ρ δ σ l y
  ring

#print axioms integrable_abs_mul_gaussianProfile
#print axioms integrable_abs_sub_mul_gaussianProfile_sub
#print axioms integrable_abs_mul_gaussianProfile_sub
#print axioms integrable_abs_mul_weightedNearestGaussianEnvelope
#print axioms hasFiniteIntegral_abs_mul_weightedNearestGaussianEnvelope
#print axioms integrable_one_add_abs_mul_weightedNearestGaussianEnvelope

end
end VPSP.R4BranchAdaptedWeightedGaussianFirstMomentAtom20260923
