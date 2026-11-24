import Research.NoiseSelectedRectification.R4BranchAdaptedTwoContactGaussianEnvelopeAtom

/-!
# Branch-adapted nearest-contact weight atom

The branch-selected prior weight is evaluated at the physical image of the
nearest scaled contact.  If its two contact values lie in `[0, M]`, the
weighted nearest-contact Gaussian is pointwise dominated by `M` times the
integrable two-profile Gaussian majorant.  This is a fixed-scale pointwise
statement only: it contains no Holder estimate, integral identity,
normalization, limiting law, TV bound, or manuscript claim.
-/

namespace VPSP.R4BranchAdaptedNearestContactWeightAtom

noncomputable section

open VPSP.R4BranchAdaptedCanonicalGeometryAtom
open VPSP.R4BranchAdaptedTwoContactGaussianEnvelopeAtom

/-- The branch-adapted weight evaluates `ρ` at the physical nearest contact. -/
def nearestContactWeight (ρ : ℝ → ℝ) (δ l y : ℝ) : ℝ :=
  ρ (δ * nearestContact l y)

/-- On the left Voronoi branch the selected weight is the value at zero. -/
theorem nearestContactWeight_eq_zero {ρ : ℝ → ℝ} {δ l y : ℝ}
    (h : |y| ≤ |y - l|) :
    nearestContactWeight ρ δ l y = ρ 0 := by
  simp [nearestContactWeight, nearestContact, h]

/-- On the strict right Voronoi branch it is the value at the second contact. -/
theorem nearestContactWeight_eq_second {ρ : ℝ → ℝ} {δ l y : ℝ}
    (h : |y - l| < |y|) :
    nearestContactWeight ρ δ l y = ρ (δ * l) := by
  have h' : ¬ |y| ≤ |y - l| := not_le.mpr h
  simp [nearestContactWeight, nearestContact, h']

/-- The selected branch weight stays in the common contact-value interval. -/
theorem nearestContactWeight_nonneg_and_le {ρ : ℝ → ℝ} {δ l y M : ℝ}
    (h0 : 0 ≤ ρ 0) (hl : 0 ≤ ρ (δ * l))
    (h0M : ρ 0 ≤ M) (hlM : ρ (δ * l) ≤ M) :
    0 ≤ nearestContactWeight ρ δ l y ∧ nearestContactWeight ρ δ l y ≤ M := by
  by_cases h : |y| ≤ |y - l|
  · rw [nearestContactWeight_eq_zero h]
    exact ⟨h0, h0M⟩
  · have hright : |y - l| < |y| := lt_of_not_ge h
    rw [nearestContactWeight_eq_second hright]
    exact ⟨hl, hlM⟩

/-- A bounded nonnegative branch-adapted weight preserves the two-contact
Gaussian majorant pointwise. -/
theorem weighted_nearestGaussianEnvelope_le_twoContactMajorant
    {ρ : ℝ → ℝ} {δ σ l y M : ℝ}
    (h0 : 0 ≤ ρ 0) (hl : 0 ≤ ρ (δ * l))
    (h0M : ρ 0 ≤ M) (hlM : ρ (δ * l) ≤ M) :
    nearestContactWeight ρ δ l y * nearestGaussianEnvelope σ l y ≤
      M * (gaussianProfile σ y + gaussianProfile σ (y - l)) := by
  rcases nearestContactWeight_nonneg_and_le (y := y) h0 hl h0M hlM with ⟨hw0, hwM⟩
  have henv0 : 0 ≤ nearestGaussianEnvelope σ l y := by
    unfold nearestGaussianEnvelope gaussianProfile
    exact Real.exp_nonneg _
  have hM0 : 0 ≤ M := le_trans h0 h0M
  calc
    nearestContactWeight ρ δ l y * nearestGaussianEnvelope σ l y ≤
        M * nearestGaussianEnvelope σ l y :=
      mul_le_mul_of_nonneg_right hwM henv0
    _ ≤ M * (gaussianProfile σ y + gaussianProfile σ (y - l)) :=
      mul_le_mul_of_nonneg_left
        (nearestGaussianEnvelope_le_twoContactSum σ l y) hM0

#print axioms nearestContactWeight_eq_zero
#print axioms nearestContactWeight_eq_second
#print axioms nearestContactWeight_nonneg_and_le
#print axioms weighted_nearestGaussianEnvelope_le_twoContactMajorant

end
end VPSP.R4BranchAdaptedNearestContactWeightAtom
