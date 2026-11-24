import Research.NoiseSelectedRectification.R4BranchAdaptedWeightedGaussianFirstMomentAtom20260923
import Research.NoiseSelectedRectification.R4BranchAdaptedWeightedGaussianLowerMassAtom20260919

/-!
# Compact-separation uniform relative first moment for the literal R4 envelope

For a fixed positive Gaussian scale, contact weights in a common positive
interval, and a compact bound on the rescaled contact separation, the literal
branch-adapted weighted nearest-Gaussian envelope has a uniform first moment
relative to its own mass.  This is a concrete R4 compact-parameter estimate;
it does not cover the noncompact moving `λ` regime of the scalar coalescing
kernel.
-/

namespace VPSP.R4BranchAdaptedCompactUniformRelativeFirstMoment20260923

noncomputable section

open MeasureTheory
open VPSP.R4BranchAdaptedCanonicalGeometryAtom
open VPSP.R4BranchAdaptedNearestContactWeightAtom
open VPSP.R4BranchAdaptedTwoContactGaussianEnvelopeAtom
open VPSP.R4BranchAdaptedTwoContactGaussianIntegrabilityAtom
open VPSP.R4BranchAdaptedTwoContactGaussianExactMassAtom
open VPSP.R4BranchAdaptedWeightedGaussianMassBoundsAtom
open VPSP.R4BranchAdaptedWeightedGaussianLowerMassAtom
open VPSP.R4BranchAdaptedWeightedGaussianFirstMomentAtom20260923

private theorem integrable_abs_mul_gaussianProfile_sub_le
    {σ l : ℝ} (hσ : 0 < σ) :
    (∫ y : ℝ, |y| * gaussianProfile σ (y - l)) ≤
      (∫ y : ℝ, |y| * gaussianProfile σ y) +
        |l| * (∫ y : ℝ, gaussianProfile σ y) := by
  have hleft := integrable_abs_sub_mul_gaussianProfile_sub (l := l) hσ
  have hright := (integrable_gaussianProfile_sub (l := l) hσ).const_mul |l|
  have hsum := hleft.add hright
  calc
    (∫ y : ℝ, |y| * gaussianProfile σ (y - l)) ≤
        ∫ y : ℝ, |y - l| * gaussianProfile σ (y - l) +
          |l| * gaussianProfile σ (y - l) := by
      apply integral_mono (integrable_abs_mul_gaussianProfile_sub (l := l) hσ) hsum
      intro y
      have hgauss : 0 ≤ gaussianProfile σ (y - l) := by
        unfold gaussianProfile; positivity
      calc
        |y| * gaussianProfile σ (y - l) ≤
            (|y - l| + |l|) * gaussianProfile σ (y - l) := by
          gcongr
          calc |y| = |(y - l) + l| := by congr 1 <;> ring
               _ ≤ |y - l| + |l| := abs_add_le _ _
        _ = |y - l| * gaussianProfile σ (y - l) +
            |l| * gaussianProfile σ (y - l) := by ring
    _ = (∫ y : ℝ, |y| * gaussianProfile σ y) +
          |l| * (∫ y : ℝ, gaussianProfile σ y) := by
      rw [integral_add hleft hright]
      have htrans1 : (∫ y : ℝ, |y - l| * gaussianProfile σ (y - l)) =
          ∫ y : ℝ, |y| * gaussianProfile σ y := by
        change (∫ y : ℝ, (fun z : ℝ => |z| * gaussianProfile σ z) (y - l)) = _
        simpa using (integral_sub_right_eq_self (μ := volume)
          (fun z : ℝ => |z| * gaussianProfile σ z) l)
      have htrans2 : (∫ y : ℝ, |l| * gaussianProfile σ (y - l)) =
          |l| * ∫ y : ℝ, gaussianProfile σ y := by
        rw [integral_const_mul]
        change |l| * (∫ y : ℝ, (fun z : ℝ => gaussianProfile σ z) (y - l)) = _
        rw [integral_sub_right_eq_self (μ := volume) (fun z : ℝ => gaussianProfile σ z) l]
      rw [htrans1, htrans2]

/-- A compact bound on the rescaled contact separation yields a uniform
relative first-coordinate moment for the literal R4 weighted envelope. -/
theorem exists_compact_uniform_relative_firstMoment
    {ρ : ℝ → ℝ} {δ σ μ M L : ℝ}
    (hσ : 0 < σ) (hμ : 0 < μ) (hM : 0 ≤ M) (hL : 0 ≤ L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ l : ℝ, |l| ≤ L →
      μ ≤ ρ 0 → μ ≤ ρ (δ * l) → ρ 0 ≤ M → ρ (δ * l) ≤ M →
      (∫ y : ℝ, |y| * weightedNearestGaussianEnvelope ρ δ σ l y) ≤
        B * (∫ y : ℝ, weightedNearestGaussianEnvelope ρ δ σ l y) := by
  let I : ℝ := ∫ y : ℝ, |y| * gaussianProfile σ y
  let G : ℝ := ∫ y : ℝ, gaussianProfile σ y
  have hI0 : 0 ≤ I := by
    dsimp [I]
    exact integral_nonneg fun y => mul_nonneg (abs_nonneg _) (by unfold gaussianProfile; positivity)
  have hG0 : 0 ≤ G := by
    dsimp [G]
    exact integral_nonneg fun y => by unfold gaussianProfile; positivity
  have hGpos : 0 < G := by
    dsimp [G]
    rw [integral_gaussianProfile hσ]
    positivity
  let B : ℝ := M * (2 * I + L * G) / (μ * G)
  have hB0 : 0 ≤ B := by
    dsimp [B]
    positivity
  refine ⟨B, hB0, ?_⟩
  intro l hl h0lo hllo h0M hlM
  have h0 : 0 ≤ ρ 0 := hμ.le.trans h0lo
  have hl' : 0 ≤ ρ (δ * l) := hμ.le.trans hllo
  have hnum_int := integrable_abs_mul_weightedNearestGaussianEnvelope hσ h0 hl' h0M hlM
  have hgauss0 := integrable_abs_mul_gaussianProfile hσ
  have hgaussl := integrable_abs_mul_gaussianProfile_sub (l := l) hσ
  have hmajor : Integrable (fun y : ℝ =>
      M * (|y| * gaussianProfile σ y + |y| * gaussianProfile σ (y - l))) :=
    (hgauss0.add hgaussl).const_mul M
  have hnum_le :
      (∫ y : ℝ, |y| * weightedNearestGaussianEnvelope ρ δ σ l y) ≤
        M * ((∫ y : ℝ, |y| * gaussianProfile σ y) +
          (∫ y : ℝ, |y| * gaussianProfile σ (y - l))) := by
    calc
      (∫ y : ℝ, |y| * weightedNearestGaussianEnvelope ρ δ σ l y) ≤
          ∫ y : ℝ, M * (|y| * gaussianProfile σ y +
            |y| * gaussianProfile σ (y - l)) := by
        apply integral_mono hnum_int hmajor
        intro y
        have hw := weighted_nearestGaussianEnvelope_le_twoContactMajorant
          (σ := σ) h0 hl' h0M hlM (y := y)
        have habs : 0 ≤ |y| := abs_nonneg _
        calc
          |y| * weightedNearestGaussianEnvelope ρ δ σ l y ≤
              |y| * (M * (gaussianProfile σ y + gaussianProfile σ (y - l))) :=
            mul_le_mul_of_nonneg_left hw habs
          _ = M * (|y| * gaussianProfile σ y + |y| * gaussianProfile σ (y - l)) := by ring
      _ = M * ((∫ y : ℝ, |y| * gaussianProfile σ y) +
          (∫ y : ℝ, |y| * gaussianProfile σ (y - l))) := by
        rw [integral_const_mul, integral_add hgauss0 hgaussl]
  have hshift := integrable_abs_mul_gaussianProfile_sub_le (l := l) hσ
  have hnum_bound :
      (∫ y : ℝ, |y| * weightedNearestGaussianEnvelope ρ δ σ l y) ≤
        M * (2 * I + L * G) := by
    dsimp [I, G]
    calc
      (∫ y : ℝ, |y| * weightedNearestGaussianEnvelope ρ δ σ l y) ≤
          M * ((∫ y : ℝ, |y| * gaussianProfile σ y) +
            (∫ y : ℝ, |y| * gaussianProfile σ (y - l))) := hnum_le
      _ ≤ M * ((∫ y : ℝ, |y| * gaussianProfile σ y) +
          ((∫ y : ℝ, |y| * gaussianProfile σ y) + |l| *
            (∫ y : ℝ, gaussianProfile σ y))) := by
              gcongr
      _ ≤ M * (2 * (∫ y : ℝ, |y| * gaussianProfile σ y) + L *
          (∫ y : ℝ, gaussianProfile σ y)) := by
            apply mul_le_mul_of_nonneg_left _ hM
            have hLG : |l| * (∫ y : ℝ, gaussianProfile σ y) ≤
                L * (∫ y : ℝ, gaussianProfile σ y) :=
              mul_le_mul_of_nonneg_right hl hG0
            linarith
  have hden := integral_weightedNearestGaussianEnvelope_lower hσ hμ h0lo hllo h0M hlM
  have hden' : μ * G ≤ ∫ y : ℝ, weightedNearestGaussianEnvelope ρ δ σ l y := by
    dsimp [G]
    convert hden using 1
    rw [integral_gaussianProfile hσ]
  have hμG : 0 < μ * G := mul_pos hμ hGpos
  dsimp [B]
  calc
    (∫ y : ℝ, |y| * weightedNearestGaussianEnvelope ρ δ σ l y) ≤
        M * (2 * I + L * G) := hnum_bound
    _ = (M * (2 * I + L * G) / (μ * G)) * (μ * G) := by field_simp
    _ ≤ (M * (2 * I + L * G) / (μ * G)) *
        (∫ y : ℝ, weightedNearestGaussianEnvelope ρ δ σ l y) := by gcongr

#print axioms integrable_abs_mul_gaussianProfile_sub_le
#print axioms exists_compact_uniform_relative_firstMoment

end
end VPSP.R4BranchAdaptedCompactUniformRelativeFirstMoment20260923
