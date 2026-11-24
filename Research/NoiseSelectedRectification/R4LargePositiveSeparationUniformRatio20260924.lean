import Mathlib
import Research.NoiseSelectedRectification.R4FixedLNormalizedWeightedMomentEnvelope20260924
import Research.NoiseSelectedRectification.R4BranchAdaptedWeightedScaleAlgebraAtom20260924

/-!
# Large-positive-separation uniform ratio atom for the R4 kernel

For `L ≥ 2`, this file turns the fixed-`L` normalized weighted-moment
ratio envelope into a constant bound.  It uses each positive root-window
summand in the denominator separately.  It does not address bounded
separations, reflected separations, or the full display (13).
-/

namespace VPSP.R4LargePositiveSeparationUniformRatio20260924

noncomputable section

open MeasureTheory Set
open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924
open VPSP.R4BranchAdaptedCanonicalGeometryAtom
open VPSP.R4BranchAdaptedTwoRootHLowerBoundAtom20260924
open VPSP.R4BranchAdaptedLeftHalflineTransportAtom20260924
open VPSP.R4BranchAdaptedRightHalflineIntegralAtom20260924
open VPSP.R4BranchAdaptedLeftRootNeighborhoodAtom20260924
open VPSP.R4BranchAdaptedRightRootNeighborhoodAtom20260924
open VPSP.R4BranchAdaptedLeftWeightedHalflineMajorantAtom20260924
open VPSP.R4BranchAdaptedRightWeightedTransformedProfileIntegrabilityAtom20260924
open VPSP.R4FixedLNormalizedWeightedMomentEnvelope20260924
open VPSP.R4BranchAdaptedWeightedScaleAlgebraAtom20260924

/-- The fixed full-line weighted profile moment at the left root. -/
def leftProfileConstant (m n : ℕ) (α : ℝ) : ℝ :=
  ∫ u : ℝ, leftWeightedTransformedProfile m n α u

/-- The fixed full-line weighted profile moment at the right root. -/
def rightProfileConstant (m n : ℕ) (α : ℝ) : ℝ :=
  ∫ u : ℝ, rightWeightedTransformedProfile m n α u

/-- The `L`-independent left-root floor coefficient. -/
def leftRootConstant (n : ℕ) : ℝ :=
  Real.exp (-((3 / 2 : ℝ) ^ (2 * n)) / 2) * 2

/-- The `L`-independent right-root floor coefficient. -/
def rightRootConstant (m : ℕ) : ℝ :=
  Real.exp (-((3 / 2 : ℝ) ^ (2 * m)) / 2) * 2

lemma leftProfileConstant_nonneg (m n : ℕ) (α : ℝ) :
    0 ≤ leftProfileConstant m n α := by
  unfold leftProfileConstant
  apply integral_nonneg_of_ae
  filter_upwards [] with u
  unfold leftWeightedTransformedProfile VPSP.R4BranchAdaptedLeftTransformedMajorantAtom20260924.leftTransformedMajorant
  positivity

lemma rightProfileConstant_nonneg (m n : ℕ) (α : ℝ) :
    0 ≤ rightProfileConstant m n α := by
  unfold rightProfileConstant
  apply integral_nonneg_of_ae
  filter_upwards [] with u
  unfold rightWeightedTransformedProfile
  positivity

lemma leftRootConstant_pos (n : ℕ) : 0 < leftRootConstant n := by
  unfold leftRootConstant
  positivity

lemma rightRootConstant_pos (m : ℕ) : 0 < rightRootConstant m := by
  unfold rightRootConstant
  positivity

/-- With nonnegative weight exponent, the left weighted scaling factor is at
most the left root-window radius for `L ≥ 2`. -/
lemma leftWeightedScale_le_leftRootRadius {m n : ℕ} {α L : ℝ}
    (hm : 0 < m) (hL : 2 ≤ L) (hα : 0 ≤ α) :
    (leftPowerScale L m n)⁻¹ * ((leftPowerScale L m n)⁻¹) ^ α ≤
      leftRootRadius m n L := by
  have hLone : 1 ≤ L := by linarith
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn' : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hq : 0 ≤ (n : ℝ) / (m : ℝ) := div_nonneg hn' hm'.le
  rw [leftPowerScale_inv_mul_inv_rpow (α := α) (m := m) (n := n) (by linarith)]
  unfold leftRootRadius
  apply Real.rpow_le_rpow_of_exponent_le hLone
  calc
    -(1 + α) * ((n : ℝ) / (m : ℝ)) = -(n : ℝ) / (m : ℝ) - α * ((n : ℝ) / (m : ℝ)) := by ring
    _ ≤ -(n : ℝ) / (m : ℝ) := by
      have hp : 0 ≤ α * ((n : ℝ) / (m : ℝ)) := mul_nonneg hα hq
      linarith

/-- With nonnegative weight exponent, the right weighted scaling factor is at
most the right root-window radius for `L ≥ 2`. -/
lemma rightWeightedScale_le_rightRootRadius {m n : ℕ} {α L : ℝ}
    (hn : 0 < n) (hL : 2 ≤ L) (hα : 0 ≤ α) :
    (rightPowerScale L m n)⁻¹ * ((rightPowerScale L m n)⁻¹) ^ α ≤
      rightRootRadius m n L := by
  have hLone : 1 ≤ L := by linarith
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm' : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hq : 0 ≤ (m : ℝ) / (n : ℝ) := div_nonneg hm' hn'.le
  rw [rightPowerScale_inv_mul_inv_rpow (α := α) (m := m) (n := n) (by linarith)]
  unfold rightRootRadius
  apply Real.rpow_le_rpow_of_exponent_le hLone
  calc
    -(1 + α) * ((m : ℝ) / (n : ℝ)) = -(m : ℝ) / (n : ℝ) - α * ((m : ℝ) / (n : ℝ)) := by ring
    _ ≤ -(m : ℝ) / (n : ℝ) := by
      have hp : 0 ≤ α * ((m : ℝ) / (n : ℝ)) := mul_nonneg hα hq
      linarith

private lemma scaled_term_div_rootTerm_le {s r A c : ℝ}
    (_hs : 0 ≤ s) (hr : 0 < r) (hA : 0 ≤ A) (hc : 0 < c) (hsr : s ≤ r) :
    s * A / (c * r) ≤ A / c := by
  calc
    s * A / (c * r) ≤ r * A / (c * r) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsr hA)
        (mul_pos hc hr).le
    _ = A / c := by field_simp

/-- For large positive separation, the normalized weighted moment is bounded
by the two explicit profile/root ratios. -/
theorem normalized_weightedMoment_le_largePositiveUniformConstant
    {m n : ℕ} {α L : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hL : 2 ≤ L) (hα : 0 ≤ α) :
    (∫ y : ℝ, twoContactDistance L y ^ α * h m n L y) / H m n L ≤
      leftProfileConstant m n α / leftRootConstant n +
        rightProfileConstant m n α / rightRootConstant m := by
  have hbase := normalized_weightedMoment_le_twoRootFloor_ratio
    (m := m) (n := n) (α := α) hm hn hL hα
  have hLpos : 0 < L := by linarith
  have hlrad : 0 < leftRootRadius m n L := leftRootRadius_pos hLpos
  have hrrad : 0 < rightRootRadius m n L := rightRootRadius_pos hLpos
  have hlc : 0 < leftRootConstant n := leftRootConstant_pos n
  have hrc : 0 < rightRootConstant m := rightRootConstant_pos m
  have hA : 0 ≤ leftProfileConstant m n α := leftProfileConstant_nonneg m n α
  have hB : 0 ≤ rightProfileConstant m n α := rightProfileConstant_nonneg m n α
  have hls := leftWeightedScale_le_leftRootRadius (m := m) (n := n) hm hL hα
  have hrs := rightWeightedScale_le_rightRootRadius (m := m) (n := n) hn hL hα
  have hleft :
      ((leftPowerScale L m n)⁻¹ * ((leftPowerScale L m n)⁻¹) ^ α *
          leftProfileConstant m n α) /
        (leftRootConstant n * leftRootRadius m n L) ≤
      leftProfileConstant m n α / leftRootConstant n :=
    scaled_term_div_rootTerm_le
      (mul_nonneg (inv_nonneg.mpr (leftPowerScale_pos hLpos).le)
        (Real.rpow_nonneg (inv_nonneg.mpr (leftPowerScale_pos hLpos).le) α))
      hlrad hA hlc hls
  have hright :
      ((rightPowerScale L m n)⁻¹ * ((rightPowerScale L m n)⁻¹) ^ α *
          rightProfileConstant m n α) /
        (rightRootConstant m * rightRootRadius m n L) ≤
      rightProfileConstant m n α / rightRootConstant m :=
    scaled_term_div_rootTerm_le
      (mul_nonneg (inv_nonneg.mpr (rightPowerScale_pos hLpos).le)
        (Real.rpow_nonneg (inv_nonneg.mpr (rightPowerScale_pos hLpos).le) α))
      hrrad hB hrc hrs
  apply hbase.trans
  rw [show twoRootFloor m n L =
      leftRootConstant n * leftRootRadius m n L +
        rightRootConstant m * rightRootRadius m n L by
    unfold twoRootFloor leftRootConstant rightRootConstant
    ring]
  change
    (((leftPowerScale L m n)⁻¹ * ((leftPowerScale L m n)⁻¹) ^ α *
        leftProfileConstant m n α) +
      ((rightPowerScale L m n)⁻¹ * ((rightPowerScale L m n)⁻¹) ^ α *
        rightProfileConstant m n α)) /
      (leftRootConstant n * leftRootRadius m n L +
        rightRootConstant m * rightRootRadius m n L) ≤ _
  rw [add_div]
  apply (add_le_add _ _)
  · calc
      ((leftPowerScale L m n)⁻¹ * ((leftPowerScale L m n)⁻¹) ^ α *
          leftProfileConstant m n α) /
          (leftRootConstant n * leftRootRadius m n L +
            rightRootConstant m * rightRootRadius m n L) ≤
          ((leftPowerScale L m n)⁻¹ * ((leftPowerScale L m n)⁻¹) ^ α *
            leftProfileConstant m n α) /
            (leftRootConstant n * leftRootRadius m n L) :=
        div_le_div_of_nonneg_left
          (mul_nonneg
            (mul_nonneg (inv_nonneg.mpr (leftPowerScale_pos hLpos).le)
              (Real.rpow_nonneg (inv_nonneg.mpr (leftPowerScale_pos hLpos).le) α)) hA)
          (mul_pos hlc hlrad)
          (le_add_of_nonneg_right (mul_nonneg hrc.le hrrad.le))
      _ ≤ leftProfileConstant m n α / leftRootConstant n := hleft
  · calc
      ((rightPowerScale L m n)⁻¹ * ((rightPowerScale L m n)⁻¹) ^ α *
          rightProfileConstant m n α) /
          (leftRootConstant n * leftRootRadius m n L +
            rightRootConstant m * rightRootRadius m n L) ≤
          ((rightPowerScale L m n)⁻¹ * ((rightPowerScale L m n)⁻¹) ^ α *
            rightProfileConstant m n α) /
            (rightRootConstant m * rightRootRadius m n L) :=
        div_le_div_of_nonneg_left
          (mul_nonneg
            (mul_nonneg (inv_nonneg.mpr (rightPowerScale_pos hLpos).le)
              (Real.rpow_nonneg (inv_nonneg.mpr (rightPowerScale_pos hLpos).le) α)) hB)
          (mul_pos hrc hrrad)
          (le_add_of_nonneg_left (mul_nonneg hlc.le hlrad.le))
      _ ≤ rightProfileConstant m n α / rightRootConstant m := hright

#print axioms leftWeightedScale_le_leftRootRadius
#print axioms rightWeightedScale_le_rightRootRadius
#print axioms normalized_weightedMoment_le_largePositiveUniformConstant

end
end VPSP.R4LargePositiveSeparationUniformRatio20260924
