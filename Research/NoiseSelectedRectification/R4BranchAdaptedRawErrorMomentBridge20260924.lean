import Mathlib
import Research.NoiseSelectedRectification.R4AllSeparationUniformRatio20260924

/-!
# Branch-adapted raw-error / moment bridge

This generic integral middleware consumes a pointwise branch-weight error and
the literal R4 display-(13)-form moment inequality.  It deliberately stops
before the branch weight's construction, evidence positivity, normalization,
or total variation.
-/

namespace VPSP.R4BranchAdaptedRawErrorMomentBridge20260924

noncomputable section

open MeasureTheory
open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924
open VPSP.R4BranchAdaptedCanonicalGeometryAtom
open VPSP.R4BranchAdaptedTwoRootHLowerBoundAtom20260924
open VPSP.R4AllSeparationUniformRatio20260924

/-- A literal pointwise contact-relative error transfers through the algebraic
kernel and the verified all-separation moment bound to a raw `L¹` error. -/
theorem integral_rawError_le_contactMoment
    {m n : ℕ} {α L δ A C : ℝ} {ρ q : ℝ → ℝ}
    (hAδ : 0 ≤ A * δ ^ α)
    (hf : Integrable (fun y : ℝ => ρ (δ * y) * h m n L y) volume)
    (hg : Integrable (fun y : ℝ => q y * h m n L y) volume)
    (hweighted : Integrable (fun y : ℝ => twoContactDistance L y ^ α * h m n L y) volume)
    (hpoint : ∀ y : ℝ, |ρ (δ * y) - q y| ≤
      A * δ ^ α * twoContactDistance L y ^ α)
    (hmoment : (∫ y : ℝ, twoContactDistance L y ^ α * h m n L y) ≤ C * H m n L) :
    (∫ y : ℝ, |ρ (δ * y) * h m n L y - q y * h m n L y|) ≤
      (A * δ ^ α * C) * H m n L := by
  have hpoint' : ∀ y : ℝ,
      |ρ (δ * y) * h m n L y - q y * h m n L y| ≤
        (A * δ ^ α) * (twoContactDistance L y ^ α * h m n L y) := by
    intro y
    calc
      |ρ (δ * y) * h m n L y - q y * h m n L y| =
          |ρ (δ * y) - q y| * h m n L y := by
            rw [show ρ (δ * y) * h m n L y - q y * h m n L y =
              (ρ (δ * y) - q y) * h m n L y by ring, abs_mul,
              abs_of_nonneg (h_nonneg m n L y)]
      _ ≤ (A * δ ^ α * twoContactDistance L y ^ α) * h m n L y :=
        mul_le_mul_of_nonneg_right (hpoint y) (h_nonneg m n L y)
      _ = (A * δ ^ α) * (twoContactDistance L y ^ α * h m n L y) := by ring
  have hintegral :
      (∫ y : ℝ, |ρ (δ * y) * h m n L y - q y * h m n L y|) ≤
        ∫ y : ℝ, (A * δ ^ α) * (twoContactDistance L y ^ α * h m n L y) := by
    exact integral_mono (hf.sub hg).norm
      (hweighted.const_mul (A * δ ^ α)) hpoint'
  calc
    (∫ y : ℝ, |ρ (δ * y) * h m n L y - q y * h m n L y|) ≤
        ∫ y : ℝ, (A * δ ^ α) * (twoContactDistance L y ^ α * h m n L y) := hintegral
    _ = (A * δ ^ α) * (∫ y : ℝ, twoContactDistance L y ^ α * h m n L y) :=
      integral_const_mul _ _
    _ ≤ (A * δ ^ α) * (C * H m n L) :=
      mul_le_mul_of_nonneg_left hmoment hAδ
    _ = (A * δ ^ α * C) * H m n L := by ring

#print axioms integral_rawError_le_contactMoment

end

end VPSP.R4BranchAdaptedRawErrorMomentBridge20260924
