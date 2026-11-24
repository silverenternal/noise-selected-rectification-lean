import Research.NoiseSelectedRectification.P2N3FixedCellNormalizedRemainderBridge20260925

/-!
# N3 physical remainder bound caller

This is the smallest analytic caller for a promoted physical allocation cell.
The geometry is deliberately exposed as hypotheses: once an allocated cell is
measurable and contained in a full physical set, an explicit nonnegative
majorant for the complementary piece supplies the normalized remainder limits
and closes the fixed-cell ratio bridge.
-/

namespace VPSP.P2N3PhysicalRemainderBoundCaller20260926

open Filter MeasureTheory Set Topology
open VPSP.P2N3FixedCellNormalizedRemainderBridge20260925

noncomputable section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A nonnegative vanishing majorant turns a normalized remainder estimate into
the limit required by the ratio bridge.  This is useful when the majorant is
obtained from a physical off-fibre or Gaussian tail calculation. -/
theorem tendsto_setIntegral_ratio_of_subset_of_bounds
    (S A : Set α) (num den : ℝ → α → ℝ) (scale : ℝ → ℝ)
    (L D : ℝ) {l : Filter ℝ}
    (hSmeas : MeasurableSet S) (hAmeas : MeasurableSet A)
    (hAS : A ⊆ S)
    (hnumA : ∀ ε : ℝ, IntegrableOn (num ε) A μ)
    (hnumR : ∀ ε : ℝ, IntegrableOn (num ε) (S \ A) μ)
    (hdenA : ∀ ε : ℝ, IntegrableOn (den ε) A μ)
    (hdenR : ∀ ε : ℝ, IntegrableOn (den ε) (S \ A) μ)
    (hnumFull : Tendsto (fun ε =>
      (∫ x in S, num ε x ∂μ) / scale ε) l (𝓝 L))
    (hdenFull : Tendsto (fun ε =>
      (∫ x in S, den ε x ∂μ) / scale ε) l (𝓝 D))
    (numBound : ℝ → ℝ) (denBound : ℝ → ℝ)
    (hnum_nonneg : ∀ᶠ ε in l, 0 ≤ (∫ x in S \ A, num ε x ∂μ) / scale ε)
    (hnum_le : ∀ᶠ ε in l,
      (∫ x in S \ A, num ε x ∂μ) / scale ε ≤ numBound ε)
    (hden_nonneg : ∀ᶠ ε in l, 0 ≤ (∫ x in S \ A, den ε x ∂μ) / scale ε)
    (hden_le : ∀ᶠ ε in l,
      (∫ x in S \ A, den ε x ∂μ) / scale ε ≤ denBound ε)
    (hnumBound : Tendsto numBound l (𝓝 0))
    (hdenBound : Tendsto denBound l (𝓝 0))
    (hscale : ∀ᶠ ε in l, scale ε ≠ 0)
    (hD : D ≠ 0) :
    Tendsto (fun ε =>
      (∫ x in A, num ε x ∂μ) / (∫ x in A, den ε x ∂μ)) l (𝓝 (L / D)) := by
  have hnumRem : Tendsto (fun ε =>
      (∫ x in S \ A, num ε x ∂μ) / scale ε) l (𝓝 0) :=
    squeeze_zero' hnum_nonneg hnum_le hnumBound
  have hdenRem : Tendsto (fun ε =>
      (∫ x in S \ A, den ε x ∂μ) / scale ε) l (𝓝 0) :=
    squeeze_zero' hden_nonneg hden_le hdenBound
  exact tendsto_setIntegral_ratio_of_subset S A num den scale L D
    hSmeas hAmeas hAS hnumA hnumR hdenA hdenR hnumFull hdenFull
    hnumRem hdenRem hscale hD

end
end VPSP.P2N3PhysicalRemainderBoundCaller20260926

#print axioms VPSP.P2N3PhysicalRemainderBoundCaller20260926.tendsto_setIntegral_ratio_of_subset_of_bounds
