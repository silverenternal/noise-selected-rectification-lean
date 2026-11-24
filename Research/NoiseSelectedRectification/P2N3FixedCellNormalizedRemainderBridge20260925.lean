import Research.NoiseSelectedRectification.P2ActualPhysicalSubcellLimitMiddleware20260925
import Research.NoiseSelectedRectification.P2ActualPhysicalAllocationSubcellLimit20260925

/-!
# N3 fixed-cell normalized remainder bridge

This is the ratio form of the physical subcell middleware.  A full physical
rectangle has a rescaled numerator and denominator limit.  If the literal
remainder has zero rescaled numerator and denominator, the same normalized
limit holds on the selected subcell.  Set identification and the remainder
estimate remain explicit caller obligations.
-/

namespace VPSP.P2N3FixedCellNormalizedRemainderBridge20260925

open Filter MeasureTheory Set Topology
open VPSP.P2ActualPhysicalSubcellLimitMiddleware20260925

noncomputable section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Transfer a normalized full-set ratio to a measurable subcell when both
the numerator and denominator of the literal remainder vanish at the same
scale.  The scale is required to be eventually nonzero so the rescaled
quotient agrees with the original ratio. -/
theorem tendsto_setIntegral_ratio_of_remainder
    (S A R : Set α) (num den : ℝ → α → ℝ) (scale : ℝ → ℝ)
    (L D : ℝ) {l : Filter ℝ}
    (hnum_decomp : ∀ ε, (∫ x in S, num ε x ∂μ) =
      (∫ x in A, num ε x ∂μ) + (∫ x in R, num ε x ∂μ))
    (hden_decomp : ∀ ε, (∫ x in S, den ε x ∂μ) =
      (∫ x in A, den ε x ∂μ) + (∫ x in R, den ε x ∂μ))
    (hnum_full : Tendsto (fun ε =>
      (∫ x in S, num ε x ∂μ) / scale ε) l (𝓝 L))
    (hden_full : Tendsto (fun ε =>
      (∫ x in S, den ε x ∂μ) / scale ε) l (𝓝 D))
    (hnum_rem : Tendsto (fun ε =>
      (∫ x in R, num ε x ∂μ) / scale ε) l (𝓝 0))
    (hden_rem : Tendsto (fun ε =>
      (∫ x in R, den ε x ∂μ) / scale ε) l (𝓝 0))
    (hscale : ∀ᶠ ε in l, scale ε ≠ 0)
    (hD : D ≠ 0) :
    Tendsto (fun ε =>
      (∫ x in A, num ε x ∂μ) / (∫ x in A, den ε x ∂μ)) l (𝓝 (L / D)) := by
  have hnum_A : Tendsto (fun ε =>
      (∫ x in A, num ε x ∂μ) / scale ε) l (𝓝 L) := by
    apply tendsto_normalized_setIntegral_of_remainder S A R num scale L
      hnum_decomp hnum_full hnum_rem
  have hden_A : Tendsto (fun ε =>
      (∫ x in A, den ε x ∂μ) / scale ε) l (𝓝 D) := by
    apply tendsto_normalized_setIntegral_of_remainder S A R den scale D
      hden_decomp hden_full hden_rem
  have hquot : Tendsto (fun ε =>
      ((∫ x in A, num ε x ∂μ) / scale ε) /
        ((∫ x in A, den ε x ∂μ) / scale ε)) l (𝓝 (L / D)) :=
    hnum_A.div hden_A hD
  apply hquot.congr'
  filter_upwards [hscale] with ε hε
  field_simp

/-! A caller-facing form where the remainder is literally `S \ A`.  This
eliminates the decomposition equality while retaining all analytic hypotheses
needed by the set-integral union theorem. -/
theorem tendsto_setIntegral_ratio_of_subset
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
    (hnumRem : Tendsto (fun ε =>
      (∫ x in S \ A, num ε x ∂μ) / scale ε) l (𝓝 0))
    (hdenRem : Tendsto (fun ε =>
      (∫ x in S \ A, den ε x ∂μ) / scale ε) l (𝓝 0))
    (hscale : ∀ᶠ ε in l, scale ε ≠ 0)
    (hD : D ≠ 0) :
    Tendsto (fun ε =>
      (∫ x in A, num ε x ∂μ) / (∫ x in A, den ε x ∂μ)) l (𝓝 (L / D)) := by
  apply tendsto_setIntegral_ratio_of_remainder S A (S \ A) num den scale L D
  · intro ε
    have hunion : A ∪ (S \ A) = S := by
      ext x
      constructor
      · intro hx
        rcases hx with hxa | hxr
        · exact hAS hxa
        · exact hxr.1
      · intro hx
        by_cases hxa : x ∈ A
        · exact Or.inl hxa
        · exact Or.inr ⟨hx, hxa⟩
    calc
      (∫ x in S, num ε x ∂μ) =
          ∫ x in A ∪ (S \ A), num ε x ∂μ := by rw [hunion]
      _ = (∫ x in A, num ε x ∂μ) +
          (∫ x in S \ A, num ε x ∂μ) := by
        apply setIntegral_union₀
        · change μ (A ∩ (S \ A)) = 0
          simp
        · exact (hSmeas.diff hAmeas).nullMeasurableSet
        · exact hnumA ε
        · exact hnumR ε
  · intro ε
    have hunion : A ∪ (S \ A) = S := by
      ext x
      constructor
      · intro hx
        rcases hx with hxa | hxr
        · exact hAS hxa
        · exact hxr.1
      · intro hx
        by_cases hxa : x ∈ A
        · exact Or.inl hxa
        · exact Or.inr ⟨hx, hxa⟩
    calc
      (∫ x in S, den ε x ∂μ) =
          ∫ x in A ∪ (S \ A), den ε x ∂μ := by rw [hunion]
      _ = (∫ x in A, den ε x ∂μ) +
          (∫ x in S \ A, den ε x ∂μ) := by
        apply setIntegral_union₀
        · change μ (A ∩ (S \ A)) = 0
          simp
        · exact (hSmeas.diff hAmeas).nullMeasurableSet
        · exact hdenA ε
        · exact hdenR ε
  · exact hnumFull
  · exact hdenFull
  · exact hnumRem
  · exact hdenRem
  · exact hscale
  · exact hD

end
end VPSP.P2N3FixedCellNormalizedRemainderBridge20260925

#print axioms VPSP.P2N3FixedCellNormalizedRemainderBridge20260925.tendsto_setIntegral_ratio_of_remainder
#print axioms VPSP.P2N3FixedCellNormalizedRemainderBridge20260925.tendsto_setIntegral_ratio_of_subset
