import Research.NoiseSelectedRectification.P2ActualPhysicalSubcellLimitMiddleware20260925
import Research.NoiseSelectedRectification.N1CertifiedRadiusAnchoredAllocation20260925

/-!
# Same-allocation subcell limit interface

This file turns a literal measurable subset of a full physical set into the
remainder interface consumed by the small-noise limit middleware.  The
allocation-specific wrapper uses the exact slice/image equality exported by
`CertifiedRadiusAnchoredSliceAllocation`; it introduces no identification of
the slice with a full rectangle.
-/
namespace VPSP.P2ActualPhysicalAllocationSubcellLimit20260925

open Filter MeasureTheory Set Topology
open VPSP.P2ActualPhysicalSubcellLimitMiddleware20260925
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.N1CertifiedRadiusAnchoredAllocation20260925

noncomputable section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A measurable subset inherits a normalized full-set limit when its literal
set-theoretic remainder has normalized integral tending to zero.  The
remainder is defined as `S \ A`, so the decomposition is no longer an
additional equality premise. -/
theorem tendsto_normalized_setIntegral_of_subset
    (S A : Set α) (f : ℝ → α → ℝ) (scale : ℝ → ℝ) (L : ℝ)
    {l : Filter ℝ}
    (hSmeas : MeasurableSet S) (hAmeas : MeasurableSet A)
    (hAS : A ⊆ S)
    (hAint : ∀ ε : ℝ, IntegrableOn (f ε) A μ)
    (hRint : ∀ ε : ℝ, IntegrableOn (f ε) (S \ A) μ)
    (hfull : Tendsto (fun ε => (∫ x in S, f ε x ∂μ) / scale ε) l (𝓝 L))
    (hrem : Tendsto (fun ε =>
      (∫ x in S \ A, f ε x ∂μ) / scale ε) l (𝓝 0)) :
    Tendsto (fun ε => (∫ x in A, f ε x ∂μ) / scale ε) l (𝓝 L) := by
  apply tendsto_normalized_setIntegral_of_union_remainder S A (S \ A) f scale L
    (by ext x; constructor
        · intro hx
          by_cases hxa : x ∈ A
          · exact Or.inl hxa
          · exact Or.inr ⟨hx, hxa⟩
        · intro hx
          rcases hx with hxa | hxr
          · exact hAS hxa
          · exact hxr.1)
    (by
      show MeasureTheory.AEDisjoint μ A (S \ A)
      change μ (A ∩ (S \ A)) = 0
      rw [show A ∩ (S \ A) = (∅ : Set α) by ext x; simp]
      exact measure_empty)
    (fun _ε => (hSmeas.diff hAmeas).nullMeasurableSet)
    hAint hRint hfull hrem


end
end VPSP.P2ActualPhysicalAllocationSubcellLimit20260925

#print axioms VPSP.P2ActualPhysicalAllocationSubcellLimit20260925.tendsto_normalized_setIntegral_of_subset
