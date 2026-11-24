import Research.NoiseSelectedRectification.N2SourcePhysicalAbsoluteContinuityRestriction20260926

/-!
# Composition and countable-union consumers for the N2 absolute-continuity gate

The source-to-physical nullity interface is often reached through an
intermediate chart or weighted reference measure.  This file records the
formal composition step and the two countable consumers needed for boundary
and a.e. handoffs.  No chart, Hausdorff, coarea, or density transport is
inferred here.
-/
namespace VPSP.N2SourcePhysicalAbsoluteContinuityComposition20260926

open Set MeasureTheory

/-- Absolute continuity composes through an intermediate reference measure.
This is the exact bridge needed when source `G_q` charge first passes through
a chart-side measure before reaching physical measure. -/
theorem absolutelyContinuous_transitive
    {X : Type*} [MeasurableSpace X]
    {μ₀ μ₁ μ₂ : Measure X}
    (h₁ : μ₁ ≪ μ₀) (h₂ : μ₂ ≪ μ₁) :
    μ₂ ≪ μ₀ := by
  exact h₂.trans h₁

/-- A source-a.e. identity remains valid for the physical measure whenever the
physical measure is absolutely continuous with respect to the source measure.
This is the function-level form of the nullity gate. -/
theorem ae_eq_transfer_of_absolutelyContinuous
    {X : Type*} [MeasurableSpace X] {Y : Type*}
    {μ ν : Measure X} (hνμ : ν ≪ μ)
    {f g : X → Y} (hfg : f =ᵐ[μ] g) :
    f =ᵐ[ν] g := by
  exact hνμ.ae_eq hfg

/-- Countably many source-null exceptional sets remain null for the physical
measure under one global absolute-continuity certificate. -/
theorem absolutelyContinuous_countable_iUnion_null
    {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} (hνμ : ν ≪ μ)
    {s : ℕ → Set X} (hs : ∀ i, μ (s i) = 0) :
    ν (⋃ i, s i) = 0 := by
  apply hνμ
  exact measure_iUnion_null hs

end VPSP.N2SourcePhysicalAbsoluteContinuityComposition20260926

#print axioms VPSP.N2SourcePhysicalAbsoluteContinuityComposition20260926.absolutelyContinuous_transitive
#print axioms VPSP.N2SourcePhysicalAbsoluteContinuityComposition20260926.ae_eq_transfer_of_absolutelyContinuous
#print axioms VPSP.N2SourcePhysicalAbsoluteContinuityComposition20260926.absolutelyContinuous_countable_iUnion_null
