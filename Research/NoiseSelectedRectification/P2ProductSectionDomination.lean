import Research.NoiseSelectedRectification.P2ProductRectangleLintegral

/-!
# Section-controlled product domination

This file is deliberately independent of the NSR-S allocation machinery.  It
records the Tonelli calculation available once a product-coordinate piece has
been redistributed into a selected normal window and one tangent base set.
It does not assert that an arbitrary Borel subcell has that form.
-/

namespace VPSP.P2ProductSectionDomination

open MeasureTheory Set
open scoped ENNReal
open VPSP.P2ProductRectangleLintegral

noncomputable section

/-- A nonnegative product weight on a section-controlled subcell is bounded
by the product integral of an envelope on its normal window and base tangent
set.  The crucial premise is `hsub`: it is the result of a redistribution
into `N ×ˢ T0`, and is not implied by Borelness alone. -/
theorem lintegral_sectionControlled_le_productEnvelope
    {A T : Type*} [MeasurableSpace A] [MeasurableSpace T]
    {μ : Measure A} {ν : Measure T} [SFinite μ] [SFinite ν]
    (B : Set (A × T)) (N : Set A) (T0 : Set T)
    (hN : MeasurableSet N) (hT0 : MeasurableSet T0)
    (hsub : B ⊆ N ×ˢ T0)
    (W : A × T → ℝ≥0∞) (normalEnvelope : A → ℝ≥0∞)
    (baseWeight : T → ℝ≥0∞)
    (hW : ∀ p ∈ N ×ˢ T0,
      W p ≤ normalEnvelope p.1 * baseWeight p.2)
    (hnormal : Measurable normalEnvelope)
    (hbase : Measurable baseWeight) :
    ∫⁻ p in B, W p ∂(μ.prod ν) ≤
      (∫⁻ a in N, normalEnvelope a ∂μ) *
        (∫⁻ t in T0, baseWeight t ∂ν) := by
  let R : Set (A × T) := N ×ˢ T0
  have hmeasure : (μ.prod ν).restrict B ≤ (μ.prod ν).restrict R := by
    exact Measure.restrict_mono hsub le_rfl
  have henvelope : Measurable (fun p : A × T =>
      normalEnvelope p.1 * baseWeight p.2) :=
    (hnormal.comp measurable_fst).mul (hbase.comp measurable_snd)
  calc
    ∫⁻ p in B, W p ∂(μ.prod ν) ≤ ∫⁻ p in R, W p ∂(μ.prod ν) := by
      exact lintegral_mono' hmeasure le_rfl
    _ ≤ ∫⁻ p in R, normalEnvelope p.1 * baseWeight p.2 ∂(μ.prod ν) := by
      exact setLIntegral_mono henvelope hW
    _ = (∫⁻ a in N, normalEnvelope a ∂μ) *
          (∫⁻ t in T0, baseWeight t ∂ν) := by
      exact lintegral_prod_rectangle_mul hN hT0 hnormal.aemeasurable hbase.aemeasurable

/-- The domination calculation needs a full normal-window-to-base-set
containment.  An empty chosen base section makes this impossible for a
positive-mass coordinate set, which is why this theorem intentionally cannot
be specialized to arbitrary Borel subcells. -/
theorem empty_baseSection_forces_empty_of_sectionControlled
    {A T : Type*} (B : Set (A × T)) (N : Set A) (T0 : Set T)
    (hsub : B ⊆ N ×ˢ T0) (hT0 : T0 = ∅) : B = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty]
  rintro ⟨p, hp⟩
  have : p.2 ∈ T0 := (hsub hp).2
  simp [hT0] at this

end
end VPSP.P2ProductSectionDomination

#print axioms VPSP.P2ProductSectionDomination.lintegral_sectionControlled_le_productEnvelope
#print axioms VPSP.P2ProductSectionDomination.empty_baseSection_forces_empty_of_sectionControlled
