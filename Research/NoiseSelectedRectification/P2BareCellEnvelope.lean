import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Bare summable cell envelopes are equivalent to finite mass

This tests one precise interpretation of the G1 comparator. There are no
geometric constraints on the envelopes, so their existence is equivalent to
integrability on the covered domain. This is not an NSR-S physical tail theorem.
-/

namespace VPSP.P2BareCellEnvelope

open MeasureTheory Set
open scoped ENNReal

variable {X I : Type*} [MeasurableSpace X] [Countable I]

/-- An unrestricted measurable envelope on each cell, with finite total mass.
This definition has no physical-chart or small-noise requirement. -/
def HasSummableCellEnvelope (μ : Measure X) (C : I → Set X) (g : X → ℝ≥0∞) : Prop :=
  ∃ e : I → X → ℝ≥0∞,
    (∀ i, AEMeasurable (e i) (μ.restrict (C i))) ∧
    (∀ i, g ≤ᵐ[μ.restrict (C i)] e i) ∧
    (∑' i, ∫⁻ x in C i, e i x ∂μ) < ∞

/-- Bare envelope summability cannot be strictly separated from finite
intrinsic mass on a countable measurable disjoint partition. -/
theorem hasSummableCellEnvelope_iff_lintegral_iUnion_lt_top
    (μ : Measure X) (C : I → Set X) (g : X → ℝ≥0∞)
    (hC : ∀ i, MeasurableSet (C i))
    (hdisj : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hg : AEMeasurable g μ) :
    HasSummableCellEnvelope μ C g ↔ (∫⁻ x in ⋃ i, C i, g x ∂μ) < ∞ := by
  rw [lintegral_iUnion hC hdisj g]
  constructor
  · rintro ⟨e, _, hdom, hfinite⟩
    exact lt_of_le_of_lt
      (ENNReal.tsum_le_tsum (fun i => lintegral_mono_ae (hdom i))) hfinite
  · intro hfinite
    exact ⟨fun _ => g, fun _ => hg.restrict, fun _ => Filter.EventuallyLE.rfl, hfinite⟩

/-- The same equivalence on a named domain keeps coverage explicit. -/
theorem hasSummableCellEnvelope_iff_lintegral_domain_lt_top
    (μ : Measure X) (C : I → Set X) (g : X → ℝ≥0∞) (s : Set X)
    (hC : ∀ i, MeasurableSet (C i))
    (hdisj : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hcover : (⋃ i, C i) = s) (hg : AEMeasurable g μ) :
    HasSummableCellEnvelope μ C g ↔ (∫⁻ x in s, g x ∂μ) < ∞ := by
  rw [← hcover]
  exact hasSummableCellEnvelope_iff_lintegral_iUnion_lt_top μ C g hC hdisj hg

end VPSP.P2BareCellEnvelope

#print axioms VPSP.P2BareCellEnvelope.hasSummableCellEnvelope_iff_lintegral_iUnion_lt_top
#print axioms VPSP.P2BareCellEnvelope.hasSummableCellEnvelope_iff_lintegral_domain_lt_top
