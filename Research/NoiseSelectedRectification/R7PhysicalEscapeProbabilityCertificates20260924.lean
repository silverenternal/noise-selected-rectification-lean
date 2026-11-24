import Mathlib
import Research.NoiseSelectedRectification.R7PhysicalEscapeL1Interface20260924
import Research.NoiseSelectedRectification.R7SelectedRootConditionalCandidateTV20260923
import Research.NoiseSelectedRectification.R7FixedReferenceSignedVariationBridge20260924
import Research.NoiseSelectedRectification.R7NormalizedFiniteWindowTransport20260923

/-!
# Probability certificates for the R7 physical escape densities

The literal real densities in `R7PhysicalEscapeL1Interface20260924` are the
`toReal` forms of two ENNReal densities over one moving escape reference.
This module proves that both are probability densities, and that their exact
`ENNReal.ofReal` density measures are probability measures.  The proof uses
the already checked identification with measurable pushforwards of the full
physical posterior and the positive-head selected candidate.

No event-supremum total-variation identity is asserted here.
-/

namespace VPSP.R7PhysicalEscapeProbabilityCertificates20260924

open MeasureTheory Set
open scoped ENNReal
open VPSP.R7ConventionalEscapeCoordinateReference20260924
open VPSP.R7EscapeNormalMarginalFubini20260924
open VPSP.R7GlobalLogEscapeCOV20260924
open VPSP.R7AEInverseFactor20260924
open VPSP.R7CriticalFullPosteriorEscapeDensity20260924
open VPSP.R7PhysicalSelectedCandidateEscapeDensity20260924
open VPSP.R7SelectedRootConditionalCandidateTV20260923
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7SelectedRootPhysicalHeadCandidate20260923
open VPSP.R7SelectedRootTaggedCandidateDensity20260923
open VPSP.R7SelectedRootTaggedRestrictionTransport20260923
open VPSP.R7FixedReferenceSignedVariationBridge20260924
open VPSP.R7NormalizedFiniteWindowTransport20260923

noncomputable section

/-- A probability-density certificate relative to an arbitrary literal
reference measure. -/
structure ReferenceProbabilityDensityCertificate
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : X → ℝ) : Prop where
  integrable : Integrable p μ
  nonneg : ∀ x, 0 ≤ p x
  integral_eq_one : (∫ x, p x ∂μ) = 1

/-- A measurable ENNReal density whose `withDensity` measure is a probability
measure gives a probability certificate for its exact `toReal` density. -/
theorem toReal_probabilityDensityCertificate_of_withDensity
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ENNReal)
    (hf : Measurable f) (hprob : IsProbabilityMeasure (μ.withDensity f)) :
    ReferenceProbabilityDensityCertificate μ (fun x => (f x).toReal) := by
  have hmass : ∫⁻ x, f x ∂μ = 1 := by
    calc
      ∫⁻ x, f x ∂μ = (μ.withDensity f) Set.univ := by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ = 1 := hprob.measure_univ
  have hfinite : ∫⁻ x, f x ∂μ ≠ ∞ := by simp [hmass]
  have hae : ∀ᵐ x ∂μ, f x < ∞ := ae_lt_top hf hfinite
  refine ⟨integrable_toReal_of_lintegral_ne_top hf.aemeasurable hfinite,
    fun x => ENNReal.toReal_nonneg, ?_⟩
  rw [integral_toReal hf.aemeasurable hae, hmass]
  norm_num

/-- A relative probability-density certificate induces Mathlib's literal
probability-measure predicate for the real-density `withDensity` object used
by the fixed-reference signed-variation interface. -/
theorem realDensityMeasure_isProbabilityMeasure_of_certificate
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : X → ℝ}
    (hp : ReferenceProbabilityDensityCertificate μ p) :
    IsProbabilityMeasure (realDensityMeasure μ p) := by
  rw [isProbabilityMeasure_iff]
  change (μ.withDensity fun x => ENNReal.ofReal (p x)) Set.univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hp.integrable
    (Filter.Eventually.of_forall hp.nonneg), hp.integral_eq_one]
  norm_num

/-- The exact ENNReal full-posterior escape density measure is a probability
measure for every positive escape scale. -/
theorem fullEscapeWithDensity_isProbabilityMeasure
    (L beta A : ℝ) (hA : 0 < A) :
    IsProbabilityMeasure
      ((escapePositiveReference.withDensity (escapeSquareLogDensity A)).withDensity
        (escapeInverseDensity A (taggedNormalMarginal (D L beta)))) := by
  rw [← escapeProjected_physicalPosterior_eq_escapeInverseDensity L beta A hA,
    escapeProjected_r7PhysicalToTagged_eq_map_composite]
  letI : IsProbabilityMeasure (scalarPhysicalPosteriorMeasure L beta) :=
    ⟨scalarPhysicalPosteriorMeasure_univ L beta⟩
  exact Measure.isProbabilityMeasure_map
    (measurable_escapeMap_r7PhysicalToTaggedMap L beta A).aemeasurable

/-- The exact ENNReal selected-candidate escape density measure is a
probability measure under the same positive-head premise used by the physical
escape interface. -/
theorem selectedEscapeWithDensity_isProbabilityMeasure
    (L beta A : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (hA : 0 < A) (hhead : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n) :
    IsProbabilityMeasure
      ((escapePositiveReference.withDensity (escapeSquareLogDensity A)).withDensity
        (escapeInverseDensity A (taggedNormalMarginal (Q L beta T n)))) := by
  rw [← escapeProjected_physicalSelectedCandidate_eq_escapeInverseDensity
    L beta A T n hhead hA, escapeProjected_r7PhysicalToTagged_eq_map_composite]
  letI : IsProbabilityMeasure (r7SelectedRootPhysicalCandidateMeasure L beta T n) :=
    r7SelectedRootPhysicalCandidateMeasure_isProbabilityMeasure L beta T n hhead
  exact Measure.isProbabilityMeasure_map
    (measurable_escapeMap_r7PhysicalToTaggedMap L beta A).aemeasurable

/-- The first real density occurring in `escapeDensityTV_le_physicalDensityTV`
is a probability density relative to its exact moving escape reference. -/
theorem fullEscapeRealDensityCertificate
    (L beta A : ℝ) (hA : 0 < A) :
    ReferenceProbabilityDensityCertificate
      (escapePositiveReference.withDensity (escapeSquareLogDensity A))
      (fun z => (escapeInverseDensity A
        (taggedNormalMarginal (D L beta)) z).toReal) := by
  apply toReal_probabilityDensityCertificate_of_withDensity
  · exact measurable_escapeInverseDensity A
      (measurable_taggedNormalMarginal _ (measD L beta))
  · exact fullEscapeWithDensity_isProbabilityMeasure L beta A hA

/-- The second real density occurring in `escapeDensityTV_le_physicalDensityTV`
is a probability density relative to the same moving escape reference. -/
theorem selectedEscapeRealDensityCertificate
    (L beta A : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (hA : 0 < A) (hhead : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n) :
    ReferenceProbabilityDensityCertificate
      (escapePositiveReference.withDensity (escapeSquareLogDensity A))
      (fun z => (escapeInverseDensity A
        (taggedNormalMarginal (Q L beta T n)) z).toReal) := by
  apply toReal_probabilityDensityCertificate_of_withDensity
  · exact measurable_escapeInverseDensity A
      (measurable_taggedNormalMarginal _ (measurable_Q L beta T n))
  · exact selectedEscapeWithDensity_isProbabilityMeasure L beta A T n hA hhead

/-- The real-density measure attached to the first literal R7 escape density
is a probability measure. -/
theorem fullEscapeRealDensityMeasure_isProbabilityMeasure
    (L beta A : ℝ) (hA : 0 < A) :
    IsProbabilityMeasure
      (realDensityMeasure
        (escapePositiveReference.withDensity (escapeSquareLogDensity A))
        (fun z => (escapeInverseDensity A
          (taggedNormalMarginal (D L beta)) z).toReal)) := by
  exact realDensityMeasure_isProbabilityMeasure_of_certificate
    (fullEscapeRealDensityCertificate L beta A hA)

/-- The real-density measure attached to the second literal R7 escape density
is a probability measure under the exact positive-head premise. -/
theorem selectedEscapeRealDensityMeasure_isProbabilityMeasure
    (L beta A : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (hA : 0 < A) (hhead : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n) :
    IsProbabilityMeasure
      (realDensityMeasure
        (escapePositiveReference.withDensity (escapeSquareLogDensity A))
        (fun z => (escapeInverseDensity A
          (taggedNormalMarginal (Q L beta T n)) z).toReal)) := by
  exact realDensityMeasure_isProbabilityMeasure_of_certificate
    (selectedEscapeRealDensityCertificate L beta A T n hA hhead)

/-- The two real functions compared by the literal physical escape `L¹`
interface are simultaneously probability densities over its one exact
moving reference measure. -/
theorem escapeRealDensity_probabilityCertificates
    (L beta A : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (hA : 0 < A) (hhead : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n) :
    ReferenceProbabilityDensityCertificate
        (escapePositiveReference.withDensity (escapeSquareLogDensity A))
        (fun z => (escapeInverseDensity A
          (taggedNormalMarginal (D L beta)) z).toReal) ∧
      ReferenceProbabilityDensityCertificate
        (escapePositiveReference.withDensity (escapeSquareLogDensity A))
        (fun z => (escapeInverseDensity A
          (taggedNormalMarginal (Q L beta T n)) z).toReal) :=
  ⟨fullEscapeRealDensityCertificate L beta A hA,
    selectedEscapeRealDensityCertificate L beta A T n hA hhead⟩

/-- The positive measures generated from both exact real densities in the
physical escape `L¹` interface are simultaneously probability measures. -/
theorem escapeRealDensityMeasures_areProbability
    (L beta A : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (hA : 0 < A) (hhead : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n) :
    IsProbabilityMeasure
        (realDensityMeasure
          (escapePositiveReference.withDensity (escapeSquareLogDensity A))
          (fun z => (escapeInverseDensity A
            (taggedNormalMarginal (D L beta)) z).toReal)) ∧
      IsProbabilityMeasure
        (realDensityMeasure
          (escapePositiveReference.withDensity (escapeSquareLogDensity A))
          (fun z => (escapeInverseDensity A
            (taggedNormalMarginal (Q L beta T n)) z).toReal)) :=
  ⟨fullEscapeRealDensityMeasure_isProbabilityMeasure L beta A hA,
    selectedEscapeRealDensityMeasure_isProbabilityMeasure L beta A T n hA hhead⟩

#print axioms toReal_probabilityDensityCertificate_of_withDensity
#print axioms realDensityMeasure_isProbabilityMeasure_of_certificate
#print axioms fullEscapeWithDensity_isProbabilityMeasure
#print axioms selectedEscapeWithDensity_isProbabilityMeasure
#print axioms fullEscapeRealDensityCertificate
#print axioms selectedEscapeRealDensityCertificate
#print axioms fullEscapeRealDensityMeasure_isProbabilityMeasure
#print axioms selectedEscapeRealDensityMeasure_isProbabilityMeasure
#print axioms escapeRealDensity_probabilityCertificates
#print axioms escapeRealDensityMeasures_areProbability

end

end VPSP.R7PhysicalEscapeProbabilityCertificates20260924
