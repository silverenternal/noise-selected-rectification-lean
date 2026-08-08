import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionAmbientLaw
import Research.NoiseSelectedRectification.P1EscapingPosteriorMeasureTightness

/-!
# Publication-level theorem package for the periodic P1 witness

This module does not prove the general P1 theorem.  It collects the already
proved, finite-noise posterior-law facts for one concrete nonlinear forward
map into stable theorem entry points suitable for paper auditing:

* the zero fibre is a nonproper codimension-one sheet plus a countable family
  of codimension-two isolated branches;
* the actual normalized posterior selects the codimension-one sheet;
* the full finite-noise posterior laws converge both in the collapsed
  normal-rescaled state and in the original ambient state;
* the companion escaping example supplies genuine probability-measure
  non-tightness for the sharpness discussion.
-/

namespace VPSP.P1PeriodicMixedCodimensionPublicationTheorem

open Filter MeasureTheory Set Topology

open VPSP.P1EscapingPosteriorMeasureTightness
open VPSP.P1PeriodicMixedCodimensionAmbientLaw
open VPSP.P1PeriodicMixedCodimensionFullRescaledLaw
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1PeriodicMixedCodimensionRescaledSheet
open VPSP.P1PeriodicMixedCodimensionSelection
open VPSP.P1PeriodicMixedCodimensionWitness

noncomputable section

/-- **Concrete positive P1 theorem package.**  For the smooth map
`F(x,y) = (y sin(pi x), y(y-1))`, the zero fibre is explicitly nonproper and
mixed-codimensional, and the actual Gaussian residual posterior has both the
selection and posterior-law limits used in the P1 manuscript route.

This theorem is intentionally a conjunction of named, separately proved
claims.  It is a stable citation point, not a replacement for the still-open
general countably clean P1 theorem. -/
theorem periodic_mixed_codimension_positive_package :
    (∀ z : ℝ × ℝ,
      periodicMixedForward z = (0, 0) ↔
        z.2 = 0 ∨ ∃ n : ℤ, z = periodicIsolatedPoint n) ∧
    (∀ {delta : ℝ}, 0 < delta →
      Tendsto
        (fun epsilon : ℝ =>
          ∫ x in (periodicSheetNormalTube delta)ᶜ,
            periodicPosteriorWeight epsilon x ∂volume)
        (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
    VPSP.P1StratifiedTaggedPosteriorLaw.BoundedLipschitzConverges
      periodicCollapsedRescaledSheetMeasure periodicSheetRescaledLimitMeasure ∧
    VPSP.P1StratifiedTaggedPosteriorLaw.BoundedLipschitzConverges
      periodicPosteriorMeasure periodicAmbientLimitMeasure ∧
    (∀ epsilon : ℝ, IsProbabilityMeasure (periodicPosteriorMeasure epsilon)) ∧
    (∀ epsilon : ℝ, IsProbabilityMeasure (periodicCollapsedRescaledSheetMeasure epsilon)) ∧
    IsProbabilityMeasure periodicSheetRescaledLimitMeasure ∧
    IsProbabilityMeasure periodicAmbientLimitMeasure := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    exact periodicMixedForward_eq_zero_iff z
  · intro delta hdelta
    exact periodicPosteriorWeight_sheetNormalTube_compl_mass_tendsto_zero hdelta
  · exact periodicCollapsedRescaledSheetMeasure_boundedLipschitzConverges
  · exact periodicPosteriorMeasure_boundedLipschitzConverges_periodicAmbientLimit
  · intro epsilon
    exact periodicPosteriorMeasure_isProbability epsilon
  · intro epsilon
    exact periodicCollapsedRescaledSheetMeasure_isProbability epsilon
  · exact periodicSheetRescaledLimitMeasure_isProbability
  · exact periodicAmbientLimitMeasure_isProbability

/-- **Sharpness package for P1 tightness.**  The escaping construction is a
sequence of genuine probability measures and is not tight.  Hence branchwise
local clean asymptotics cannot replace a global tightness or complexity
condition in any credible P1 theorem. -/
theorem escaping_probability_non_tight_sharpness_package :
    (∀ N : ℕ, IsProbabilityMeasure (escapingPosteriorSequence N)) ∧
      ¬ IsTightMeasureSet (Set.range escapingPosteriorSequence) := by
  exact ⟨escapingPosteriorSequence_isProbability,
    not_isTightMeasureSet_range_escapingPosteriorSequence⟩

end

end VPSP.P1PeriodicMixedCodimensionPublicationTheorem

#print axioms
  VPSP.P1PeriodicMixedCodimensionPublicationTheorem.periodic_mixed_codimension_positive_package
#print axioms
  VPSP.P1PeriodicMixedCodimensionPublicationTheorem.escaping_probability_non_tight_sharpness_package
