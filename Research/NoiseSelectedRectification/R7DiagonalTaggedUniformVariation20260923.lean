import Research.NoiseSelectedRectification.R7DiagonalDoubleExhaustion20260923
import Research.NoiseSelectedRectification.R7TargetNormalWindowMeasureExhaustion20260923

/-!
# R7 diagonal tagged restriction-variation boundary

Setwise convergence of arbitrary finite probability measures does **not** by
itself imply total-variation convergence.  The R7 diagonal family has extra
structure: every approximant is a pushforward of a nested restriction of one
finite target measure.  This atom records the resulting uniform measurable-set
error bound.  It is the exact one-sided variation error for these submeasures.

This does not identify the tagged target with a posterior coordinate law, nor
does it supply an `L¹` density representation needed by
`physicalDensityTV`.
-/
namespace VPSP.R7DiagonalTaggedUniformVariation20260923

open Filter MeasureTheory Set Topology
open scoped ENNReal
open VPSP.R7DiagonalDoubleExhaustion20260923
open VPSP.R7TargetNormalWindowMeasureExhaustion20260923
open VPSP.R7NormalWindowTargetMassLimit20260923
open VPSP.R7TargetSquareAnnulusExhaustion20260923
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
noncomputable section

/-- The raw diagonal tagged approximant is dominated by the full raw tagged
measure.  This domination, absent from bare setwise convergence, is the extra
hypothesis that gives a uniform eventwise error bound. -/
theorem r7DiagonalTaggedMeasure_le_full (L beta : ℝ) (n : ℕ) :
    r7DiagonalTaggedMeasure L beta n ≤ r7FullTaggedTargetMeasure L beta := by
  unfold r7DiagonalTaggedMeasure r7FullTaggedTargetMeasure r7DiagonalTargetMeasure
    r7FullTargetMeasure r7TargetNormalWindowNatMeasure
  rw [r7TargetJointMeasure_normalWindowNat_eq_restrict_univ]
  exact Measure.map_mono
    (Measure.restrict_le_self.trans Measure.restrict_le_self)
    VPSP.R7FiniteJointWeightedTaggedSquareTransport20260923.measurable_squareSignJointMap

private theorem r7FullTaggedTargetMeasure_isFinite (L beta : ℝ) :
    IsFiniteMeasure (r7FullTaggedTargetMeasure L beta) := by
  unfold r7FullTaggedTargetMeasure r7FullTargetMeasure
  letI : IsFiniteMeasure (r7TargetJointMeasure L beta Set.univ) :=
    r7TargetJointMeasure_isFinite L beta Set.univ MeasurableSet.univ
  infer_instance

/-- The exact one-sided variation error for the dominated diagonal
submeasure.  Because the approximant is a submeasure, this is also the
supremal measurable-event discrepancy, but this file uses the directly
checkable mass expression rather than introducing a second TV convention. -/
noncomputable def r7DiagonalTaggedRestrictionError (L beta : ℝ) (n : ℕ) : ENNReal :=
  r7FullTaggedTargetMeasure L beta Set.univ - r7DiagonalTaggedMeasure L beta n Set.univ

/-- Every Borel tagged event has error bounded by the missing total mass.
This is uniform in the event, stronger than the prior pointwise setwise
statement. -/
theorem r7DiagonalTagged_event_error_le_restrictionError
    (L beta : ℝ) (n : ℕ) (s : Set ((ℝ × ℝ) × ℝ)) (hs : MeasurableSet s) :
    r7FullTaggedTargetMeasure L beta s - r7DiagonalTaggedMeasure L beta n s ≤
      r7DiagonalTaggedRestrictionError L beta n := by
  let μ : Measure ((ℝ × ℝ) × ℝ) := r7FullTaggedTargetMeasure L beta
  let ν : Measure ((ℝ × ℝ) × ℝ) := r7DiagonalTaggedMeasure L beta n
  have hle : ν ≤ μ := r7DiagonalTaggedMeasure_le_full L beta n
  letI : IsFiniteMeasure μ := r7FullTaggedTargetMeasure_isFinite L beta
  letI : IsFiniteMeasure ν := isFiniteMeasure_of_le μ hle
  change μ s - ν s ≤ μ Set.univ - ν Set.univ
  rw [← Measure.sub_apply hs hle, ← Measure.sub_apply MeasurableSet.univ hle]
  exact MeasureTheory.measure_mono (Set.subset_univ s)

/-- The uniform restriction error tends to zero.  This is the strongest
measure-level convergence certified by the current diagonal construction. -/
theorem tendsto_r7DiagonalTaggedRestrictionError_zero (L beta : ℝ) :
    Tendsto (r7DiagonalTaggedRestrictionError L beta) atTop (𝓝 0) := by
  have hfinite : r7FullTaggedTargetMeasure L beta Set.univ ≠ ∞ := by
    letI : IsFiniteMeasure (r7FullTaggedTargetMeasure L beta) :=
      r7FullTaggedTargetMeasure_isFinite L beta
    exact measure_ne_top _ _
  have hmass := tendsto_r7DiagonalTaggedMeasure_mass L beta
  unfold r7DiagonalTaggedRestrictionError
  have hconst : Tendsto (fun _ : ℕ => r7FullTaggedTargetMeasure L beta Set.univ)
      atTop (𝓝 (r7FullTaggedTargetMeasure L beta Set.univ)) := tendsto_const_nhds
  have hsub := ENNReal.Tendsto.sub hconst hmass (Or.inl hfinite)
  simpa using hsub

end
end VPSP.R7DiagonalTaggedUniformVariation20260923

#print axioms VPSP.R7DiagonalTaggedUniformVariation20260923.r7DiagonalTaggedMeasure_le_full
#print axioms VPSP.R7DiagonalTaggedUniformVariation20260923.r7DiagonalTagged_event_error_le_restrictionError
#print axioms VPSP.R7DiagonalTaggedUniformVariation20260923.tendsto_r7DiagonalTaggedRestrictionError_zero
