import Research.NoiseSelectedRectification.R7SelectedRootPhysicalOmittedTailSet20260923
import Research.NoiseSelectedRectification.R7PhysicalRawSquareBranchInterchange20260923

/-!
# R7 literal strict-tail physical Fubini atom

The actual physical omitted strict square tail is transported through the
normal skew coordinate and written as a product-Lebesgue iterated integral.
This is an exact finite-parameter identity.  It deliberately retains the
inner normal-coordinate integral: evaluating that integral into the
manuscript equation-(49) soft cutoff is a separate analytic bridge.
-/
namespace VPSP.R7PhysicalStrictTailFubiniAtom20260923

open MeasureTheory Set
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7SelectedRootPhysicalOmittedTailSet20260923
open VPSP.R7PhysicalRawSquareBranchInterchange20260923
open VPSP.R7FiniteTargetTaggedSquareBranches20260923
open VPSP.R7TargetBindDensityBridge20260923
noncomputable section

/-- The normal skew map preserves the literal strict square tail because its
first coordinate is exactly the physical root coordinate. -/
lemma preimage_r7SelectedRootPhysicalTail_r7NormalSkewMap
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    r7NormalSkewMap L beta ⁻¹' r7SelectedRootPhysicalTail T n =
      r7SelectedRootPhysicalTail T n := by
  ext z
  rfl

/-- Exact transport of the actual physical raw strict-tail mass to the target
joint-density law.  No null-set replacement or coordinate tail is used. -/
theorem scalarPhysicalRawMeasure_strictTail_eq_targetJointDensity
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    scalarPhysicalRawMeasure L beta (r7SelectedRootPhysicalTail T n) =
      ((volume.prod volume).withDensity
        (r7TargetJointDensity L beta Set.univ))
          (r7SelectedRootPhysicalTail T n) := by
  rw [← map_r7RawNormalWindow_eq_targetJointDensity L beta Set.univ MeasurableSet.univ]
  simp [VPSP.R7PhysicalSourceBindBridge20260923.r7SourceNormalWindow]
  change scalarPhysicalRawMeasure L beta (r7SelectedRootPhysicalTail T n) =
    Measure.map (r7NormalSkewMap L beta) (scalarPhysicalRawMeasure L beta)
      (r7SelectedRootPhysicalTail T n)
  rw [Measure.map_apply (measurable_r7NormalSkewMap L beta)
    (measurableSet_r7SelectedRootPhysicalTail T n)]
  rw [preimage_r7SelectedRootPhysicalTail_r7NormalSkewMap]

/-- The transported strict-tail mass has a literal two-stage Tonelli form.
The displayed integrand is the actual target joint density, with the strict
cutoff maintained as an indicator. -/
theorem scalarPhysicalRawMeasure_strictTail_eq_lintegral_prod
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    scalarPhysicalRawMeasure L beta (r7SelectedRootPhysicalTail T n) =
      ∫⁻ x : ℝ, ∫⁻ u : ℝ,
        if T n < x ^ 2 then r7TargetJointDensity L beta Set.univ (x, u) else 0 := by
  rw [scalarPhysicalRawMeasure_strictTail_eq_targetJointDensity]
  rw [withDensity_apply (r7TargetJointDensity L beta Set.univ)
    (measurableSet_r7SelectedRootPhysicalTail T n)]
  rw [← lintegral_indicator (measurableSet_r7SelectedRootPhysicalTail T n)]
  rw [lintegral_prod]
  · apply lintegral_congr
    intro x
    apply lintegral_congr
    intro u
    simp only [r7SelectedRootPhysicalTail, Set.mem_setOf_eq, Set.indicator_apply]
  · exact (measurable_r7TargetJointDensity L beta Set.univ MeasurableSet.univ).indicator
      (measurableSet_r7SelectedRootPhysicalTail T n) |>.aemeasurable

/-- In the Tonelli formula, the literal target density factors through the
square coordinate pointwise.  This is the exact remaining input needed to
replace the inner integral by a separately proved fibre-normalizer identity. -/
theorem scalarPhysicalRawMeasure_strictTail_eq_squareDensity_lintegral_prod
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    scalarPhysicalRawMeasure L beta (r7SelectedRootPhysicalTail T n) =
      ∫⁻ x : ℝ, ∫⁻ u : ℝ,
        if T n < x ^ 2 then r7TargetJointSquareDensity L beta Set.univ (x ^ 2) u else 0 := by
  rw [scalarPhysicalRawMeasure_strictTail_eq_lintegral_prod]
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro u
  rw [r7TargetJointDensity_eq_squareDensity]

end
end VPSP.R7PhysicalStrictTailFubiniAtom20260923

#print axioms VPSP.R7PhysicalStrictTailFubiniAtom20260923.preimage_r7SelectedRootPhysicalTail_r7NormalSkewMap
#print axioms VPSP.R7PhysicalStrictTailFubiniAtom20260923.scalarPhysicalRawMeasure_strictTail_eq_targetJointDensity
#print axioms VPSP.R7PhysicalStrictTailFubiniAtom20260923.scalarPhysicalRawMeasure_strictTail_eq_lintegral_prod
#print axioms VPSP.R7PhysicalStrictTailFubiniAtom20260923.scalarPhysicalRawMeasure_strictTail_eq_squareDensity_lintegral_prod
