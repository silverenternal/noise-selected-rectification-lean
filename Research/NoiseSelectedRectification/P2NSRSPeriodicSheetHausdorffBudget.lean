import Research.NoiseSelectedRectification.P2NSRSPeriodicSheetParametrization
import Research.NoiseSelectedRectification.P2NSRSPeriodicBudgetReduction
import Research.NoiseSelectedRectification.P2NSRSPeriodicRootEnvelope
import Research.NoiseSelectedRectification.P2NSRSIntrinsicGqBudgetMass

/-!
# Hausdorff closure of the periodic sheet budget

This module closes the noncompact positive sheet gate using the literal
isometric parametrization, the live closed-grid `G_q` envelope, and the
project's actual Euclidean Hausdorff measure.  It does not substitute a
chart series or assume a coarea formula: the change of measure is the proved
pushforward identity for `periodicSheetParam`.
-/

namespace VPSP.P2NSRSPeriodicSheetHausdorffBudget

open Set MeasureTheory
open scoped ENNReal MeasureTheory
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSClosedGridTaylor
open VPSP.P2NSRSIntrinsicGqBudget
open VPSP.P2NSRSPeriodicBudgetReduction
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicSheetEnvelope
open VPSP.P2NSRSPeriodicSheetParametrization
open VPSP.P2NSRSPeriodicRootEnvelope

noncomputable section

/-- The literal sheet parameter is Borel, so the Hausdorff pushforward
identity can be used for the live `G_q` field. -/
theorem measurable_periodicSheetParam : Measurable periodicSheetParam :=
  periodicSheetParam_isometry.continuous.measurable

/-- The periodic sheet's actual closed-grid intrinsic `G_q` mass is finite.
The proof first rewrites the literal Hausdorff integral as the pushforward
integral along the isometric sheet parameter, then applies the proved
pointwise Gaussian envelope and the exact scalar Gaussian integrability
certificate. -/
theorem periodicSheetIntrinsicGqMass_ne_top (q : ℕ) :
    periodicSheetIntrinsicGqMass q ≠ ∞ := by
  let f : Plane → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
      periodicNSRSSkeleton_contDiff x)
  let C : ℝ := 1 + (108 : ℝ) ^ q + (54 : ℝ) ^ q + (162 : ℝ) ^ q
  have hf : Measurable f :=
    measurable_closedGridIntrinsicGqBudgetIntegrand q periodicNSRSSkeleton
      periodicNSRSSkeleton_contDiff
  have hpoint : ∀ s : ℝ, f (periodicSheetParam s) ≤
      ENNReal.ofReal (C * Real.exp (-(s ^ 2) / 2)) := by
    intro s
    apply ENNReal.ofReal_le_ofReal
    simpa [f, C, periodicSheetParam_eq_literalPoint] using
      periodicSheet_closedGridIntrinsicGq_le_gaussianEnvelope q s
  unfold periodicSheetIntrinsicGqMass closedGridIntrinsicGqStratumMass periodicStratumDim
  change (∫⁻ x in periodicPlaneStratum (Sum.inl ()), f x
      ∂ Measure.euclideanHausdorffMeasure 1) ≠ ∞
  rw [← map_euclideanHausdorffMeasure_periodicSheetParam, lintegral_map hf
    measurable_periodicSheetParam, euclideanHausdorffMeasure_one_real_eq_volume]
  have hle : (∫⁻ s : ℝ, f (periodicSheetParam s) ∂volume) ≤
      ∫⁻ s : ℝ, ENNReal.ofReal (C * Real.exp (-(s ^ 2) / 2)) ∂volume :=
    lintegral_mono hpoint
  intro htop
  apply lintegral_ofReal_periodicSheetGaussianEnvelope_ne_top q
  apply top_unique
  rw [← htop]
  exact hle

/-- The periodic mixed-codimension witness satisfies the full intrinsic
closed-grid `G_q` budget.  The noncompact one-dimensional sheet and the
countable zero-dimensional root family are closed by distinct actual
estimates, then joined only through the exact literal-stratum reduction. -/
theorem periodic_hasClosedGridIntrinsicGqBudget (q : ℕ) :
    HasClosedGridIntrinsicGqBudget q periodicNSRSSkeleton
      periodicNSRSSkeleton_contDiff periodicStratumDim :=
  periodic_hasClosedGridIntrinsicGqBudget_of_sheet_and_roots q
    (periodicSheetIntrinsicGqMass_ne_top q) (periodic_liveRootSeries_ne_top q)

end

end VPSP.P2NSRSPeriodicSheetHausdorffBudget

#print axioms VPSP.P2NSRSPeriodicSheetHausdorffBudget.periodicSheetIntrinsicGqMass_ne_top
#print axioms VPSP.P2NSRSPeriodicSheetHausdorffBudget.periodic_hasClosedGridIntrinsicGqBudget
