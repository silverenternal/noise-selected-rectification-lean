import Research.NoiseSelectedRectification.P1FiniteDimensionalTubeJacobian
import Research.NoiseSelectedRectification.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
import Research.NoiseSelectedRectification.G2_2AffineSheetSkeleton20260923

/-!
# Explicit-chart COV consumer middleware

The canonical NSR-S COV consumer is tied to a source selected by the
strict-IFT construction.  This module states a separate, deliberately
minimal consumer contract for a chart supplied explicitly by an application.
It has no field referring to `localCOVCellSource`, a selected strict-IFT
source, a reciprocal-grid index, or `canonicalPhysicalRegion`.

This is middleware for square ambient change of variables only.  It does not
replace canonical physical allocation, canonical nonescape, intrinsic slice
charge, a normal/tangent product representation, or any NSR-S conclusion.
In particular an inhabitant of this structure is not evidence that its source
is equal to, contained in, or covers `canonicalPhysicalRegion`.
-/

namespace VPSP.G2_2ExplicitChartCOVConsumer20260924

open MeasureTheory Set
open VPSP.P1FiniteDimensionalTubeJacobian
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.P2NSRSFibreSkeleton
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924

noncomputable section

/-- The data needed by an ambient square-COV consumer when the chart and its
source are supplied explicitly by the application.  Applications may separately retain a local semantic guard connecting the
literal residual equation to their displayed stratum predicate. -/
structure ExplicitChartCOVConsumer (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] where
  source : Set E
  chart : E → E
  derivative : E → E →L[ℝ] E
  source_measurable : MeasurableSet source
  chart_injOn : Set.InjOn chart source
  chart_hasFDerivWithin : ∀ z ∈ source,
    HasFDerivWithinAt chart (derivative z) source z

namespace ExplicitChartCOVConsumer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Any Borel subcell of an explicit consumer source has Borel chart image. -/
theorem measurableSet_image {C : ExplicitChartCOVConsumer E}
    {cell : Set E} (hcell : MeasurableSet cell) (hsub : cell ⊆ C.source) :
    MeasurableSet (C.chart '' cell) := by
  exact measurable_image_of_fderivWithin hcell
    (fun z hz => (C.chart_hasFDerivWithin z (hsub hz)).mono hsub)
    (C.chart_injOn.mono hsub)

/-- The exact square change-of-variables identity for a Borel explicit-chart
subcell.  Its Jacobian remains the supplied ambient derivative. -/
theorem integralOn_image_eq_integralOn_abs_det_derivative_mul
    {C : ExplicitChartCOVConsumer E} {cell : Set E}
    (hcell : MeasurableSet cell) (hsub : cell ⊆ C.source) (g : E → ℝ) :
    ∫ z in C.chart '' cell, g z =
      ∫ z in cell, |(C.derivative z).det| * g (C.chart z) := by
  exact integralOn_image_eq_integralOn_abs_det_fderiv_mul C.chart C.derivative cell hcell
    (fun z hz => (C.chart_hasFDerivWithin z (hsub hz)).mono hsub)
    (C.chart_injOn.mono hsub) g

end ExplicitChartCOVConsumer

/-- The affine-sheet identity chart is an explicit global square-COV consumer.
Its source is all ambient points, and it is not the selected strict-IFT
source used in the canonical construction. -/
noncomputable def affineSheetIdentityExplicitConsumer :
    ExplicitChartCOVConsumer (NSRSAmbient 2) where
  source := Set.univ
  chart := id
  derivative := fun _ => ContinuousLinearMap.id ℝ (NSRSAmbient 2)
  source_measurable := MeasurableSet.univ
  chart_injOn := Set.injOn_id Set.univ
  chart_hasFDerivWithin := by
    intro z hz
    change HasFDerivWithinAt id (ContinuousLinearMap.id ℝ (NSRSAmbient 2)) Set.univ z
    exact (hasFDerivAt_id (𝕜 := ℝ) z).hasFDerivWithinAt

/-- The affine explicit consumer semantically recognizes the literal zero
fibre on its whole explicit source.  This statement uses the affine equation,
not a selected strict-IFT source. -/
theorem affineSheetIdentityExplicitConsumer_recognizes_zeroFibre (z : NSRSAmbient 2) :
    z ∈ affineSheetIdentityExplicitConsumer.source →
      (affineSheetNSRSSkeleton.forward z = affineSheetNSRSSkeleton.target ↔
        z ∈ affineSheetNSRSSkeleton.stratum ()) := by
  intro _
  exact affineSheetPlaneForward_eq_target_iff z

/-- A Borel affine subcell therefore has the identity-chart square COV
formula.  This is intentionally only an ambient formula: it neither supplies
canonical ownership nor identifies a `sliceCharge`. -/
theorem affineSheet_identity_explicitCOV
    {cell : Set (NSRSAmbient 2)} (hcell : MeasurableSet cell) (g : NSRSAmbient 2 → ℝ) :
    ∫ z in affineSheetIdentityExplicitConsumer.chart '' cell, g z =
      ∫ z in cell,
        |(affineSheetIdentityExplicitConsumer.derivative z).det| *
          g (affineSheetIdentityExplicitConsumer.chart z) := by
  apply ExplicitChartCOVConsumer.integralOn_image_eq_integralOn_abs_det_derivative_mul hcell
  intro z hz
  simp [affineSheetIdentityExplicitConsumer]

end
end VPSP.G2_2ExplicitChartCOVConsumer20260924

#print axioms VPSP.G2_2ExplicitChartCOVConsumer20260924.ExplicitChartCOVConsumer.measurableSet_image
#print axioms VPSP.G2_2ExplicitChartCOVConsumer20260924.ExplicitChartCOVConsumer.integralOn_image_eq_integralOn_abs_det_derivative_mul
#print axioms VPSP.G2_2ExplicitChartCOVConsumer20260924.affineSheetIdentityExplicitConsumer_recognizes_zeroFibre
#print axioms VPSP.G2_2ExplicitChartCOVConsumer20260924.affineSheet_identity_explicitCOV
