import Research.NoiseSelectedRectification.G2_2ExplicitChartCOVConsumer20260924
import Research.NoiseSelectedRectification.G2_2AffinePhysicalRectangle20260923
import Research.NoiseSelectedRectification.P2NSRSPeriodicP1Calibration

/-!
# Affine explicit-COV / raw-coordinate bridge

This module gives the earliest literal bridge available between the explicit
ambient identity COV consumer and the raw affine rectangle calculation.  It
only transports a displayed raw rectangle and density into the Euclidean
ambient through the globally invertible affine product coordinate.  It does
not identify ambient Haar measure with product Lebesgue measure in that
coordinate, and does not identify the displayed density with a live
`frozenHaarPulledProductDensity` or any canonical `sliceCharge`.
-/

namespace VPSP.G2_2AffineExplicitRawCoordinateBridge20260924

open MeasureTheory Set
open scoped ENNReal
open VPSP.G2_2ExplicitChartCOVConsumer20260924
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffinePhysicalRectangle20260923
open VPSP.G2_2AffineCoupledNormalEnvelope20260923

noncomputable section

/-- Swapping two real coordinates preserves the declared product Lebesgue
measure. -/
theorem measurePreserving_affineCoordinateSwap_product :
    MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ)
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) := by
  refine ⟨measurable_swap, ?_⟩
  exact MeasureTheory.Measure.prod_swap

/-- The same coordinate swap preserves the ambiently named volume on
`ℝ × ℝ`; this merely rewrites product volume explicitly. -/
theorem measurePreserving_affineCoordinateSwap :
    MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
  simpa only [← Measure.volume_eq_prod] using
    measurePreserving_affineCoordinateSwap_product

/-- The explicit inverse from displayed `(normal,tangent)` coordinates to the
Euclidean ambient preserves Lebesgue volume.  This is a coordinate-measure
fact; it remains independent of the selected strict-IFT source. -/
theorem measurePreserving_affineSheetGlobalProductCoordinateInv :
    MeasurePreserving affineSheetGlobalProductCoordinateInv volume volume := by
  have hcomp := VPSP.P2NSRSPeriodicP1Calibration.measurePreserving_pairToPlane.comp
    measurePreserving_affineCoordinateSwap
  have heq : pairToPlane ∘ (Prod.swap : ℝ × ℝ → ℝ × ℝ) =
      affineSheetGlobalProductCoordinateInv := by
    funext p
    rfl
  rw [heq] at hcomp
  exact hcomp

/-- The raw coupled affine density, displayed on the actual Euclidean ambient
through the explicit global normal/tangent coordinate. -/
def affineExplicitRawDensity (z : NSRSAmbient 2) : ℝ≥0∞ :=
  affineCoupledDensity (affineSheetGlobalProductCoordinate z).1
    (affineSheetGlobalProductCoordinate z).2

/-- The literal ambient pullback of the raw normal-by-tangent rectangle. -/
def affineExplicitRawRectangle (R S : ℝ) : Set (NSRSAmbient 2) :=
  affineSheetGlobalProductCoordinate ⁻¹' affinePhysicalRectangle R S

/-- The global product coordinate is continuous, hence Borel measurable. -/
theorem continuous_affineSheetGlobalProductCoordinate :
    Continuous affineSheetGlobalProductCoordinate := by
  exact (continuous_snd.comp continuous_planeToPair).prodMk
    (continuous_fst.comp continuous_planeToPair)

theorem measurable_affineExplicitRawRectangle (R S : ℝ) :
    MeasurableSet (affineExplicitRawRectangle R S) := by
  exact (measurableSet_Icc.prod measurableSet_Icc).preimage
    continuous_affineSheetGlobalProductCoordinate.measurable

/-- The explicit inverse carries the declared raw rectangle exactly onto its
ambient pullback.  This is a coordinate-set identity, before any measure or
canonical-allocation transport. -/
theorem affineExplicitRawRectangle_eq_globalInv_image (R S : ℝ) :
    affineExplicitRawRectangle R S =
      affineSheetGlobalProductCoordinateInv '' affinePhysicalRectangle R S := by
  ext z
  constructor
  · intro hz
    refine ⟨affineSheetGlobalProductCoordinate z, hz, ?_⟩
    exact affineSheetGlobalProductCoordinate_left_inv z
  · rintro ⟨p, hp, rfl⟩
    change affineSheetGlobalProductCoordinate
      (affineSheetGlobalProductCoordinateInv p) ∈ affinePhysicalRectangle R S
    simpa [affineSheetGlobalProductCoordinate_right_inv p] using hp

/-- On the ambient pullback cell, the displayed density is literally the raw
coupled density evaluated at the displayed normal/tangent coordinate. -/
theorem affineExplicitRawDensity_apply (z : NSRSAmbient 2) :
    affineExplicitRawDensity z = affineCoupledDensity
      (affineSheetGlobalProductCoordinate z).1
      (affineSheetGlobalProductCoordinate z).2 := rfl

/-- The explicit identity-chart consumer supplies its exact ambient square-COV
identity for every raw-coordinate rectangle pullback.  The formula is about
ambient Lebesgue integration of a caller-supplied real integrand; it does not
claim a product-Haar, density, or charge transport. -/
theorem affineExplicitRawRectangle_identity_explicitCOV
    (R S : ℝ) (g : NSRSAmbient 2 → ℝ) :
    ∫ z in affineSheetIdentityExplicitConsumer.chart '' affineExplicitRawRectangle R S, g z =
      ∫ z in affineExplicitRawRectangle R S,
        |(affineSheetIdentityExplicitConsumer.derivative z).det| *
          g (affineSheetIdentityExplicitConsumer.chart z) := by
  exact affineSheet_identity_explicitCOV
    (measurable_affineExplicitRawRectangle R S) g

end
end VPSP.G2_2AffineExplicitRawCoordinateBridge20260924

#print axioms VPSP.G2_2AffineExplicitRawCoordinateBridge20260924.measurePreserving_affineCoordinateSwap_product
#print axioms VPSP.G2_2AffineExplicitRawCoordinateBridge20260924.measurePreserving_affineCoordinateSwap
#print axioms VPSP.G2_2AffineExplicitRawCoordinateBridge20260924.measurePreserving_affineSheetGlobalProductCoordinateInv
#print axioms VPSP.G2_2AffineExplicitRawCoordinateBridge20260924.continuous_affineSheetGlobalProductCoordinate
#print axioms VPSP.G2_2AffineExplicitRawCoordinateBridge20260924.measurable_affineExplicitRawRectangle
#print axioms VPSP.G2_2AffineExplicitRawCoordinateBridge20260924.affineExplicitRawRectangle_eq_globalInv_image
#print axioms VPSP.G2_2AffineExplicitRawCoordinateBridge20260924.affineExplicitRawDensity_apply
#print axioms VPSP.G2_2AffineExplicitRawCoordinateBridge20260924.affineExplicitRawRectangle_identity_explicitCOV
