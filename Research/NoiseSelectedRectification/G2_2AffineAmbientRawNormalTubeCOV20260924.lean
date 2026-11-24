import Research.NoiseSelectedRectification.G2_2AffineExplicitRawCoordinateBridge20260924
import Research.NoiseSelectedRectification.G2_2AffinePhysicalRectangleSliceCharge20260923

/-!
# Ambient affine raw normal-tube COV

This atom moves the concrete affine coupled normal/tangent rectangle from its
literal product coordinates into the named Euclidean ambient.  It proves the
exact Lebesgue mass identity using the explicitly measure-preserving global
coordinate inverse, then imports the already proved same-rectangle normal
factor times zero-normal-section charge bound.

This is an ambient raw-coordinate certificate.  It does not identify this
rectangle with a selected strict-IFT source, a cross-indexed canonical child,
a frozen-Haar density, or the NSR-S `sliceCharge` produced by a canonical
allocation.
-/

namespace VPSP.G2_2AffineAmbientRawNormalTubeCOV20260924

open MeasureTheory Set
open scoped ENNReal
open VPSP.G2_2AffineExplicitRawCoordinateBridge20260924
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffinePhysicalRectangle20260923
open VPSP.G2_2AffinePhysicalRectangleSliceCharge20260923
open VPSP.G2_2AffineCoupledNormalEnvelope20260923

noncomputable section

/-- The displayed coupled density is Borel measurable in literal product
coordinates. -/
theorem measurable_affineCoupledDensity :
    Measurable (fun p : ℝ × ℝ => affineCoupledDensity p.1 p.2) := by
  unfold affineCoupledDensity
  apply Measurable.ennreal_ofReal
  apply (Real.continuous_exp.comp ?_).measurable
  fun_prop

/-- Its displayed ambient pullback is Borel measurable. -/
theorem measurable_affineExplicitRawDensity : Measurable affineExplicitRawDensity := by
  rw [show affineExplicitRawDensity =
    (fun p : ℝ × ℝ => affineCoupledDensity p.1 p.2) ∘ affineSheetGlobalProductCoordinate by rfl]
  exact measurable_affineCoupledDensity.comp continuous_affineSheetGlobalProductCoordinate.measurable

/-- Pulling the ambient raw rectangle and its density back through the global
coordinate inverse gives exactly the declared product-coordinate integrand. -/
theorem affineExplicitRaw_indicator_comp_globalInv
    (R S : ℝ) (p : ℝ × ℝ) :
    (affineExplicitRawRectangle R S).indicator affineExplicitRawDensity
      (affineSheetGlobalProductCoordinateInv p) =
      (affinePhysicalRectangle R S).indicator
        (fun q : ℝ × ℝ => affineCoupledDensity q.1 q.2) p := by
  by_cases hp : p ∈ affinePhysicalRectangle R S
  · have hp' : affineSheetGlobalProductCoordinateInv p ∈ affineExplicitRawRectangle R S := by
      change affineSheetGlobalProductCoordinate (affineSheetGlobalProductCoordinateInv p) ∈
        affinePhysicalRectangle R S
      rw [affineSheetGlobalProductCoordinate_right_inv p]
      exact hp
    rw [Set.indicator_of_mem hp' _, Set.indicator_of_mem hp _]
    change affineCoupledDensity
      (affineSheetGlobalProductCoordinate (affineSheetGlobalProductCoordinateInv p)).1
      (affineSheetGlobalProductCoordinate (affineSheetGlobalProductCoordinateInv p)).2 =
        affineCoupledDensity p.1 p.2
    rw [affineSheetGlobalProductCoordinate_right_inv p]
  · have hp' : affineSheetGlobalProductCoordinateInv p ∉ affineExplicitRawRectangle R S := by
      intro h
      apply hp
      change affineSheetGlobalProductCoordinate (affineSheetGlobalProductCoordinateInv p) ∈
        affinePhysicalRectangle R S at h
      rw [affineSheetGlobalProductCoordinate_right_inv p] at h
      exact h
    rw [Set.indicator_of_notMem hp' _, Set.indicator_of_notMem hp _]

/-- Exact ambient/product Lebesgue COV for the concrete raw affine normal
rectangle.  This is a genuine positive-normal-thickness ambient mass identity,
but remains outside selected canonical source semantics. -/
theorem lintegral_affineExplicitRawRectangle_eq_product
    (R S : ℝ) :
    ∫⁻ z in affineExplicitRawRectangle R S, affineExplicitRawDensity z ∂volume =
      ∫⁻ p in affinePhysicalRectangle R S, affineCoupledDensity p.1 p.2 ∂
        ((volume : Measure ℝ).prod volume) := by
  have hrect := measurable_affineExplicitRawRectangle R S
  have hphysical : MeasurableSet (affinePhysicalRectangle R S) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hcomp := measurePreserving_affineSheetGlobalProductCoordinateInv.lintegral_comp
    (measurable_affineExplicitRawDensity.indicator hrect)
  calc
    ∫⁻ z in affineExplicitRawRectangle R S, affineExplicitRawDensity z ∂volume =
        ∫⁻ z, (affineExplicitRawRectangle R S).indicator affineExplicitRawDensity z ∂volume :=
      (lintegral_indicator hrect _).symm
    _ = ∫⁻ p, (affineExplicitRawRectangle R S).indicator affineExplicitRawDensity
          (affineSheetGlobalProductCoordinateInv p) ∂((volume : Measure ℝ).prod volume) := by
      exact hcomp.symm
    _ = ∫⁻ p, (affinePhysicalRectangle R S).indicator
          (fun q : ℝ × ℝ => affineCoupledDensity q.1 q.2) p ∂
            ((volume : Measure ℝ).prod volume) := by
      apply lintegral_congr
      intro p
      exact affineExplicitRaw_indicator_comp_globalInv R S p
    _ = ∫⁻ p in affinePhysicalRectangle R S, affineCoupledDensity p.1 p.2 ∂
          ((volume : Measure ℝ).prod volume) :=
      lintegral_indicator hphysical _

/-- The ambient raw affine rectangle is controlled by the normal-window
constant times the zero-normal section charge of that same ambiently
represented rectangle. -/
theorem lintegral_affineExplicitRawRectangle_le_normal_mul_rawSameChildCharge
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) :
    ∫⁻ z in affineExplicitRawRectangle R S, affineExplicitRawDensity z ∂volume ≤
      ENNReal.ofReal (2 * R) * affinePhysicalRectangleSameChildSliceCharge R S := by
  rw [lintegral_affineExplicitRawRectangle_eq_product]
  rw [← affinePhysicalRectangleAllocation_allocated R S]
  exact lintegral_affinePhysicalRectangleAllocation_le_normal_mul_sameChildSliceCharge
    R S hR hS

end
end VPSP.G2_2AffineAmbientRawNormalTubeCOV20260924

#print axioms VPSP.G2_2AffineAmbientRawNormalTubeCOV20260924.measurable_affineCoupledDensity
#print axioms VPSP.G2_2AffineAmbientRawNormalTubeCOV20260924.measurable_affineExplicitRawDensity
#print axioms VPSP.G2_2AffineAmbientRawNormalTubeCOV20260924.affineExplicitRaw_indicator_comp_globalInv
#print axioms VPSP.G2_2AffineAmbientRawNormalTubeCOV20260924.lintegral_affineExplicitRawRectangle_eq_product
#print axioms VPSP.G2_2AffineAmbientRawNormalTubeCOV20260924.lintegral_affineExplicitRawRectangle_le_normal_mul_rawSameChildCharge
