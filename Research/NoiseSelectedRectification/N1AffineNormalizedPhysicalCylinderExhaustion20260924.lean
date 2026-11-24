import Research.NoiseSelectedRectification.N1AffineExplicitPhysicalNormalizer20260924
import Research.NoiseSelectedRectification.N1AffineFixedCentreFullCylinderExhaustion20260924

/-!
# Normalized fixed-centre affine cylinder exhaustion

The probability measure obtained by normalizing the literal translated raw
affine physical weight assigns mass tending to one to the literal closed
normal-coordinate cylinders.  The mass of their complements tends to zero.
The exact normalizer is `π`; no live selected inverse-COV density is used.
-/

namespace VPSP.N1AffineNormalizedPhysicalCylinderExhaustion20260924

open Filter Set MeasureTheory Topology
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1AffineExplicitFibrewisePhysicalReassembly20260924
open VPSP.N1AffineExplicitFibrewiseLocalMass20260924
open VPSP.N1AffineExplicitPhysicalNormalizer20260924
open VPSP.N1AffineFixedCentreFullCylinderExhaustion20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- Minimal same-object middleware: on every measurable physical event, the
normalized explicit law is exactly the translated-raw mass divided by `π`. -/
theorem affineExplicitNormalizedPhysicalMeasure_apply_eq_raw_div_pi
    (q : affineSheetPlaneStratum ()) (S : Set Plane) (hS : MeasurableSet S) :
    affineExplicitNormalizedPhysicalMeasure q S =
      (∫⁻ z in S, affineExplicitFibrewisePhysicalWeight q z ∂volume) /
        ENNReal.ofReal Real.pi := by
  rw [affineExplicitNormalizedPhysicalMeasure, withDensity_apply _ hS]
  unfold affineExplicitNormalizedPhysicalDensity
  rw [affineExplicitPhysicalNormalizer_eq_pi]
  simp_rw [ENNReal.div_eq_inv_mul]
  rw [lintegral_const_mul _
    (measurable_affineExplicitFibrewisePhysicalWeight q)]

/-- The explicit normalized physical probability of the literal fixed-centre
cylinder tends to one as its real normal radius tends to infinity. -/
theorem tendsto_affineExplicitNormalizedPhysicalMeasure_fullCylinder_one
    (q : affineSheetPlaneStratum ()) :
    Tendsto
      (fun R : ℝ => affineExplicitNormalizedPhysicalMeasure q
        (affineFixedCentreFullCylinder q R))
      atTop (𝓝 1) := by
  let c : ℝ≥0∞ := (ENNReal.ofReal Real.pi)⁻¹
  have hpi0 : ENNReal.ofReal Real.pi ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr Real.pi_pos)
  have hc : c ≠ ∞ := ENNReal.inv_ne_top.mpr hpi0
  have hraw := tendsto_lintegral_affineFixedCentreFullCylinder q
  have hscaled : Tendsto
      (fun R : ℝ => c * (∫⁻ z in affineFixedCentreFullCylinder q R,
        affineExplicitFibrewisePhysicalWeight q z ∂volume))
      atTop
      (𝓝 (c * (∫⁻ z : Plane,
        affineExplicitFibrewisePhysicalWeight q z ∂volume))) := by
    exact ((ENNReal.continuous_const_mul hc).tendsto _).comp hraw
  have htotal : (∫⁻ z : Plane,
      affineExplicitFibrewisePhysicalWeight q z ∂volume) =
      ENNReal.ofReal Real.pi := by
    change affineExplicitPhysicalNormalizer q = ENNReal.ofReal Real.pi
    exact affineExplicitPhysicalNormalizer_eq_pi q
  have hlimit : c * (∫⁻ z : Plane,
      affineExplicitFibrewisePhysicalWeight q z ∂volume) = 1 := by
    rw [htotal]
    exact ENNReal.inv_mul_cancel hpi0 ENNReal.ofReal_ne_top
  have hfun :
      (fun R : ℝ => affineExplicitNormalizedPhysicalMeasure q
        (affineFixedCentreFullCylinder q R)) =
      fun R : ℝ => c * (∫⁻ z in affineFixedCentreFullCylinder q R,
        affineExplicitFibrewisePhysicalWeight q z ∂volume) := by
    funext R
    rw [affineExplicitNormalizedPhysicalMeasure_apply_eq_raw_div_pi q _
      (measurableSet_affineFixedCentreFullCylinder q R), ENNReal.div_eq_inv_mul]
  rw [hfun]
  simpa only [hlimit] using hscaled

/-- The complementary probability of the same literal fixed-centre cylinder
tends to zero. -/
theorem tendsto_affineExplicitNormalizedPhysicalMeasure_fullCylinder_compl_zero
    (q : affineSheetPlaneStratum ()) :
    Tendsto
      (fun R : ℝ => affineExplicitNormalizedPhysicalMeasure q
        (affineFixedCentreFullCylinder q R)ᶜ)
      atTop (𝓝 0) := by
  let c : ℝ≥0∞ := (ENNReal.ofReal Real.pi)⁻¹
  have hpi0 : ENNReal.ofReal Real.pi ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr Real.pi_pos)
  have hc : c ≠ ∞ := ENNReal.inv_ne_top.mpr hpi0
  have hraw :=
    tendsto_lintegral_affineFixedCentreFullCylinder_compl_zero q
  have hscaled : Tendsto
      (fun R : ℝ => c * (∫⁻ z in (affineFixedCentreFullCylinder q R)ᶜ,
        affineExplicitFibrewisePhysicalWeight q z ∂volume))
      atTop (𝓝 (c * 0)) := by
    exact ((ENNReal.continuous_const_mul hc).tendsto 0).comp hraw
  have hfun :
      (fun R : ℝ => affineExplicitNormalizedPhysicalMeasure q
        (affineFixedCentreFullCylinder q R)ᶜ) =
      fun R : ℝ => c * (∫⁻ z in (affineFixedCentreFullCylinder q R)ᶜ,
        affineExplicitFibrewisePhysicalWeight q z ∂volume) := by
    funext R
    rw [affineExplicitNormalizedPhysicalMeasure_apply_eq_raw_div_pi q _
      (measurableSet_affineFixedCentreFullCylinder q R).compl,
      ENNReal.div_eq_inv_mul]
  rw [hfun]
  simpa only [mul_zero] using hscaled

end
end VPSP.N1AffineNormalizedPhysicalCylinderExhaustion20260924

#print axioms VPSP.N1AffineNormalizedPhysicalCylinderExhaustion20260924.affineExplicitNormalizedPhysicalMeasure_apply_eq_raw_div_pi
#print axioms VPSP.N1AffineNormalizedPhysicalCylinderExhaustion20260924.tendsto_affineExplicitNormalizedPhysicalMeasure_fullCylinder_one
#print axioms VPSP.N1AffineNormalizedPhysicalCylinderExhaustion20260924.tendsto_affineExplicitNormalizedPhysicalMeasure_fullCylinder_compl_zero
