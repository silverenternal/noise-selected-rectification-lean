import Research.NoiseSelectedRectification.N1AffineNormalizedPhysicalCylinderExhaustion20260924

/-!
# Exact normalized coordinate law for the explicit affine model

The global fixed-centre chart pushes the literal normalized translated-raw
physical probability measure to the centre-independent coupled density
`affineCoupledDensity / π` on the same product Lebesgue reference.
-/

namespace VPSP.N1AffineNormalizedCoordinateLaw20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineCoupledNormalEnvelope20260923
open VPSP.G2_2AffineAmbientRawNormalTubeCOV20260924
open VPSP.N1AffineExplicitFibrewisePhysicalReassembly20260924
open VPSP.N1AffineExplicitFibrewiseLocalMass20260924
open VPSP.N1AffineExplicitPhysicalNormalizer20260924
open VPSP.N1AffineNormalizedPhysicalCylinderExhaustion20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- The literal coupled coordinate density divided by its checked mass `π`. -/
def affineNormalizedCoupledDensity (p : ℝ × ℝ) : ℝ≥0∞ :=
  affineCoupledDensity p.1 p.2 / ENNReal.ofReal Real.pi

theorem measurable_affineNormalizedCoupledDensity :
    Measurable affineNormalizedCoupledDensity := by
  unfold affineNormalizedCoupledDensity
  exact measurable_affineCoupledDensity.div_const _

/-- The centre-independent coordinate probability candidate. -/
def affineNormalizedCoupledMeasure : Measure (ℝ × ℝ) :=
  ((volume : Measure ℝ).prod volume).withDensity
    affineNormalizedCoupledDensity

/-- Exact restricted COV for every measurable coordinate event. -/
theorem lintegral_affineExplicitPhysicalWeight_preimage_eq_coordinate
    (q : affineSheetPlaneStratum ()) (S : Set (ℝ × ℝ))
    (hS : MeasurableSet S) :
    (∫⁻ z in affineExplicitProductChart q ⁻¹' S,
      affineExplicitFibrewisePhysicalWeight q z ∂volume) =
      ∫⁻ p in S, affineCoupledDensity p.1 p.2 ∂
        ((volume : Measure ℝ).prod volume) := by
  let P : Set Plane := affineExplicitProductChart q ⁻¹' S
  have hP : MeasurableSet P := hS.preimage
    (continuous_affineExplicitProductChart q).measurable
  have hcomp := (measurePreserving_affineExplicitProductChartInv q).lintegral_comp
    ((measurable_affineExplicitFibrewisePhysicalWeight q).indicator hP)
  rw [← lintegral_indicator hP, ← hcomp, ← lintegral_indicator hS]
  apply lintegral_congr
  intro p
  have hmem : affineExplicitProductChartInv q p ∈ P ↔ p ∈ S := by
    change affineExplicitProductChart q (affineExplicitProductChartInv q p) ∈ S ↔ _
    rw [affineExplicitProductChart_rightInverse q p]
  by_cases hp : p ∈ S
  · rw [indicator_of_mem hp, indicator_of_mem (hmem.mpr hp)]
    unfold affineExplicitFibrewisePhysicalWeight
    rw [affineExplicitProductChart_rightInverse q p]
  · have hnot : affineExplicitProductChartInv q p ∉ P := fun h => hp (hmem.mp h)
    rw [indicator_of_notMem hp, indicator_of_notMem hnot]

theorem affineNormalizedCoupledMeasure_apply
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    affineNormalizedCoupledMeasure S =
      (∫⁻ p in S, affineCoupledDensity p.1 p.2 ∂
        ((volume : Measure ℝ).prod volume)) / ENNReal.ofReal Real.pi := by
  rw [affineNormalizedCoupledMeasure, withDensity_apply _ hS]
  unfold affineNormalizedCoupledDensity
  simp_rw [ENNReal.div_eq_inv_mul]
  rw [lintegral_const_mul _ measurable_affineCoupledDensity]

theorem affineNormalizedCoupledMeasure_univ :
    affineNormalizedCoupledMeasure Set.univ = 1 := by
  rw [affineNormalizedCoupledMeasure_apply _ MeasurableSet.univ,
    setLIntegral_univ, lintegral_affineCoupledDensity_fullPlane_eq_pi]
  exact ENNReal.div_self
    (ne_of_gt (ENNReal.ofReal_pos.mpr Real.pi_pos)) ENNReal.ofReal_ne_top

instance affineNormalizedCoupledMeasure_isProbability :
    IsProbabilityMeasure affineNormalizedCoupledMeasure :=
  ⟨affineNormalizedCoupledMeasure_univ⟩

/-- The full normalized coordinate law is exact and independent of the
translating affine centre. -/
theorem map_affineExplicitProductChart_normalizedPhysical_eq_coupled
    (q : affineSheetPlaneStratum ()) :
    Measure.map (affineExplicitProductChart q)
        (affineExplicitNormalizedPhysicalMeasure q) =
      affineNormalizedCoupledMeasure := by
  ext S hS
  rw [Measure.map_apply (continuous_affineExplicitProductChart q).measurable hS]
  rw [affineExplicitNormalizedPhysicalMeasure_apply_eq_raw_div_pi q _
    (hS.preimage (continuous_affineExplicitProductChart q).measurable)]
  rw [lintegral_affineExplicitPhysicalWeight_preimage_eq_coordinate q S hS]
  exact (affineNormalizedCoupledMeasure_apply S hS).symm

end
end VPSP.N1AffineNormalizedCoordinateLaw20260924

#print axioms VPSP.N1AffineNormalizedCoordinateLaw20260924.lintegral_affineExplicitPhysicalWeight_preimage_eq_coordinate
#print axioms VPSP.N1AffineNormalizedCoordinateLaw20260924.affineNormalizedCoupledMeasure_univ
#print axioms VPSP.N1AffineNormalizedCoordinateLaw20260924.map_affineExplicitProductChart_normalizedPhysical_eq_coupled
