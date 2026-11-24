import Research.NoiseSelectedRectification.N1AffineNormalizedCoordinateLaw20260924
import Research.NoiseSelectedRectification.N1AffineExplicitFirstCoordinateGaussianMarginal20260924
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Exact second-coordinate Gaussian marginal of the explicit affine law

For the literal normalized translated-raw physical law, the second coordinate
of the same fixed-centre product chart is exactly `N(0, 1/2)`. The theorem is
proved for arbitrary Borel events and then upgraded to a pushforward identity,
so Mathlib's Gaussian moment theorems give the mean and variance immediately.

No live selected inverse-COV density is identified with this law.
-/

namespace VPSP.N1AffineExplicitSecondCoordinateGaussianMarginal20260924

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open VPSP.P2NSRSFibreSkeleton
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineCoupledNormalEnvelope20260923
open VPSP.G2_2AffineAmbientRawNormalTubeCOV20260924
open VPSP.N1AffineExplicitFibrewisePhysicalReassembly20260924
open VPSP.N1AffineExplicitFibrewiseLocalMass20260924
open VPSP.N1AffineExplicitPhysicalNormalizer20260924
open VPSP.N1AffineNormalizedPhysicalCylinderExhaustion20260924
open VPSP.N1AffineNormalizedCoordinateLaw20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- The normalized density obtained by integrating the first coordinate of
the literal coupled density. -/
def affineSecondCoordinateGaussianDensity (t : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (Real.sqrt Real.pi) * affineUnitGaussianDensity t) /
    ENNReal.ofReal Real.pi

theorem measurable_affineSecondCoordinateGaussianDensity :
    Measurable affineSecondCoordinateGaussianDensity := by
  unfold affineSecondCoordinateGaussianDensity
  exact (measurable_affineUnitGaussianDensity.const_mul _).div_const _

theorem sqrt_pi_div_pi_eq_inv_sqrt_pi :
    Real.sqrt Real.pi / Real.pi = (Real.sqrt Real.pi)⁻¹ := by
  have hsqrt : Real.sqrt Real.pi ≠ 0 := by positivity
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := by
    rw [← pow_two]
    exact Real.sq_sqrt Real.pi_pos.le
  field_simp [hsqrt, ne_of_gt Real.pi_pos]
  simpa only [pow_two] using hsq

theorem affineSecondCoordinateGaussianDensity_eq_formula (t : ℝ) :
    affineSecondCoordinateGaussianDensity t =
      ENNReal.ofReal
        ((Real.sqrt Real.pi)⁻¹ * Real.exp (-(t ^ 2))) := by
  unfold affineSecondCoordinateGaussianDensity affineUnitGaussianDensity
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  rw [← ENNReal.ofReal_div_of_pos Real.pi_pos]
  rw [← div_mul_eq_mul_div, sqrt_pi_div_pi_eq_inv_sqrt_pi]

/-- Rate one in `exp (-t²)` is a centred Gaussian with variance `1/2`. -/
theorem affineSecondCoordinateGaussianDensity_eq_gaussianPDF (t : ℝ) :
    affineSecondCoordinateGaussianDensity t =
      gaussianPDF 0 (1 / 2 : ℝ≥0) t := by
  rw [affineSecondCoordinateGaussianDensity_eq_formula]
  unfold gaussianPDF gaussianPDFReal
  change ENNReal.ofReal
      ((Real.sqrt Real.pi)⁻¹ * Real.exp (-(t ^ 2))) =
    ENNReal.ofReal
      ((Real.sqrt (2 * Real.pi * (1 / 2 : ℝ)))⁻¹ *
        Real.exp (-(t - 0) ^ 2 / (2 * (1 / 2 : ℝ))))
  congr 1
  ring_nf

/-- Symmetric Tonelli and the fixed-second-coordinate calculation identify
the normalized coordinate mass of every Borel second-coordinate event. -/
theorem affineNormalizedCoupledMeasure_secondCoordinateEvent
    {S : Set ℝ} (hS : MeasurableSet S) :
    affineNormalizedCoupledMeasure ((Set.univ : Set ℝ) ×ˢ S) =
      ∫⁻ t in S, affineSecondCoordinateGaussianDensity t ∂volume := by
  rw [affineNormalizedCoupledMeasure_apply _
    (MeasurableSet.univ.prod hS)]
  rw [setLIntegral_prod_symm _
    measurable_affineCoupledDensity.aemeasurable.restrict]
  simp_rw [Measure.restrict_univ, lintegral_affineCoupledDensity_fibre]
  unfold affineSecondCoordinateGaussianDensity
  simp_rw [ENNReal.div_eq_inv_mul]
  rw [lintegral_const_mul _
    (measurable_affineUnitGaussianDensity.const_mul _)]

/-- Physical event whose second coordinate in the literal fixed-centre chart
lies in `S`. -/
def affineExplicitSecondCoordinateEvent
    (q : affineSheetPlaneStratum ()) (S : Set ℝ) : Set Plane :=
  affineExplicitProductChart q ⁻¹' ((Set.univ : Set ℝ) ×ˢ S)

theorem measurableSet_affineExplicitSecondCoordinateEvent
    (q : affineSheetPlaneStratum ()) {S : Set ℝ} (hS : MeasurableSet S) :
    MeasurableSet (affineExplicitSecondCoordinateEvent q S) := by
  unfold affineExplicitSecondCoordinateEvent
  exact (MeasurableSet.univ.prod hS).preimage
    (continuous_affineExplicitProductChart q).measurable

/-- Exact arbitrary-Borel-set second marginal of the normalized physical law. -/
theorem affineExplicitNormalizedPhysicalMeasure_secondCoordinateEvent
    (q : affineSheetPlaneStratum ()) {S : Set ℝ} (hS : MeasurableSet S) :
    affineExplicitNormalizedPhysicalMeasure q
        (affineExplicitSecondCoordinateEvent q S) =
      ∫⁻ t in S, affineSecondCoordinateGaussianDensity t ∂volume := by
  have hmap := map_affineExplicitProductChart_normalizedPhysical_eq_coupled q
  have hE : MeasurableSet ((Set.univ : Set ℝ) ×ˢ S) :=
    MeasurableSet.univ.prod hS
  calc
    affineExplicitNormalizedPhysicalMeasure q
        (affineExplicitSecondCoordinateEvent q S) =
        Measure.map (affineExplicitProductChart q)
          (affineExplicitNormalizedPhysicalMeasure q)
          ((Set.univ : Set ℝ) ×ˢ S) := by
      rw [Measure.map_apply
        (continuous_affineExplicitProductChart q).measurable hE]
      rfl
    _ = affineNormalizedCoupledMeasure ((Set.univ : Set ℝ) ×ˢ S) := by
      rw [hmap]
    _ = ∫⁻ t in S, affineSecondCoordinateGaussianDensity t ∂volume :=
      affineNormalizedCoupledMeasure_secondCoordinateEvent hS

/-- The second chart coordinate as a physical random variable. -/
def affineExplicitSecondCoordinate (q : affineSheetPlaneStratum ())
    (z : Plane) : ℝ :=
  (affineExplicitProductChart q z).2

theorem measurable_affineExplicitSecondCoordinate
    (q : affineSheetPlaneStratum ()) :
    Measurable (affineExplicitSecondCoordinate q) := by
  exact measurable_snd.comp
    (continuous_affineExplicitProductChart q).measurable

/-- Exact pushforward law of the second chart coordinate. -/
theorem map_affineExplicitSecondCoordinate_eq_gaussianReal
    (q : affineSheetPlaneStratum ()) :
    Measure.map (affineExplicitSecondCoordinate q)
        (affineExplicitNormalizedPhysicalMeasure q) =
      gaussianReal 0 (1 / 2 : ℝ≥0) := by
  ext S hS
  rw [Measure.map_apply (measurable_affineExplicitSecondCoordinate q) hS]
  have hevent : (affineExplicitSecondCoordinate q) ⁻¹' S =
      affineExplicitSecondCoordinateEvent q S := by
    ext z
    simp only [affineExplicitSecondCoordinate,
      affineExplicitSecondCoordinateEvent, Set.mem_preimage, Set.mem_prod,
      Set.mem_univ, true_and]
  rw [hevent]
  rw [affineExplicitNormalizedPhysicalMeasure_secondCoordinateEvent q hS]
  rw [gaussianReal_apply 0 (by norm_num : (1 / 2 : ℝ≥0) ≠ 0) S]
  simp_rw [affineSecondCoordinateGaussianDensity_eq_gaussianPDF]

/-- The second chart coordinate has exact mean zero. -/
theorem integral_affineExplicitSecondCoordinate_eq_zero
    (q : affineSheetPlaneStratum ()) :
    ∫ z, affineExplicitSecondCoordinate q z ∂
      (affineExplicitNormalizedPhysicalMeasure q) = 0 := by
  calc
    (∫ z, affineExplicitSecondCoordinate q z ∂
      (affineExplicitNormalizedPhysicalMeasure q)) =
        ∫ t, id t ∂Measure.map (affineExplicitSecondCoordinate q)
          (affineExplicitNormalizedPhysicalMeasure q) := by
      exact (integral_map
        (measurable_affineExplicitSecondCoordinate q).aemeasurable
        measurable_id.aestronglyMeasurable).symm
    _ = ∫ t, id t ∂gaussianReal 0 (1 / 2 : ℝ≥0) := by
      rw [map_affineExplicitSecondCoordinate_eq_gaussianReal]
    _ = 0 := integral_id_gaussianReal

/-- The second chart coordinate has exact variance `1/2`. -/
theorem variance_affineExplicitSecondCoordinate_eq_half
    (q : affineSheetPlaneStratum ()) :
    Var[affineExplicitSecondCoordinate q;
      affineExplicitNormalizedPhysicalMeasure q] = (1 / 2 : ℝ) := by
  calc
    Var[affineExplicitSecondCoordinate q;
      affineExplicitNormalizedPhysicalMeasure q] =
        Var[id; Measure.map (affineExplicitSecondCoordinate q)
          (affineExplicitNormalizedPhysicalMeasure q)] :=
      (variance_id_map
        (measurable_affineExplicitSecondCoordinate q).aemeasurable).symm
    _ = Var[id; gaussianReal 0 (1 / 2 : ℝ≥0)] := by
      rw [map_affineExplicitSecondCoordinate_eq_gaussianReal]
    _ = (1 / 2 : ℝ) := by
      exact variance_id_gaussianReal

end
end VPSP.N1AffineExplicitSecondCoordinateGaussianMarginal20260924

#print axioms VPSP.N1AffineExplicitSecondCoordinateGaussianMarginal20260924.affineSecondCoordinateGaussianDensity_eq_gaussianPDF
#print axioms VPSP.N1AffineExplicitSecondCoordinateGaussianMarginal20260924.affineNormalizedCoupledMeasure_secondCoordinateEvent
#print axioms VPSP.N1AffineExplicitSecondCoordinateGaussianMarginal20260924.affineExplicitNormalizedPhysicalMeasure_secondCoordinateEvent
#print axioms VPSP.N1AffineExplicitSecondCoordinateGaussianMarginal20260924.map_affineExplicitSecondCoordinate_eq_gaussianReal
#print axioms VPSP.N1AffineExplicitSecondCoordinateGaussianMarginal20260924.integral_affineExplicitSecondCoordinate_eq_zero
#print axioms VPSP.N1AffineExplicitSecondCoordinateGaussianMarginal20260924.variance_affineExplicitSecondCoordinate_eq_half
