import Research.NoiseSelectedRectification.N1AffineNormalizedPhysicalCylinderExhaustion20260924

/-!
# Exact first-coordinate Gaussian marginal of the explicit affine law

For the literal normalized translated-raw physical law, the first coordinate
of the same fixed-centre product chart has the standard one-dimensional
Gaussian density.  The proof completes the square in the existing coupled
density, integrates the second coordinate exactly, and transports arbitrary
Borel first-coordinate events through the existing measure-preserving chart.

No live selected inverse-COV density is identified with this law.
-/

namespace VPSP.N1AffineExplicitFirstCoordinateGaussianMarginal20260924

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

/-- The Gaussian factor left after completing the square at fixed first
coordinate. -/
def affineFirstCoordinateGaussianFactor (a : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(a ^ 2) / 2))

/-- The rate-two Gaussian in the translated second coordinate. -/
def affineRateTwoGaussianDensity (u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-2 * u ^ 2))

theorem measurable_affineFirstCoordinateGaussianFactor :
    Measurable affineFirstCoordinateGaussianFactor := by
  unfold affineFirstCoordinateGaussianFactor
  fun_prop

theorem measurable_affineRateTwoGaussianDensity :
    Measurable affineRateTwoGaussianDensity := by
  unfold affineRateTwoGaussianDensity
  fun_prop

/-- Literal completion of the square in the already registered coupled
density:
`a^2 + 2*a*t + 2*t^2 = a^2/2 + 2*(t+a/2)^2`. -/
theorem affineCoupledDensity_eq_firstGaussian_mul_rateTwo
    (a t : ℝ) :
    affineCoupledDensity a t =
      affineFirstCoordinateGaussianFactor a *
        affineRateTwoGaussianDensity (t + a / 2) := by
  unfold affineCoupledDensity affineFirstCoordinateGaussianFactor
    affineRateTwoGaussianDensity
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  ring

/-- Translation invariance removes the completed-square displacement. -/
theorem lintegral_affineRateTwoGaussianDensity_add (a : ℝ) :
    (∫⁻ t : ℝ, affineRateTwoGaussianDensity (t + a / 2) ∂volume) =
      ∫⁻ u : ℝ, affineRateTwoGaussianDensity u ∂volume := by
  have h := (measurePreserving_add_left volume (a / 2)).lintegral_comp
    measurable_affineRateTwoGaussianDensity
  simpa only [add_comm] using h

/-- Exact mass of the rate-two Gaussian. -/
theorem lintegral_affineRateTwoGaussianDensity_eq_sqrt_pi_div_two :
    (∫⁻ u : ℝ, affineRateTwoGaussianDensity u ∂volume) =
      ENNReal.ofReal (Real.sqrt (Real.pi / 2)) := by
  unfold affineRateTwoGaussianDensity
  let f : ℝ → ℝ := fun u => Real.exp (-(2 : ℝ) * u ^ 2)
  have hf : Integrable f volume :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
  have hf_nonneg : 0 ≤ᵐ[volume] f :=
    Filter.Eventually.of_forall fun u => (Real.exp_pos _).le
  calc
    (∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-2 * u ^ 2)) ∂volume) =
        ∫⁻ u : ℝ, ENNReal.ofReal (f u) ∂volume := by
      rfl
    _ = ENNReal.ofReal (∫ u : ℝ, f u ∂volume) :=
      (ofReal_integral_eq_lintegral_ofReal hf hf_nonneg).symm
    _ = ENNReal.ofReal (Real.sqrt (Real.pi / 2)) := by
      dsimp [f]
      rw [integral_gaussian]

/-- Exact second-coordinate integral at every fixed first coordinate. -/
theorem lintegral_affineCoupledDensity_fixed_first (a : ℝ) :
    (∫⁻ t : ℝ, affineCoupledDensity a t ∂volume) =
      affineFirstCoordinateGaussianFactor a *
        ENNReal.ofReal (Real.sqrt (Real.pi / 2)) := by
  simp_rw [affineCoupledDensity_eq_firstGaussian_mul_rateTwo]
  have hshift : Measurable
      (fun t : ℝ => affineRateTwoGaussianDensity (t + a / 2)) := by
    exact measurable_affineRateTwoGaussianDensity.comp
      (measurable_id.add measurable_const)
  rw [lintegral_const_mul _ hshift]
  rw [lintegral_affineRateTwoGaussianDensity_add]
  rw [lintegral_affineRateTwoGaussianDensity_eq_sqrt_pi_div_two]

/-- The exact normalized first-coordinate density.  The coefficient is
`sqrt (pi/2) / pi = 1 / sqrt (2*pi)`, proved below. -/
def affineFirstCoordinateGaussianDensity (a : ℝ) : ℝ≥0∞ :=
  (affineFirstCoordinateGaussianFactor a *
      ENNReal.ofReal (Real.sqrt (Real.pi / 2))) /
    ENNReal.ofReal Real.pi

theorem measurable_affineFirstCoordinateGaussianDensity :
    Measurable affineFirstCoordinateGaussianDensity := by
  unfold affineFirstCoordinateGaussianDensity
  exact (measurable_affineFirstCoordinateGaussianFactor.mul_const _).div_const _

/-- Scalar identity exposing the conventional standard-normal coefficient. -/
theorem sqrt_pi_div_two_div_pi_eq_inv_sqrt_two_pi :
    Real.sqrt (Real.pi / 2) / Real.pi =
      (Real.sqrt (2 * Real.pi))⁻¹ := by
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hsqrt : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have hprod : Real.sqrt (Real.pi / 2) * Real.sqrt (2 * Real.pi) =
      Real.pi := by
    calc
      Real.sqrt (Real.pi / 2) * Real.sqrt (2 * Real.pi) =
          Real.sqrt ((Real.pi / 2) * (2 * Real.pi)) := by
        rw [← Real.sqrt_mul (by positivity : 0 ≤ Real.pi / 2)]
      _ = Real.sqrt (Real.pi ^ 2) := by ring_nf
      _ = Real.pi := by rw [Real.sqrt_sq_eq_abs, abs_of_pos Real.pi_pos]
  field_simp [hpi, hsqrt]
  simpa only [mul_comm] using hprod

theorem affineFirstCoordinateGaussianDensity_eq_standard (a : ℝ) :
    affineFirstCoordinateGaussianDensity a =
      ENNReal.ofReal
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(a ^ 2) / 2)) := by
  unfold affineFirstCoordinateGaussianDensity
    affineFirstCoordinateGaussianFactor
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [← ENNReal.ofReal_div_of_pos Real.pi_pos]
  rw [mul_div_assoc]
  rw [sqrt_pi_div_two_div_pi_eq_inv_sqrt_two_pi]
  rw [mul_comm (Real.exp _)]

/-- Physical event whose first coordinate in the literal fixed-centre chart
lies in `S`. -/
def affineExplicitFirstCoordinateEvent
    (q : affineSheetPlaneStratum ()) (S : Set ℝ) : Set Plane :=
  affineExplicitProductChart q ⁻¹' (S ×ˢ (Set.univ : Set ℝ))

theorem measurableSet_affineExplicitFirstCoordinateEvent
    (q : affineSheetPlaneStratum ()) {S : Set ℝ} (hS : MeasurableSet S) :
    MeasurableSet (affineExplicitFirstCoordinateEvent q S) := by
  unfold affineExplicitFirstCoordinateEvent
  exact (hS.prod MeasurableSet.univ).preimage
    (continuous_affineExplicitProductChart q).measurable

/-- Exact same-chart restricted COV for an arbitrary Borel first-coordinate
event. -/
theorem lintegral_affineExplicitFirstCoordinateEvent_eq_coordinate
    (q : affineSheetPlaneStratum ()) {S : Set ℝ} (hS : MeasurableSet S) :
    (∫⁻ z in affineExplicitFirstCoordinateEvent q S,
      affineExplicitFibrewisePhysicalWeight q z ∂volume) =
      ∫⁻ p in S ×ˢ (Set.univ : Set ℝ),
        affineCoupledDensity p.1 p.2 ∂((volume : Measure ℝ).prod volume) := by
  have hphysical := measurableSet_affineExplicitFirstCoordinateEvent q hS
  have hcoordinate : MeasurableSet (S ×ˢ (Set.univ : Set ℝ)) :=
    hS.prod MeasurableSet.univ
  have hcomp := (measurePreserving_affineExplicitProductChartInv q).lintegral_comp
    ((measurable_affineExplicitFibrewisePhysicalWeight q).indicator hphysical)
  calc
    (∫⁻ z in affineExplicitFirstCoordinateEvent q S,
      affineExplicitFibrewisePhysicalWeight q z ∂volume) =
        ∫⁻ z, (affineExplicitFirstCoordinateEvent q S).indicator
          (affineExplicitFibrewisePhysicalWeight q) z ∂volume :=
      (lintegral_indicator hphysical _).symm
    _ = ∫⁻ p,
        (affineExplicitFirstCoordinateEvent q S).indicator
          (affineExplicitFibrewisePhysicalWeight q)
          (affineExplicitProductChartInv q p) ∂
            ((volume : Measure ℝ).prod volume) := hcomp.symm
    _ = ∫⁻ p, (S ×ˢ (Set.univ : Set ℝ)).indicator
          (fun u : ℝ × ℝ => affineCoupledDensity u.1 u.2) p ∂
            ((volume : Measure ℝ).prod volume) := by
      apply lintegral_congr
      intro p
      by_cases hp : p ∈ S ×ˢ (Set.univ : Set ℝ)
      · have hphysicalMem : affineExplicitProductChartInv q p ∈
            affineExplicitFirstCoordinateEvent q S := by
          change affineExplicitProductChart q
            (affineExplicitProductChartInv q p) ∈ S ×ˢ (Set.univ : Set ℝ)
          rwa [affineExplicitProductChart_rightInverse q p]
        rw [indicator_of_mem hphysicalMem, indicator_of_mem hp]
        unfold affineExplicitFibrewisePhysicalWeight
        rw [affineExplicitProductChart_rightInverse q p]
      · have hphysicalNotMem : affineExplicitProductChartInv q p ∉
            affineExplicitFirstCoordinateEvent q S := by
          intro hmem
          apply hp
          change affineExplicitProductChart q
            (affineExplicitProductChartInv q p) ∈ S ×ˢ (Set.univ : Set ℝ) at hmem
          rwa [affineExplicitProductChart_rightInverse q p] at hmem
        rw [indicator_of_notMem hphysicalNotMem, indicator_of_notMem hp]
    _ = ∫⁻ p in S ×ˢ (Set.univ : Set ℝ),
        affineCoupledDensity p.1 p.2 ∂((volume : Measure ℝ).prod volume) :=
      lintegral_indicator hcoordinate _

/-- Tonelli and the fixed-first-coordinate calculation identify the raw
mass of every Borel first-coordinate event. -/
theorem lintegral_affineExplicitFirstCoordinateEvent_eq_gaussian
    (q : affineSheetPlaneStratum ()) {S : Set ℝ} (hS : MeasurableSet S) :
    (∫⁻ z in affineExplicitFirstCoordinateEvent q S,
      affineExplicitFibrewisePhysicalWeight q z ∂volume) =
      ∫⁻ a in S, affineFirstCoordinateGaussianFactor a *
        ENNReal.ofReal (Real.sqrt (Real.pi / 2)) ∂volume := by
  rw [lintegral_affineExplicitFirstCoordinateEvent_eq_coordinate q hS]
  rw [setLIntegral_prod _ measurable_affineCoupledDensity.aemeasurable]
  simp_rw [Measure.restrict_univ, lintegral_affineCoupledDensity_fixed_first]

/-- Pulling the common factor `1/pi` inside the one-dimensional integral. -/
theorem lintegral_affineFirstCoordinateGaussianDensity
    (S : Set ℝ) :
    (∫⁻ a in S, affineFirstCoordinateGaussianDensity a ∂volume) =
      (∫⁻ a in S, affineFirstCoordinateGaussianFactor a *
        ENNReal.ofReal (Real.sqrt (Real.pi / 2)) ∂volume) /
          ENNReal.ofReal Real.pi := by
  unfold affineFirstCoordinateGaussianDensity
  simp_rw [ENNReal.div_eq_inv_mul]
  rw [lintegral_const_mul _
    (measurable_affineFirstCoordinateGaussianFactor.mul_const _)]

/-- Exact arbitrary-Borel-set marginal formula for the normalized physical
law.  Thus the pushforward by the first chart coordinate is `N(0,1)`. -/
theorem affineExplicitNormalizedPhysicalMeasure_firstCoordinateEvent
    (q : affineSheetPlaneStratum ()) {S : Set ℝ} (hS : MeasurableSet S) :
    affineExplicitNormalizedPhysicalMeasure q
        (affineExplicitFirstCoordinateEvent q S) =
      ∫⁻ a in S, affineFirstCoordinateGaussianDensity a ∂volume := by
  rw [affineExplicitNormalizedPhysicalMeasure_apply_eq_raw_div_pi q _
    (measurableSet_affineExplicitFirstCoordinateEvent q hS)]
  rw [lintegral_affineExplicitFirstCoordinateEvent_eq_gaussian q hS]
  exact (lintegral_affineFirstCoordinateGaussianDensity S).symm

/-- The existing fixed-centre cylinder has the exact standard-Gaussian
interval probability, strengthening its previously proved qualitative
exhaustion. -/
theorem affineExplicitNormalizedPhysicalMeasure_fullCylinder_eq_gaussian
    (q : affineSheetPlaneStratum ()) (R : ℝ) :
    affineExplicitNormalizedPhysicalMeasure q
        (affineExplicitProductChart q ⁻¹'
          (Set.Icc (-R) R ×ˢ (Set.univ : Set ℝ))) =
      ∫⁻ a in Set.Icc (-R) R,
        affineFirstCoordinateGaussianDensity a ∂volume := by
  exact affineExplicitNormalizedPhysicalMeasure_firstCoordinateEvent
    q measurableSet_Icc

end
end VPSP.N1AffineExplicitFirstCoordinateGaussianMarginal20260924

#print axioms VPSP.N1AffineExplicitFirstCoordinateGaussianMarginal20260924.affineCoupledDensity_eq_firstGaussian_mul_rateTwo
#print axioms VPSP.N1AffineExplicitFirstCoordinateGaussianMarginal20260924.lintegral_affineCoupledDensity_fixed_first
#print axioms VPSP.N1AffineExplicitFirstCoordinateGaussianMarginal20260924.affineFirstCoordinateGaussianDensity_eq_standard
#print axioms VPSP.N1AffineExplicitFirstCoordinateGaussianMarginal20260924.lintegral_affineExplicitFirstCoordinateEvent_eq_coordinate
#print axioms VPSP.N1AffineExplicitFirstCoordinateGaussianMarginal20260924.affineExplicitNormalizedPhysicalMeasure_firstCoordinateEvent
#print axioms VPSP.N1AffineExplicitFirstCoordinateGaussianMarginal20260924.affineExplicitNormalizedPhysicalMeasure_fullCylinder_eq_gaussian
