import Research.NoiseSelectedRectification.N1AffineIntegrableSeparableEnvelope20260924

/-!
# Whole-plane normalizer for the explicit affine physical weight

The literal translated raw weight attached to the explicit fixed-centre chart
has a strictly positive finite ambient-volume normalizer.  Dividing that same
weight by that same normalizer gives a probability measure on the physical
plane.  No live selected inverse-COV density enters this construction.
-/

namespace VPSP.N1AffineExplicitPhysicalNormalizer20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineCoupledNormalEnvelope20260923
open VPSP.G2_2AffineAmbientRawNormalTubeCOV20260924
open VPSP.N1AffineExplicitFibrewisePhysicalReassembly20260924
open VPSP.N1AffineExplicitFibrewiseLocalMass20260924
open VPSP.N1AffineIntegrableSeparableEnvelope20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- Full ambient-volume mass of the literal translated explicit weight. -/
def affineExplicitPhysicalNormalizer
    (q : affineSheetPlaneStratum ()) : ℝ≥0∞ :=
  ∫⁻ z : Plane, affineExplicitFibrewisePhysicalWeight q z ∂volume

/-- Whole-plane exact COV for the literal physical weight and coupled
coordinate density. -/
theorem affineExplicitPhysicalNormalizer_eq_coordinate
    (q : affineSheetPlaneStratum ()) :
    affineExplicitPhysicalNormalizer q =
      ∫⁻ p : ℝ × ℝ, affineCoupledDensity p.1 p.2 ∂
        ((volume : Measure ℝ).prod volume) := by
  unfold affineExplicitPhysicalNormalizer
  have hcomp := (measurePreserving_affineExplicitProductChartInv q).lintegral_comp
    (measurable_affineExplicitFibrewisePhysicalWeight q)
  rw [← hcomp]
  apply lintegral_congr
  intro p
  unfold affineExplicitFibrewisePhysicalWeight
  rw [affineExplicitProductChart_rightInverse q p]

theorem affineCoupledDensity_pos (a t : ℝ) :
    0 < affineCoupledDensity a t := by
  unfold affineCoupledDensity
  exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)

/-- The one-dimensional Gaussian factor revealed by the determinant-one
shear `(a,t) ↦ (a+t,t)`. -/
def affineUnitGaussianDensity (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(x ^ 2)))

theorem measurable_affineUnitGaussianDensity :
    Measurable affineUnitGaussianDensity := by
  unfold affineUnitGaussianDensity
  fun_prop

theorem affineCoupledDensity_eq_unitGaussian_mul (a t : ℝ) :
    affineCoupledDensity a t =
      affineUnitGaussianDensity (a + t) * affineUnitGaussianDensity t := by
  unfold affineCoupledDensity affineUnitGaussianDensity
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  ring

/-- Translation invariance realizes the normal part of the shear exactly. -/
theorem lintegral_affineUnitGaussianDensity_add (t : ℝ) :
    (∫⁻ a : ℝ, affineUnitGaussianDensity (a + t) ∂volume) =
      ∫⁻ a : ℝ, affineUnitGaussianDensity a ∂volume := by
  have h := (measurePreserving_add_left volume t).lintegral_comp
    measurable_affineUnitGaussianDensity
  simpa only [add_comm] using h

theorem lintegral_affineUnitGaussianDensity_eq_sqrt_pi :
    (∫⁻ x : ℝ, affineUnitGaussianDensity x ∂volume) =
      ENNReal.ofReal (Real.sqrt Real.pi) := by
  unfold affineUnitGaussianDensity
  let f : ℝ → ℝ := fun x => Real.exp (-(1 : ℝ) * x ^ 2)
  have hf : Integrable f volume :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  have hf_nonneg : 0 ≤ᵐ[volume] f :=
    Filter.Eventually.of_forall fun x => (Real.exp_pos _).le
  calc
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(x ^ 2))) ∂volume) =
        ∫⁻ x : ℝ, ENNReal.ofReal (f x) ∂volume := by
      apply lintegral_congr
      intro x
      congr 2
      ring
    _ = ENNReal.ofReal (∫ x : ℝ, f x ∂volume) :=
      (ofReal_integral_eq_lintegral_ofReal hf hf_nonneg).symm
    _ = ENNReal.ofReal (Real.sqrt Real.pi) := by
      dsimp [f]
      rw [integral_gaussian]
      norm_num

theorem lintegral_affineCoupledDensity_fibre (t : ℝ) :
    (∫⁻ a : ℝ, affineCoupledDensity a t ∂volume) =
      ENNReal.ofReal (Real.sqrt Real.pi) * affineUnitGaussianDensity t := by
  simp_rw [affineCoupledDensity_eq_unitGaussian_mul]
  have hshift : Measurable (fun a : ℝ => affineUnitGaussianDensity (a + t)) := by
    exact measurable_affineUnitGaussianDensity.comp
      (measurable_id.add measurable_const)
  rw [lintegral_mul_const _ hshift]
  rw [lintegral_affineUnitGaussianDensity_add]
  rw [lintegral_affineUnitGaussianDensity_eq_sqrt_pi]

/-- Exact coupled mass.  Tonelli plus the normal translation implements the
determinant-one shear, leaving two unit Gaussian factors. -/
theorem lintegral_affineCoupledDensity_fullPlane_eq_pi :
    (∫⁻ p : ℝ × ℝ, affineCoupledDensity p.1 p.2 ∂
      ((volume : Measure ℝ).prod volume)) = ENNReal.ofReal Real.pi := by
  rw [lintegral_prod_symm' _ measurable_affineCoupledDensity]
  simp_rw [lintegral_affineCoupledDensity_fibre]
  rw [lintegral_const_mul _ measurable_affineUnitGaussianDensity]
  rw [lintegral_affineUnitGaussianDensity_eq_sqrt_pi]
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  congr 1
  simpa only [pow_two] using Real.sq_sqrt Real.pi_pos.le

/-- The physical normalizer is independent of the translating centre and is
exactly `π`. -/
theorem affineExplicitPhysicalNormalizer_eq_pi
    (q : affineSheetPlaneStratum ()) :
    affineExplicitPhysicalNormalizer q = ENNReal.ofReal Real.pi := by
  rw [affineExplicitPhysicalNormalizer_eq_coordinate]
  exact lintegral_affineCoupledDensity_fullPlane_eq_pi

theorem lintegral_affineCoupledDensity_fullPlane_pos :
    0 < ∫⁻ p : ℝ × ℝ, affineCoupledDensity p.1 p.2 ∂
      ((volume : Measure ℝ).prod volume) := by
  rw [lintegral_pos_iff_support]
  · have hsupp : Function.support
        (fun p : ℝ × ℝ => affineCoupledDensity p.1 p.2) = Set.univ := by
      exact Set.eq_univ_of_forall fun p => ne_of_gt
        (affineCoupledDensity_pos p.1 p.2)
    rw [hsupp]
    simp
  · exact measurable_affineCoupledDensity

theorem affineExplicitPhysicalNormalizer_pos
    (q : affineSheetPlaneStratum ()) :
    0 < affineExplicitPhysicalNormalizer q := by
  rw [affineExplicitPhysicalNormalizer_eq_coordinate]
  exact lintegral_affineCoupledDensity_fullPlane_pos

theorem affineExplicitPhysicalNormalizer_lt_top
    (q : affineSheetPlaneStratum ()) :
    affineExplicitPhysicalNormalizer q < ∞ := by
  rw [affineExplicitPhysicalNormalizer_eq_coordinate]
  exact lintegral_affineCoupledDensity_fullPlane_lt_top

theorem affineExplicitPhysicalNormalizer_ne_zero
    (q : affineSheetPlaneStratum ()) :
    affineExplicitPhysicalNormalizer q ≠ 0 :=
  (affineExplicitPhysicalNormalizer_pos q).ne'

theorem affineExplicitPhysicalNormalizer_ne_top
    (q : affineSheetPlaneStratum ()) :
    affineExplicitPhysicalNormalizer q ≠ ∞ :=
  (affineExplicitPhysicalNormalizer_lt_top q).ne

/-- The literal normalized density; only the proved whole-plane scalar is
inserted. -/
def affineExplicitNormalizedPhysicalDensity
    (q : affineSheetPlaneStratum ()) (z : Plane) : ℝ≥0∞ :=
  affineExplicitFibrewisePhysicalWeight q z /
    affineExplicitPhysicalNormalizer q

theorem affineExplicitNormalizedPhysicalDensity_eq_div_pi
    (q : affineSheetPlaneStratum ()) (z : Plane) :
    affineExplicitNormalizedPhysicalDensity q z =
      affineExplicitFibrewisePhysicalWeight q z /
        ENNReal.ofReal Real.pi := by
  unfold affineExplicitNormalizedPhysicalDensity
  rw [affineExplicitPhysicalNormalizer_eq_pi]

theorem measurable_affineExplicitNormalizedPhysicalDensity
    (q : affineSheetPlaneStratum ()) :
    Measurable (affineExplicitNormalizedPhysicalDensity q) := by
  unfold affineExplicitNormalizedPhysicalDensity
  exact (measurable_affineExplicitFibrewisePhysicalWeight q).div_const _

theorem lintegral_affineExplicitNormalizedPhysicalDensity_eq_one
    (q : affineSheetPlaneStratum ()) :
    (∫⁻ z : Plane, affineExplicitNormalizedPhysicalDensity q z ∂volume) = 1 := by
  unfold affineExplicitNormalizedPhysicalDensity affineExplicitPhysicalNormalizer
  simp_rw [ENNReal.div_eq_inv_mul]
  rw [lintegral_const_mul _ (measurable_affineExplicitFibrewisePhysicalWeight q)]
  exact ENNReal.inv_mul_cancel
    (affineExplicitPhysicalNormalizer_ne_zero q)
    (affineExplicitPhysicalNormalizer_ne_top q)

/-- Probability candidate induced by the normalized literal physical
density against the same ambient volume. -/
def affineExplicitNormalizedPhysicalMeasure
    (q : affineSheetPlaneStratum ()) : Measure Plane :=
  volume.withDensity (affineExplicitNormalizedPhysicalDensity q)

theorem affineExplicitNormalizedPhysicalMeasure_univ
    (q : affineSheetPlaneStratum ()) :
    affineExplicitNormalizedPhysicalMeasure q Set.univ = 1 := by
  unfold affineExplicitNormalizedPhysicalMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lintegral_affineExplicitNormalizedPhysicalDensity_eq_one q

theorem affineExplicitNormalizedPhysicalMeasure_isProbability
    (q : affineSheetPlaneStratum ()) :
    IsProbabilityMeasure (affineExplicitNormalizedPhysicalMeasure q) :=
  ⟨affineExplicitNormalizedPhysicalMeasure_univ q⟩

end
end VPSP.N1AffineExplicitPhysicalNormalizer20260924

#print axioms VPSP.N1AffineExplicitPhysicalNormalizer20260924.affineExplicitPhysicalNormalizer_eq_coordinate
#print axioms VPSP.N1AffineExplicitPhysicalNormalizer20260924.lintegral_affineCoupledDensity_fullPlane_eq_pi
#print axioms VPSP.N1AffineExplicitPhysicalNormalizer20260924.affineExplicitPhysicalNormalizer_eq_pi
#print axioms VPSP.N1AffineExplicitPhysicalNormalizer20260924.affineExplicitPhysicalNormalizer_pos
#print axioms VPSP.N1AffineExplicitPhysicalNormalizer20260924.affineExplicitPhysicalNormalizer_lt_top
#print axioms VPSP.N1AffineExplicitPhysicalNormalizer20260924.affineExplicitNormalizedPhysicalDensity_eq_div_pi
#print axioms VPSP.N1AffineExplicitPhysicalNormalizer20260924.lintegral_affineExplicitNormalizedPhysicalDensity_eq_one
#print axioms VPSP.N1AffineExplicitPhysicalNormalizer20260924.affineExplicitNormalizedPhysicalMeasure_isProbability
