import Research.NoiseSelectedRectification.N1AffineExplicitSecondCoordinateGaussianMarginal20260924

/-!
# Determinant-one shear factorization of the explicit affine coordinate law

The literal shear `(a,t) ↦ (a+t,t)` sends the exact normalized coupled
coordinate law to the product of two centred variance-`1/2` Gaussian laws.
This is a joint pushforward theorem; it does not infer independence from
separate marginal identities.
-/

namespace VPSP.N1AffineCoupledShearProductLaw20260924

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open VPSP.G2_2AffineCoupledNormalEnvelope20260923
open VPSP.N1AffineExplicitPhysicalNormalizer20260924
open VPSP.N1AffineNormalizedCoordinateLaw20260924
open VPSP.N1AffineExplicitSecondCoordinateGaussianMarginal20260924

noncomputable section

/-- The determinant-one shear which exposes the two independent quadratic
factors in the coupled exponent. -/
def affineCoupledGaussianShear (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + p.2, p.2)

theorem measurable_affineCoupledGaussianShear :
    Measurable affineCoupledGaussianShear := by
  exact (measurable_fst.add measurable_snd).prodMk measurable_snd

theorem measurePreserving_affineCoupledGaussianShear :
    MeasurePreserving affineCoupledGaussianShear
      ((volume : Measure ℝ).prod volume)
      ((volume : Measure ℝ).prod volume) := by
  exact measurePreserving_add_prod volume volume

/-- Generic transport of a density which is literally pulled back through a
measurable map. -/
theorem map_withDensity_comp
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (mu : Measure A) (f : A → B) (w : B → ℝ≥0∞)
    (hf : Measurable f) (hw : Measurable w) :
    Measure.map f (mu.withDensity (fun x => w (f x))) =
      (Measure.map f mu).withDensity w := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hs.preimage hf)]
  rw [withDensity_apply w hs, ← lintegral_indicator hs w]
  rw [← lintegral_indicator (hs.preimage hf) (fun x => w (f x))]
  rw [lintegral_map (hw.indicator hs) hf]
  apply lintegral_congr
  intro x
  by_cases hx : f x ∈ s <;> simp [Set.indicator, hx]

theorem ofReal_sqrt_pi_mul_self :
    ENNReal.ofReal (Real.sqrt Real.pi) *
        ENNReal.ofReal (Real.sqrt Real.pi) =
      ENNReal.ofReal Real.pi := by
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  congr 1
  rw [← pow_two]
  exact Real.sq_sqrt Real.pi_pos.le

theorem ofReal_sqrt_pi_ne_zero :
    ENNReal.ofReal (Real.sqrt Real.pi) ≠ 0 := by
  exact ne_of_gt (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.2 Real.pi_pos))

theorem ofReal_sqrt_pi_ne_top :
    ENNReal.ofReal (Real.sqrt Real.pi) ≠ ∞ := ENNReal.ofReal_ne_top

/-- The previously identified half-variance density is equivalently the unit
Gaussian factor divided by its mass `sqrt pi`. -/
theorem affineSecondCoordinateGaussianDensity_eq_unit_div_sqrt_pi (x : ℝ) :
    affineSecondCoordinateGaussianDensity x =
      affineUnitGaussianDensity x /
        ENNReal.ofReal (Real.sqrt Real.pi) := by
  unfold affineSecondCoordinateGaussianDensity
  rw [← ofReal_sqrt_pi_mul_self]
  exact ENNReal.mul_div_mul_left _ _
    ofReal_sqrt_pi_ne_zero ofReal_sqrt_pi_ne_top

/-- Pointwise joint factorization after the literal shear. -/
theorem affineNormalizedCoupledDensity_eq_sheared_gaussianPDF_product
    (p : ℝ × ℝ) :
    affineNormalizedCoupledDensity p =
      gaussianPDF 0 (1 / 2 : ℝ≥0) (affineCoupledGaussianShear p).1 *
        gaussianPDF 0 (1 / 2 : ℝ≥0) (affineCoupledGaussianShear p).2 := by
  rw [← affineSecondCoordinateGaussianDensity_eq_gaussianPDF,
    ← affineSecondCoordinateGaussianDensity_eq_gaussianPDF]
  rw [affineSecondCoordinateGaussianDensity_eq_unit_div_sqrt_pi,
    affineSecondCoordinateGaussianDensity_eq_unit_div_sqrt_pi]
  unfold affineNormalizedCoupledDensity affineCoupledGaussianShear
  rw [affineCoupledDensity_eq_unitGaussian_mul]
  rw [← ofReal_sqrt_pi_mul_self]
  simp_rw [ENNReal.div_eq_inv_mul]
  rw [ENNReal.mul_inv (Or.inl ofReal_sqrt_pi_ne_zero)
    (Or.inl ofReal_sqrt_pi_ne_top)]
  ac_rfl

theorem measurable_sheared_gaussianPDF_product :
    Measurable (fun p : ℝ × ℝ =>
      gaussianPDF 0 (1 / 2 : ℝ≥0) p.1 *
        gaussianPDF 0 (1 / 2 : ℝ≥0) p.2) := by
  exact ((measurable_gaussianPDF 0 (1 / 2 : ℝ≥0)).comp measurable_fst).mul
    ((measurable_gaussianPDF 0 (1 / 2 : ℝ≥0)).comp measurable_snd)

/-- The exact coupled coordinate law becomes a product law under the
determinant-one shear. -/
theorem map_affineCoupledGaussianShear_normalizedCoupled_eq_gaussian_prod :
    Measure.map affineCoupledGaussianShear affineNormalizedCoupledMeasure =
      (gaussianReal 0 (1 / 2 : ℝ≥0)).prod
        (gaussianReal 0 (1 / 2 : ℝ≥0)) := by
  let w : ℝ × ℝ → ℝ≥0∞ := fun p =>
    gaussianPDF 0 (1 / 2 : ℝ≥0) p.1 *
      gaussianPDF 0 (1 / 2 : ℝ≥0) p.2
  have hw : Measurable w := measurable_sheared_gaussianPDF_product
  have hdensity : affineNormalizedCoupledDensity =
      fun p => w (affineCoupledGaussianShear p) := by
    funext p
    exact affineNormalizedCoupledDensity_eq_sheared_gaussianPDF_product p
  unfold affineNormalizedCoupledMeasure
  rw [hdensity]
  rw [map_withDensity_comp _ _ _ measurable_affineCoupledGaussianShear hw]
  rw [measurePreserving_affineCoupledGaussianShear.map_eq]
  rw [gaussianReal_of_var_ne_zero 0
      (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)]
  exact (prod_withDensity
    (measurable_gaussianPDF 0 (1 / 2 : ℝ≥0))
    (measurable_gaussianPDF 0 (1 / 2 : ℝ≥0))).symm

end
end VPSP.N1AffineCoupledShearProductLaw20260924

#print axioms VPSP.N1AffineCoupledShearProductLaw20260924.affineNormalizedCoupledDensity_eq_sheared_gaussianPDF_product
#print axioms VPSP.N1AffineCoupledShearProductLaw20260924.map_affineCoupledGaussianShear_normalizedCoupled_eq_gaussian_prod
