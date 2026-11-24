import Research.NoiseSelectedRectification.N1AffineCoupledCrossCovariance20260924

/-!
# Joint moment-generating function of the explicit affine coordinate law

Every scalar linear functional of the exact coupled law has the explicit
centred Gaussian MGF dictated by the registered shear product factorization.
-/

namespace VPSP.N1AffineCoupledJointMGF20260924

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open VPSP.N1AffineNormalizedCoordinateLaw20260924
open VPSP.N1AffineCoupledShearProductLaw20260924
open VPSP.N1AffineCoupledCrossCovariance20260924

noncomputable section

theorem mgf_fst_halfGaussianProd (u : ℝ) :
    mgf (fun p : ℝ × ℝ => p.1) halfGaussianProd u =
      Real.exp (u ^ 2 / 4) := by
  rw [← congrFun (mgf_id_map measurable_fst.aemeasurable) u]
  rw [measurePreserving_fst.map_eq]
  rw [mgf_id_gaussianReal]
  norm_num
  ring

theorem mgf_snd_halfGaussianProd (u : ℝ) :
    mgf (fun p : ℝ × ℝ => p.2) halfGaussianProd u =
      Real.exp (u ^ 2 / 4) := by
  rw [← congrFun (mgf_id_map measurable_snd.aemeasurable) u]
  rw [measurePreserving_snd.map_eq]
  rw [mgf_id_gaussianReal]
  norm_num
  ring

theorem mgf_const_mul_fst_halfGaussianProd (c u : ℝ) :
    mgf (fun p : ℝ × ℝ => c * p.1) halfGaussianProd u =
      Real.exp (c ^ 2 * u ^ 2 / 4) := by
  rw [mgf_const_mul, mgf_fst_halfGaussianProd]
  congr 1
  ring

theorem mgf_const_mul_snd_halfGaussianProd (c u : ℝ) :
    mgf (fun p : ℝ × ℝ => c * p.2) halfGaussianProd u =
      Real.exp (c ^ 2 * u ^ 2 / 4) := by
  rw [mgf_const_mul, mgf_snd_halfGaussianProd]
  congr 1
  ring

theorem mgf_linear_halfGaussianProd (s r u : ℝ) :
    mgf (fun p : ℝ × ℝ => s * p.1 + (r - s) * p.2)
        halfGaussianProd u =
      Real.exp (((s ^ 2 + (r - s) ^ 2) * u ^ 2) / 4) := by
  have hindep : IndepFun
      (fun p : ℝ × ℝ => s * p.1)
      (fun p : ℝ × ℝ => (r - s) * p.2)
      halfGaussianProd := by
    exact indepFun_prod₀ (by fun_prop) (by fun_prop)
  have hadd := hindep.mgf_add' (t := u) (by fun_prop) (by fun_prop)
  change mgf
      ((fun p : ℝ × ℝ => s * p.1) +
        (fun p : ℝ × ℝ => (r - s) * p.2))
      halfGaussianProd u = _
  rw [hadd, mgf_const_mul_fst_halfGaussianProd,
    mgf_const_mul_snd_halfGaussianProd, ← Real.exp_add]
  congr 1
  ring

/-- Exact joint MGF of every scalar linear functional of `(a,t)`. -/
theorem mgf_affineNormalizedCoupled_linear (s r u : ℝ) :
    mgf (fun p : ℝ × ℝ => s * p.1 + r * p.2)
        affineNormalizedCoupledMeasure u =
      Real.exp (((s ^ 2 + (r - s) ^ 2) * u ^ 2) / 4) := by
  let L : ℝ × ℝ → ℝ := fun p => s * p.1 + r * p.2
  let K : ℝ × ℝ → ℝ := fun p => s * p.1 + (r - s) * p.2
  have hstrong : AEStronglyMeasurable
      (fun p => Real.exp (u * K p))
      (Measure.map affineCoupledGaussianShear affineNormalizedCoupledMeasure) := by
    rw [map_affineCoupledGaussianShear_normalizedCoupled_eq_gaussian_prod]
    fun_prop
  have hmap := mgf_map
    measurable_affineCoupledGaussianShear.aemeasurable hstrong
  have hcomp : K ∘ affineCoupledGaussianShear = L := by
    funext p
    dsimp [K, L, affineCoupledGaussianShear]
    ring
  rw [map_affineCoupledGaussianShear_normalizedCoupled_eq_gaussian_prod] at hmap
  change mgf L affineNormalizedCoupledMeasure u = _
  rw [← hcomp]
  rw [← hmap]
  exact mgf_linear_halfGaussianProd s r u

theorem affineCoupled_covarianceQuadraticForm (s r : ℝ) :
    s ^ 2 + (r - s) ^ 2 = 2 * s ^ 2 - 2 * s * r + r ^ 2 := by
  ring

end
end VPSP.N1AffineCoupledJointMGF20260924

#print axioms VPSP.N1AffineCoupledJointMGF20260924.mgf_linear_halfGaussianProd
#print axioms VPSP.N1AffineCoupledJointMGF20260924.mgf_affineNormalizedCoupled_linear
#print axioms VPSP.N1AffineCoupledJointMGF20260924.affineCoupled_covarianceQuadraticForm
