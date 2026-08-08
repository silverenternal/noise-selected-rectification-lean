import Research.NoiseSelectedRectification.RadialTwistPositiveNoisePosterior
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Planar affine Gaussian kernel disintegration

This module proves the measure-level fact that was deliberately absent from
the Mehler-normalization files: an independent planar standard Gaussian,
after a nondegenerate scalar affine map, has exactly the planar additive
Gaussian density used by the positive-noise posterior.

The proof is coordinatewise.  It uses the real Gaussian affine-map theorems,
`Measure.map_prod_map`, and `prod_withDensity`; a formal identity between
kernel *functions* alone is not used as a substitute for a pushforward law.
-/

namespace VPSP.PlanarGaussianAffineKernelDisintegration

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistProbability
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoisePosterior

noncomputable section

abbrev Point : Type := ℝ × ℝ

private def affineVariance (s : ℝ) : ℝ≥0 :=
  NNReal.mk (s ^ 2) (sq_nonneg s)

/-- The two coordinate Gaussian PDFs multiply to the actual planar additive
kernel, with its Lebesgue normalization. -/
private theorem additiveGaussianKernel_eq_product_gaussianPDF
    {s : ℝ} (hs : s ≠ 0) (m z : Point) :
    additiveGaussianKernel (s ^ 2) m z =
      gaussianPDF m.1 (affineVariance s) z.1 *
        gaussianPDF m.2 (affineVariance s) z.2 := by
  unfold additiveGaussianKernel additiveGaussianKernelReal gaussianPDF gaussianPDFReal radiusSquared
  rw [← ENNReal.ofReal_mul]
  · congr 1
    unfold affineVariance
    simp only [NNReal.coe_mk]
    have hpos : 0 < s ^ 2 := sq_pos_of_ne_zero hs
    rw [show (2 * Real.pi * s ^ 2)⁻¹ =
      (Real.sqrt (2 * Real.pi * s ^ 2))⁻¹ ^ 2 by
      rw [inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi * s ^ 2)]]
    simp only [Prod.fst_sub, Prod.snd_sub]
    rw [show -((z.1 - m.1) ^ 2 + (z.2 - m.2) ^ 2) / (2 * s ^ 2) =
       -(z.1 - m.1) ^ 2 / (2 * s ^ 2) +
         -(z.2 - m.2) ^ 2 / (2 * s ^ 2) by ring]
    rw [Real.exp_add]
    ring
  · exact mul_nonneg (by positivity) (Real.exp_pos _).le

private theorem map_affine_gaussianReal (m s : ℝ) :
    Measure.map (fun w : ℝ => m + s * w) (gaussianReal 0 1) =
      gaussianReal m (affineVariance s) := by
  rw [show (fun w : ℝ => m + s * w) =
      (fun u : ℝ => u + m) ∘ (fun w : ℝ => s * w) by
      funext w
      simp only [Function.comp_apply]
      ring]
  rw [← Measure.map_map (by fun_prop) (by fun_prop)]
  rw [gaussianReal_map_const_mul, gaussianReal_map_add_const]
  congr 2
  · simp
  · simp [affineVariance]

/-- The exact law of `m + s W` for planar standard Gaussian `W`, expressed
with the same additive kernel used in the posterior numerator/denominator.
The nonzero scale condition is essential: at `s = 0` the law is a Dirac mass,
not a Lebesgue density. -/
theorem map_affine_standardGaussianMeasure
    {s : ℝ} (hs : s ≠ 0) (m : Point) :
    Measure.map (fun w : Point => m + s • w) standardGaussianMeasure =
      volume.withDensity (additiveGaussianKernel (s ^ 2) m) := by
  rw [standardGaussianMeasure_eq_prod]
  rw [show (fun w : Point => m + s • w) =
      Prod.map (fun w : ℝ => m.1 + s * w) (fun w : ℝ => m.2 + s * w) by
      funext w
      ext <;> simp [smul_eq_mul]]
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  rw [map_affine_gaussianReal, map_affine_gaussianReal]
  have hvariance : affineVariance s ≠ 0 := by
    apply ne_of_gt
    change 0 < s ^ 2
    exact sq_pos_of_ne_zero hs
  rw [gaussianReal_of_var_ne_zero _ hvariance,
    gaussianReal_of_var_ne_zero _ hvariance,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    ← Measure.volume_eq_prod]
  congr 1
  funext z
  simpa [affineVariance] using
    (additiveGaussianKernel_eq_product_gaussianPDF hs m z).symm

/-- The affine law specialized to the positive-noise scale of the OU
observation.  This is the exact conditional distribution of the observation
after the latent source point, hence its contracted centre, has been fixed. -/
theorem map_ou_noise_standardGaussianMeasure
    {c t : ℝ} (hc : 0 < c) (ht : t < 1) (m : Point) :
    Measure.map (fun w : Point => m + ouPosteriorNoiseScale c t • w)
      standardGaussianMeasure =
      volume.withDensity (posteriorAdditiveKernel c t m) := by
  have hs : ouPosteriorNoiseScale c t ≠ 0 := by
    unfold ouPosteriorNoiseScale
    exact mul_ne_zero (ne_of_gt (sub_pos.mpr ht))
      (ne_of_gt (Real.sqrt_pos.2 hc))
  rw [map_affine_standardGaussianMeasure hs m,
    sq_ouPosteriorNoiseScale hc.le]
  rfl

end

end VPSP.PlanarGaussianAffineKernelDisintegration

#print axioms VPSP.PlanarGaussianAffineKernelDisintegration.map_affine_standardGaussianMeasure
#print axioms VPSP.PlanarGaussianAffineKernelDisintegration.map_ou_noise_standardGaussianMeasure
