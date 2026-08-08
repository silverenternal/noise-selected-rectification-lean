import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Inv
import Research.NoiseSelectedRectification.RadialTwistPosteriorDenominatorSpatialModulus
import Research.NoiseSelectedRectification.RadialTwistPosteriorNumeratorSpatialModulus

/-!
# Observation derivatives of the actual planar posterior kernel

The RLF route cannot get a derivative estimate by differentiating an already
formed quotient only on compact balls.  This file starts at the genuine
Lebesgue Gaussian likelihood used in the posterior numerator and denominator.
It proves the two coordinate derivative formulae with their exact variance
factor, carries both denominator and numerator coordinates through locally
dominated source integration, and assembles the four scalar quotient-rule
derivatives of the actual posterior velocity.  The result is fixed-refresh
and pointwise in the observation: no global Gaussian Sobolev estimate or RLF
conclusion is claimed here.
-/

namespace VPSP.RadialTwistPosteriorKernelObservationDerivative

open Filter MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.GaussianRadialTwistProbability
open VPSP.GaussianRadialTwistFlow
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistPositiveNoiseNumerator
open VPSP.PosteriorMultibranchQuotient
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus
open VPSP.RadialTwistPosteriorNumeratorSpatialModulus

noncomputable section

/-- Exact first observation-coordinate derivative of the real planar
likelihood.  The `v⁻¹` factor is retained explicitly; it is the term whose
source and target tails must be controlled before an RLF conclusion. -/
theorem hasDerivAt_additiveGaussianKernelReal_fst
    {v : ℝ} (hv : 0 < v) (m z : ℝ × ℝ) :
    HasDerivAt
      (fun q : ℝ => additiveGaussianKernelReal v m (q, z.2))
      (-(z.1 - m.1) / v * additiveGaussianKernelReal v m z) z.1 := by
  let a : ℝ := (2 * Real.pi * v)⁻¹
  let d : ℝ := z.2 - m.2
  have hsub : HasDerivAt (fun q : ℝ => q - m.1) 1 z.1 := by
    simpa using (hasDerivAt_id z.1).sub_const m.1
  have hsq := hsub.pow 2
  have hconst : HasDerivAt (fun _q : ℝ => d ^ 2) 0 z.1 := hasDerivAt_const _ _
  have hsum := hsq.add hconst
  have hquot := hsum.div_const (2 * v)
  have hneg := hquot.neg
  have hexp := hneg.exp
  have hscaled := hexp.const_mul a
  refine (hscaled.congr_of_eventuallyEq ?_).congr_deriv ?_
  · exact Filter.Eventually.of_forall fun q => by
      dsimp [a, d]
      unfold additiveGaussianKernelReal radiusSquared
      simp only [Prod.fst_sub, Prod.snd_sub]
      congr 2
      ring
  · dsimp [a, d]
    unfold additiveGaussianKernelReal radiusSquared
    simp only [Prod.fst_sub, Prod.snd_sub]
    field_simp [ne_of_gt hv]
    ring

/-- Exact second observation-coordinate derivative of the same kernel. -/
theorem hasDerivAt_additiveGaussianKernelReal_snd
    {v : ℝ} (hv : 0 < v) (m z : ℝ × ℝ) :
    HasDerivAt
      (fun q : ℝ => additiveGaussianKernelReal v m (z.1, q))
      (-(z.2 - m.2) / v * additiveGaussianKernelReal v m z) z.2 := by
  let a : ℝ := (2 * Real.pi * v)⁻¹
  let d : ℝ := z.1 - m.1
  have hsub : HasDerivAt (fun q : ℝ => q - m.2) 1 z.2 := by
    simpa using (hasDerivAt_id z.2).sub_const m.2
  have hsq := hsub.pow 2
  have hconst : HasDerivAt (fun _q : ℝ => d ^ 2) 0 z.2 := hasDerivAt_const _ _
  have hsum := hconst.add hsq
  have hquot := hsum.div_const (2 * v)
  have hneg := hquot.neg
  have hexp := hneg.exp
  have hscaled := hexp.const_mul a
  refine (hscaled.congr_of_eventuallyEq ?_).congr_deriv ?_
  · exact Filter.Eventually.of_forall fun q => by
      dsimp [a, d]
      unfold additiveGaussianKernelReal radiusSquared
      simp only [Prod.fst_sub, Prod.snd_sub]
      congr 2
      ring
  · dsimp [a, d]
    unfold additiveGaussianKernelReal radiusSquared
    simp only [Prod.fst_sub, Prod.snd_sub]
    field_simp [ne_of_gt hv]
    ring

/-- The first coordinate formula in `deriv` form.  This is the exact
integrand required for a future justified differentiation-under-the-source-
integral step. -/
theorem deriv_additiveGaussianKernelReal_fst
    {v : ℝ} (hv : 0 < v) (m z : ℝ × ℝ) :
    deriv (fun q : ℝ => additiveGaussianKernelReal v m (q, z.2)) z.1 =
      -(z.1 - m.1) / v * additiveGaussianKernelReal v m z :=
  (hasDerivAt_additiveGaussianKernelReal_fst hv m z).deriv

/-- The second coordinate formula in `deriv` form. -/
theorem deriv_additiveGaussianKernelReal_snd
    {v : ℝ} (hv : 0 < v) (m z : ℝ × ℝ) :
    deriv (fun q : ℝ => additiveGaussianKernelReal v m (z.1, q)) z.2 =
      -(z.2 - m.2) / v * additiveGaussianKernelReal v m z :=
  (hasDerivAt_additiveGaussianKernelReal_snd hv m z).deriv

/-- The displayed first-coordinate likelihood derivative, packaged as a
source-integrand rather than as an informal score. -/
def additiveGaussianKernelReal_observationFstDerivative
    (v : ℝ) (m z : ℝ × ℝ) : ℝ :=
  -(z.1 - m.1) / v * additiveGaussianKernelReal v m z

/-- The displayed second-coordinate likelihood derivative. -/
def additiveGaussianKernelReal_observationSndDerivative
    (v : ℝ) (m z : ℝ × ℝ) : ℝ :=
  -(z.2 - m.2) / v * additiveGaussianKernelReal v m z

/-- Exact pointwise source/target envelope for the first signed observation
derivative.  Crucially, the proof keeps both the `v⁻¹` score factor and the
real Gaussian kernel; no false uniform kernel-height bound is introduced. -/
theorem abs_additiveGaussianKernelReal_observationFstDerivative_le
    {v : ℝ} (hv : 0 < v) (m z : ℝ × ℝ) :
    |additiveGaussianKernelReal_observationFstDerivative v m z| ≤
      (2 * Real.pi * v)⁻¹ * ((‖z‖ + ‖m‖) / v) := by
  have hz1 : |z.1| ≤ ‖z‖ := by
    simpa [Real.norm_eq_abs] using norm_fst_le z
  have hm1 : |m.1| ≤ ‖m‖ := by
    simpa [Real.norm_eq_abs] using norm_fst_le m
  have hcoordinate : |z.1 - m.1| ≤ ‖z‖ + ‖m‖ := by
    calc
      |z.1 - m.1| ≤ |z.1| + |m.1| := abs_sub _ _
      _ ≤ ‖z‖ + ‖m‖ := add_le_add hz1 hm1
  have hkernel_nonneg : 0 ≤ additiveGaussianKernelReal v m z :=
    additiveGaussianKernelReal_nonneg hv m z
  have hkernel_le : additiveGaussianKernelReal v m z ≤ (2 * Real.pi * v)⁻¹ :=
    additiveGaussianKernelReal_le_prefactor hv m z
  have hscore_nonneg : 0 ≤ |z.1 - m.1| / v :=
    div_nonneg (abs_nonneg _) hv.le
  have htarget_nonneg : 0 ≤ (‖z‖ + ‖m‖) / v :=
    div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) hv.le
  unfold additiveGaussianKernelReal_observationFstDerivative
  calc
    |-(z.1 - m.1) / v * additiveGaussianKernelReal v m z| =
        (|z.1 - m.1| / v) * additiveGaussianKernelReal v m z := by
      rw [abs_mul, abs_div, abs_neg, abs_of_pos hv, abs_of_nonneg hkernel_nonneg]
    _ ≤ ((‖z‖ + ‖m‖) / v) * additiveGaussianKernelReal v m z := by
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hcoordinate hv.le) hkernel_nonneg
    _ ≤ ((‖z‖ + ‖m‖) / v) * (2 * Real.pi * v)⁻¹ := by
      exact mul_le_mul_of_nonneg_left hkernel_le htarget_nonneg
    _ = _ := by ring

/-- Symmetric source/target envelope for the second signed observation
derivative. -/
theorem abs_additiveGaussianKernelReal_observationSndDerivative_le
    {v : ℝ} (hv : 0 < v) (m z : ℝ × ℝ) :
    |additiveGaussianKernelReal_observationSndDerivative v m z| ≤
      (2 * Real.pi * v)⁻¹ * ((‖z‖ + ‖m‖) / v) := by
  have hz2 : |z.2| ≤ ‖z‖ := by
    simpa [Real.norm_eq_abs] using norm_snd_le z
  have hm2 : |m.2| ≤ ‖m‖ := by
    simpa [Real.norm_eq_abs] using norm_snd_le m
  have hcoordinate : |z.2 - m.2| ≤ ‖z‖ + ‖m‖ := by
    calc
      |z.2 - m.2| ≤ |z.2| + |m.2| := abs_sub _ _
      _ ≤ ‖z‖ + ‖m‖ := add_le_add hz2 hm2
  have hkernel_nonneg : 0 ≤ additiveGaussianKernelReal v m z :=
    additiveGaussianKernelReal_nonneg hv m z
  have hkernel_le : additiveGaussianKernelReal v m z ≤ (2 * Real.pi * v)⁻¹ :=
    additiveGaussianKernelReal_le_prefactor hv m z
  have htarget_nonneg : 0 ≤ (‖z‖ + ‖m‖) / v :=
    div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) hv.le
  unfold additiveGaussianKernelReal_observationSndDerivative
  calc
    |-(z.2 - m.2) / v * additiveGaussianKernelReal v m z| =
        (|z.2 - m.2| / v) * additiveGaussianKernelReal v m z := by
      rw [abs_mul, abs_div, abs_neg, abs_of_pos hv, abs_of_nonneg hkernel_nonneg]
    _ ≤ ((‖z‖ + ‖m‖) / v) * additiveGaussianKernelReal v m z := by
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hcoordinate hv.le) hkernel_nonneg
    _ ≤ ((‖z‖ + ‖m‖) / v) * (2 * Real.pi * v)⁻¹ := by
      exact mul_le_mul_of_nonneg_left hkernel_le htarget_nonneg
    _ = _ := by ring

/-- A source-linear signed-derivative envelope is integrable against the
actual standard-Gaussian source law.  This is a fixed-positive-variance
statement: the constant deliberately retains its inverse powers of `v`. -/
theorem observationDerivativeSourceLinearMajorant_integrable
    {v : ℝ} (hv : 0 < v) (c t R : ℝ) :
    Integrable (fun x : ℝ × ℝ =>
      (2 * Real.pi * v)⁻¹ *
        ((R + contractedInterpolationGrowth c t * ‖x‖) / v))
      standardGaussianMeasure := by
  letI : IsFiniteMeasure standardGaussianMeasure := by infer_instance
  let P : ℝ := (2 * Real.pi * v)⁻¹
  let L : ℝ := contractedInterpolationGrowth c t
  have hnorm : Integrable (fun x : ℝ × ℝ => ‖x‖) standardGaussianMeasure :=
    (position_memLp_two.integrable (by norm_num)).norm
  have hlinear : Integrable (fun x : ℝ × ℝ => R + L * ‖x‖)
      standardGaussianMeasure :=
    (integrable_const R).add (hnorm.const_mul L)
  have hfun : (fun x : ℝ × ℝ => P * ((R + L * ‖x‖) / v)) =
      fun x => (P / v) * (R + L * ‖x‖) := by
    funext x
    field_simp [ne_of_gt hv]
  rw [hfun]
  exact hlinear.const_mul _

/-- The target-specialized source envelope used by the two coordinate
derivatives. -/
theorem observationDerivativeSourceMajorant_integrable
    {v : ℝ} (hv : 0 < v) (c t : ℝ) (z : ℝ × ℝ) :
    Integrable (fun x : ℝ × ℝ =>
      (2 * Real.pi * v)⁻¹ *
        ((‖z‖ + contractedInterpolationGrowth c t * ‖x‖) / v))
      standardGaussianMeasure :=
  observationDerivativeSourceLinearMajorant_integrable hv c t ‖z‖

/-- Replacing one observation coordinate moves the product point by exactly
the corresponding scalar displacement.  This elementary geometry supplies a
single local domination radius for differentiation under the source integral. -/
theorem norm_replace_fst_le_norm_add_abs_sub (z : ℝ × ℝ) (q : ℝ) :
    ‖(q, z.2)‖ ≤ ‖z‖ + |q - z.1| := by
  have hsplit : (q, z.2) = z + (q - z.1, 0) := by
    ext <;> dsimp <;> ring
  rw [hsplit]
  calc
    ‖z + (q - z.1, 0)‖ ≤ ‖z‖ + ‖(q - z.1, 0)‖ := norm_add_le _ _
    _ = ‖z‖ + |q - z.1| := by
      simp [Real.norm_eq_abs]

/-- Second-coordinate form of the same local replacement estimate. -/
theorem norm_replace_snd_le_norm_add_abs_sub (z : ℝ × ℝ) (q : ℝ) :
    ‖(z.1, q)‖ ≤ ‖z‖ + |q - z.2| := by
  have hsplit : (z.1, q) = z + (0, q - z.2) := by
    ext <;> dsimp <;> ring
  rw [hsplit]
  calc
    ‖z + (0, q - z.2)‖ ≤ ‖z‖ + ‖(0, q - z.2)‖ := norm_add_le _ _
    _ = ‖z‖ + |q - z.2| := by
      simp [Real.norm_eq_abs]

/-- Fixed-parameter Gaussian source majorant for every scalar coordinate of
the observation derivative of the actual numerator integrand.  It retains
both the likelihood-score term and the derivative of the explicit
observation displacement. -/
def numeratorObservationDerivativeSourceMajorant (c t : ℝ) (z x : ℝ × ℝ) : ℝ :=
  (2 * Real.pi * ouPosteriorVariance c t)⁻¹ *
    (|(1 - t)⁻¹| / ouPosteriorVariance c t *
        ((‖z‖ + contractedInterpolationGrowth c t * ‖x‖) *
          (2 * ‖x‖ + ‖z‖)) + |(1 - t)⁻¹|)

/-- The numerator-derivative source majorant is integrable at every fixed
positive refresh and preterminal time.  This is a real Gaussian-moment
statement; no uniform endpoint claim is made. -/
theorem numeratorObservationDerivativeSourceMajorant_integrable
    {c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    Integrable (numeratorObservationDerivativeSourceMajorant c t z)
      standardGaussianMeasure := by
  let v : ℝ := ouPosteriorVariance c t
  let L : ℝ := contractedInterpolationGrowth c t
  let P : ℝ := (2 * Real.pi * v)⁻¹
  let a : ℝ := |(1 - t)⁻¹|
  have hv : 0 < v := by
    simpa [v] using ouPosteriorVariance_pos hc ht
  have hquad : Integrable (fun x : ℝ × ℝ =>
      (‖z‖ + L * ‖x‖) * (2 * ‖x‖ + ‖z‖)) standardGaussianMeasure := by
    simpa [L] using contractedGrowth_velocityFactor_integrable c t ‖z‖
  have hsum : Integrable (fun x : ℝ × ℝ =>
      (P * (a / v)) * ((‖z‖ + L * ‖x‖) * (2 * ‖x‖ + ‖z‖)) + P * a)
      standardGaussianMeasure :=
    (hquad.const_mul (P * (a / v))).add (integrable_const (P * a))
  convert hsum using 1
  ext x
  simp only [numeratorObservationDerivativeSourceMajorant, v, L, P, a]
  ring

/-- A single coordinate of the radial-twist displacement has the exact
linear Gaussian-source bound needed by the numerator derivative majorant. -/
theorem abs_affineRadialTwist_sub_fst_le
    (κ : ℝ) (x z : ℝ × ℝ) :
    |(affineRadialTwist κ x - z).1| ≤ 2 * ‖x‖ + ‖z‖ := by
  have hcoordinate : |(affineRadialTwist κ x - z).1| ≤
      ‖affineRadialTwist κ x - z‖ := by
    simpa [Real.norm_eq_abs] using norm_fst_le (affineRadialTwist κ x - z)
  calc
    |(affineRadialTwist κ x - z).1| ≤ ‖affineRadialTwist κ x - z‖ := hcoordinate
    _ ≤ ‖affineRadialTwist κ x‖ + ‖z‖ := norm_sub_le _ _
    _ ≤ 2 * ‖x‖ + ‖z‖ := add_le_add (norm_affineRadialTwist_le_two κ x) le_rfl

/-- Second-coordinate form of `abs_affineRadialTwist_sub_fst_le`. -/
theorem abs_affineRadialTwist_sub_snd_le
    (κ : ℝ) (x z : ℝ × ℝ) :
    |(affineRadialTwist κ x - z).2| ≤ 2 * ‖x‖ + ‖z‖ := by
  have hcoordinate : |(affineRadialTwist κ x - z).2| ≤
      ‖affineRadialTwist κ x - z‖ := by
    simpa [Real.norm_eq_abs] using norm_snd_le (affineRadialTwist κ x - z)
  calc
    |(affineRadialTwist κ x - z).2| ≤ ‖affineRadialTwist κ x - z‖ := hcoordinate
    _ ≤ ‖affineRadialTwist κ x‖ + ‖z‖ := norm_sub_le _ _
    _ ≤ 2 * ‖x‖ + ‖z‖ := add_le_add (norm_affineRadialTwist_le_two κ x) le_rfl

/-- The first diagonal coordinate derivative of the actual numerator
integrand is dominated by the explicit integrable source majorant. -/
theorem abs_posteriorNumeratorIntegrand_fst_fst_derivative_le_majorant
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z x : ℝ × ℝ) :
    |additiveGaussianKernelReal_observationFstDerivative
        (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z *
        ((1 - t)⁻¹ * (affineRadialTwist κ x - z).1) -
      additiveGaussianKernelReal (ouPosteriorVariance c t)
        (ouContractedInterpolation κ c t x) z * (1 - t)⁻¹| ≤
      numeratorObservationDerivativeSourceMajorant c t z x := by
  let v : ℝ := ouPosteriorVariance c t
  let L : ℝ := contractedInterpolationGrowth c t
  let P : ℝ := (2 * Real.pi * v)⁻¹
  let a : ℝ := |(1 - t)⁻¹|
  let m : ℝ × ℝ := ouContractedInterpolation κ c t x
  have hv : 0 < v := by
    simpa [v] using ouPosteriorVariance_pos hc ht
  have hP : 0 ≤ P := by
    dsimp [P]
    exact (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) hv)).le
  have hL : 0 ≤ L := by
    simpa [L] using contractedInterpolationGrowth_nonneg c t
  have ha : 0 ≤ a := abs_nonneg _
  have hL : 0 ≤ L := contractedInterpolationGrowth_nonneg c t
  have hcentre : ‖m‖ ≤ L * ‖x‖ := by
    simpa [m, L] using norm_ouContractedInterpolation_le_growth κ c t x
  have hdistance : ‖z‖ + ‖m‖ ≤ ‖z‖ + L * ‖x‖ :=
    add_le_add le_rfl hcentre
  have hratio : (‖z‖ + ‖m‖) / v ≤ (‖z‖ + L * ‖x‖) / v :=
    div_le_div_of_nonneg_right hdistance hv.le
  have hscore : |additiveGaussianKernelReal_observationFstDerivative v m z| ≤
      P * ((‖z‖ + L * ‖x‖) / v) := by
    calc
      |additiveGaussianKernelReal_observationFstDerivative v m z| ≤
          P * ((‖z‖ + ‖m‖) / v) := by
        simpa [P] using
          abs_additiveGaussianKernelReal_observationFstDerivative_le hv m z
      _ ≤ P * ((‖z‖ + L * ‖x‖) / v) :=
        mul_le_mul_of_nonneg_left hratio hP
  have hdisplacement : |(affineRadialTwist κ x - z).1| ≤ 2 * ‖x‖ + ‖z‖ :=
    abs_affineRadialTwist_sub_fst_le κ x z
  have hkernel_nonneg : 0 ≤ additiveGaussianKernelReal v m z :=
    additiveGaussianKernelReal_nonneg hv m z
  have hkernel : additiveGaussianKernelReal v m z ≤ P := by
    simpa [P] using additiveGaussianKernelReal_le_prefactor hv m z
  have hscore_nonneg : 0 ≤ P * ((‖z‖ + L * ‖x‖) / v) := by positivity
  have hdisp_nonneg : 0 ≤ 2 * ‖x‖ + ‖z‖ := by positivity
  have hfirst :
      |additiveGaussianKernelReal_observationFstDerivative v m z| *
          (a * |(affineRadialTwist κ x - z).1|) ≤
        (P * ((‖z‖ + L * ‖x‖) / v)) *
          (a * (2 * ‖x‖ + ‖z‖)) := by
    gcongr
  have hsecond : additiveGaussianKernelReal v m z * a ≤ P * a := by
    gcongr
  change |additiveGaussianKernelReal_observationFstDerivative v m z *
      ((1 - t)⁻¹ * (affineRadialTwist κ x - z).1) -
      additiveGaussianKernelReal v m z * (1 - t)⁻¹| ≤
    P * (a / v * ((‖z‖ + L * ‖x‖) * (2 * ‖x‖ + ‖z‖)) + a)
  calc
    |additiveGaussianKernelReal_observationFstDerivative v m z *
        ((1 - t)⁻¹ * (affineRadialTwist κ x - z).1) -
        additiveGaussianKernelReal v m z * (1 - t)⁻¹| ≤
      |additiveGaussianKernelReal_observationFstDerivative v m z| *
          (a * |(affineRadialTwist κ x - z).1|) +
        additiveGaussianKernelReal v m z * a := by
          calc
            |additiveGaussianKernelReal_observationFstDerivative v m z *
                ((1 - t)⁻¹ * (affineRadialTwist κ x - z).1) -
                additiveGaussianKernelReal v m z * (1 - t)⁻¹| ≤
              |additiveGaussianKernelReal_observationFstDerivative v m z *
                ((1 - t)⁻¹ * (affineRadialTwist κ x - z).1)| +
              |additiveGaussianKernelReal v m z * (1 - t)⁻¹| := abs_sub _ _
            _ = |additiveGaussianKernelReal_observationFstDerivative v m z| *
                  (a * |(affineRadialTwist κ x - z).1|) +
                additiveGaussianKernelReal v m z * a := by
                  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hkernel_nonneg]
    _ ≤ (P * ((‖z‖ + L * ‖x‖) / v)) *
          (a * (2 * ‖x‖ + ‖z‖)) + P * a := add_le_add hfirst hsecond
    _ = P * (a / v * ((‖z‖ + L * ‖x‖) * (2 * ‖x‖ + ‖z‖)) + a) := by ring

/-- The diagonal majorant in the second observation coordinate.  It is
proved separately because the sign and displacement term are real parts of
the actual likelihood/velocity integrand, not consequences of a notation
change. -/
theorem abs_posteriorNumeratorIntegrand_snd_snd_derivative_le_majorant
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z x : ℝ × ℝ) :
    |additiveGaussianKernelReal_observationSndDerivative
        (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z *
        ((1 - t)⁻¹ * (affineRadialTwist κ x - z).2) -
      additiveGaussianKernelReal (ouPosteriorVariance c t)
        (ouContractedInterpolation κ c t x) z * (1 - t)⁻¹| ≤
      numeratorObservationDerivativeSourceMajorant c t z x := by
  let v : ℝ := ouPosteriorVariance c t
  let L : ℝ := contractedInterpolationGrowth c t
  let P : ℝ := (2 * Real.pi * v)⁻¹
  let a : ℝ := |(1 - t)⁻¹|
  let m : ℝ × ℝ := ouContractedInterpolation κ c t x
  have hv : 0 < v := by simpa [v] using ouPosteriorVariance_pos hc ht
  have hP : 0 ≤ P := by
    dsimp [P]
    exact (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) hv)).le
  have hcentre : ‖m‖ ≤ L * ‖x‖ := by
    simpa [m, L] using norm_ouContractedInterpolation_le_growth κ c t x
  have hratio : (‖z‖ + ‖m‖) / v ≤ (‖z‖ + L * ‖x‖) / v :=
    div_le_div_of_nonneg_right (add_le_add le_rfl hcentre) hv.le
  have hscore : |additiveGaussianKernelReal_observationSndDerivative v m z| ≤
      P * ((‖z‖ + L * ‖x‖) / v) := by
    exact (abs_additiveGaussianKernelReal_observationSndDerivative_le hv m z).trans
      (mul_le_mul_of_nonneg_left hratio hP)
  have hdisp : |(affineRadialTwist κ x - z).2| ≤ 2 * ‖x‖ + ‖z‖ :=
    abs_affineRadialTwist_sub_snd_le κ x z
  have hkernel_nonneg : 0 ≤ additiveGaussianKernelReal v m z :=
    additiveGaussianKernelReal_nonneg hv m z
  have hkernel : additiveGaussianKernelReal v m z ≤ P := by
    simpa [P] using additiveGaussianKernelReal_le_prefactor hv m z
  have hscore_nonneg : 0 ≤ P * ((‖z‖ + L * ‖x‖) / v) := by
    have hL : 0 ≤ L := by simpa [L] using contractedInterpolationGrowth_nonneg c t
    exact mul_nonneg hP
      (div_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))) hv.le)
  have hfirst :
      |additiveGaussianKernelReal_observationSndDerivative v m z| *
          (a * |(affineRadialTwist κ x - z).2|) ≤
        (P * ((‖z‖ + L * ‖x‖) / v)) *
          (a * (2 * ‖x‖ + ‖z‖)) := by
    gcongr
  have hsecond : additiveGaussianKernelReal v m z * a ≤ P * a := by gcongr
  change |additiveGaussianKernelReal_observationSndDerivative v m z *
      ((1 - t)⁻¹ * (affineRadialTwist κ x - z).2) -
      additiveGaussianKernelReal v m z * (1 - t)⁻¹| ≤
    P * (a / v * ((‖z‖ + L * ‖x‖) * (2 * ‖x‖ + ‖z‖)) + a)
  calc
    |additiveGaussianKernelReal_observationSndDerivative v m z *
        ((1 - t)⁻¹ * (affineRadialTwist κ x - z).2) -
        additiveGaussianKernelReal v m z * (1 - t)⁻¹| ≤
      |additiveGaussianKernelReal_observationSndDerivative v m z| *
          (a * |(affineRadialTwist κ x - z).2|) +
        additiveGaussianKernelReal v m z * a := by
          calc
            |additiveGaussianKernelReal_observationSndDerivative v m z *
                ((1 - t)⁻¹ * (affineRadialTwist κ x - z).2) -
                additiveGaussianKernelReal v m z * (1 - t)⁻¹| ≤
              |additiveGaussianKernelReal_observationSndDerivative v m z *
                ((1 - t)⁻¹ * (affineRadialTwist κ x - z).2)| +
              |additiveGaussianKernelReal v m z * (1 - t)⁻¹| := abs_sub _ _
            _ = |additiveGaussianKernelReal_observationSndDerivative v m z| *
                  (a * |(affineRadialTwist κ x - z).2|) +
                additiveGaussianKernelReal v m z * a := by
                  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hkernel_nonneg]
    _ ≤ (P * ((‖z‖ + L * ‖x‖) / v)) *
          (a * (2 * ‖x‖ + ‖z‖)) + P * a := add_le_add hfirst hsecond
    _ = P * (a / v * ((‖z‖ + L * ‖x‖) * (2 * ‖x‖ + ‖z‖)) + a) := by ring

/-- The full first-diagonal numerator-integrand derivative is source
integrable.  This is the missing Bochner-integrability input for the first
coordinate numerator interchange, but does not by itself perform that
interchange. -/
theorem posteriorNumeratorIntegrand_fst_fst_derivative_integrable_source
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    Integrable (fun x : ℝ × ℝ =>
      additiveGaussianKernelReal_observationFstDerivative
        (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z *
        ((1 - t)⁻¹ * (affineRadialTwist κ x - z).1) -
      additiveGaussianKernelReal (ouPosteriorVariance c t)
        (ouContractedInterpolation κ c t x) z * (1 - t)⁻¹)
      standardGaussianMeasure := by
  apply (numeratorObservationDerivativeSourceMajorant_integrable hc ht z).mono'
  · have hderivative : Continuous (fun x : ℝ × ℝ =>
        additiveGaussianKernelReal_observationFstDerivative
          (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z) := by
      have hkernel : Continuous (fun m : ℝ × ℝ =>
          additiveGaussianKernelReal_observationFstDerivative
            (ouPosteriorVariance c t) m z) := by
        unfold additiveGaussianKernelReal_observationFstDerivative
          additiveGaussianKernelReal radiusSquared
        fun_prop
      exact hkernel.comp (continuous_ouContractedInterpolation κ c t)
    have hdisplacement : Continuous (fun x : ℝ × ℝ =>
        (1 - t)⁻¹ * (affineRadialTwist κ x - z).1) := by
      exact continuous_const.mul
        (continuous_fst.comp ((continuous_affineRadialTwist κ).sub continuous_const))
    have hkernel : Continuous (fun x : ℝ × ℝ =>
        additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation κ c t x) z) := by
      have hbase : Continuous (fun m : ℝ × ℝ =>
          additiveGaussianKernelReal (ouPosteriorVariance c t) m z) := by
        unfold additiveGaussianKernelReal radiusSquared
        fun_prop
      exact hbase.comp (continuous_ouContractedInterpolation κ c t)
    exact (hderivative.mul hdisplacement).sub (hkernel.mul continuous_const)
      |>.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact abs_posteriorNumeratorIntegrand_fst_fst_derivative_le_majorant hc ht z x

/-- A justified first-coordinate differentiation under the **actual source
Gaussian integral**.  The neighborhood is fixed in the observation coordinate
and the majorant retains the full contracted-centre growth and inverse
variance.  This is a denominator-kernel theorem, not yet a quotient theorem. -/
theorem hasDerivAt_sourceKernel_integral_fst
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    HasDerivAt
      (fun q : ℝ => ∫ x : ℝ × ℝ,
        additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation κ c t x) (q, z.2)
          ∂standardGaussianMeasure)
      (∫ x : ℝ × ℝ,
        additiveGaussianKernelReal_observationFstDerivative
          (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z
          ∂standardGaussianMeasure) z.1 := by
  let v : ℝ := ouPosteriorVariance c t
  let L : ℝ := contractedInterpolationGrowth c t
  let P : ℝ := (2 * Real.pi * v)⁻¹
  let F : ℝ → (ℝ × ℝ) → ℝ := fun q x =>
    additiveGaussianKernelReal v (ouContractedInterpolation κ c t x) (q, z.2)
  let F' : ℝ → (ℝ × ℝ) → ℝ := fun q x =>
    additiveGaussianKernelReal_observationFstDerivative
      v (ouContractedInterpolation κ c t x) (q, z.2)
  let B : (ℝ × ℝ) → ℝ := fun x =>
    P * ((‖z‖ + 1 + L * ‖x‖) / v)
  have hv : 0 < v := by
    simpa [v] using ouPosteriorVariance_pos hc ht
  have hP : 0 ≤ P := by
    dsimp [P]
    exact (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) hv)).le
  have hF_meas : ∀ᶠ q in nhds z.1, AEStronglyMeasurable (F q) standardGaussianMeasure :=
    Filter.Eventually.of_forall fun q =>
      (additiveGaussianKernelReal_integrable_source hv κ c t (q, z.2)).aestronglyMeasurable
  have hF_int : Integrable (F z.1) standardGaussianMeasure := by
    simpa [F, v] using additiveGaussianKernelReal_integrable_source hv κ c t z
  have hF'_meas : AEStronglyMeasurable (F' z.1) standardGaussianMeasure := by
    have hkernel : Continuous (fun m : ℝ × ℝ =>
        additiveGaussianKernelReal_observationFstDerivative v m z) := by
      unfold additiveGaussianKernelReal_observationFstDerivative
        additiveGaussianKernelReal radiusSquared
      fun_prop
    change AEStronglyMeasurable
      ((fun m : ℝ × ℝ => additiveGaussianKernelReal_observationFstDerivative v m z) ∘
        ouContractedInterpolation κ c t) standardGaussianMeasure
    exact (hkernel.comp (continuous_ouContractedInterpolation κ c t)).aestronglyMeasurable
  have hB_int : Integrable B standardGaussianMeasure := by
    simpa [B, P, L, add_assoc] using
      observationDerivativeSourceLinearMajorant_integrable hv c t (‖z‖ + 1)
  have hbound : ∀ᵐ x ∂standardGaussianMeasure,
      ∀ q ∈ Metric.closedBall z.1 1, ‖F' q x‖ ≤ B x :=
    Filter.Eventually.of_forall fun x q hq => by
      have hq' : |q - z.1| ≤ 1 := by
        simpa [Real.dist_eq] using hq
      have htarget : ‖(q, z.2)‖ ≤ ‖z‖ + 1 :=
        (norm_replace_fst_le_norm_add_abs_sub z q).trans
          (by linarith)
      have hcentre : ‖ouContractedInterpolation κ c t x‖ ≤ L * ‖x‖ := by
        simpa [L] using norm_ouContractedInterpolation_le_growth κ c t x
      have hinput : ‖(q, z.2)‖ + ‖ouContractedInterpolation κ c t x‖ ≤
          (‖z‖ + 1) + L * ‖x‖ := add_le_add htarget hcentre
      have hquotient :
          (‖(q, z.2)‖ + ‖ouContractedInterpolation κ c t x‖) / v ≤
            ((‖z‖ + 1) + L * ‖x‖) / v :=
        div_le_div_of_nonneg_right hinput hv.le
      rw [Real.norm_eq_abs]
      calc
        |F' q x| ≤ P *
            ((‖(q, z.2)‖ + ‖ouContractedInterpolation κ c t x‖) / v) := by
          simpa [F', P] using
            abs_additiveGaussianKernelReal_observationFstDerivative_le hv
              (ouContractedInterpolation κ c t x) (q, z.2)
        _ ≤ P * (((‖z‖ + 1) + L * ‖x‖) / v) :=
          mul_le_mul_of_nonneg_left hquotient hP
        _ = B x := by rfl
  have hdiff : ∀ᵐ x ∂standardGaussianMeasure,
      ∀ q ∈ Metric.closedBall z.1 1, HasDerivAt (F · x) (F' q x) q :=
    Filter.Eventually.of_forall fun x q _ => by
      change HasDerivAt
        (fun r : ℝ => additiveGaussianKernelReal v
          (ouContractedInterpolation κ c t x) (r, z.2))
        (-(q - (ouContractedInterpolation κ c t x).1) / v *
          additiveGaussianKernelReal v (ouContractedInterpolation κ c t x) (q, z.2)) q
      exact hasDerivAt_additiveGaussianKernelReal_fst hv
        (ouContractedInterpolation κ c t x) (q, z.2)
  have hresult := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := standardGaussianMeasure) (F := F) (x₀ := z.1)
    (s := Metric.closedBall z.1 1) (bound := B)
    (Metric.closedBall_mem_nhds _ (by norm_num : (0 : ℝ) < 1))
    hF_meas hF_int hF'_meas hbound hB_int hdiff
  simpa [F, F', v] using hresult.2

/-- Second-coordinate counterpart of
`hasDerivAt_sourceKernel_integral_fst`.  It uses the same local Gaussian
majorant but differentiates the genuine likelihood in the other observation
coordinate. -/
theorem hasDerivAt_sourceKernel_integral_snd
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    HasDerivAt
      (fun q : ℝ => ∫ x : ℝ × ℝ,
        additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation κ c t x) (z.1, q)
          ∂standardGaussianMeasure)
      (∫ x : ℝ × ℝ,
        additiveGaussianKernelReal_observationSndDerivative
          (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z
          ∂standardGaussianMeasure) z.2 := by
  let v : ℝ := ouPosteriorVariance c t
  let L : ℝ := contractedInterpolationGrowth c t
  let P : ℝ := (2 * Real.pi * v)⁻¹
  let F : ℝ → (ℝ × ℝ) → ℝ := fun q x =>
    additiveGaussianKernelReal v (ouContractedInterpolation κ c t x) (z.1, q)
  let F' : ℝ → (ℝ × ℝ) → ℝ := fun q x =>
    additiveGaussianKernelReal_observationSndDerivative
      v (ouContractedInterpolation κ c t x) (z.1, q)
  let B : (ℝ × ℝ) → ℝ := fun x =>
    P * ((‖z‖ + 1 + L * ‖x‖) / v)
  have hv : 0 < v := by
    simpa [v] using ouPosteriorVariance_pos hc ht
  have hP : 0 ≤ P := by
    dsimp [P]
    exact (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) hv)).le
  have hF_meas : ∀ᶠ q in nhds z.2, AEStronglyMeasurable (F q) standardGaussianMeasure :=
    Filter.Eventually.of_forall fun q =>
      (additiveGaussianKernelReal_integrable_source hv κ c t (z.1, q)).aestronglyMeasurable
  have hF_int : Integrable (F z.2) standardGaussianMeasure := by
    simpa [F, v] using additiveGaussianKernelReal_integrable_source hv κ c t z
  have hF'_meas : AEStronglyMeasurable (F' z.2) standardGaussianMeasure := by
    have hkernel : Continuous (fun m : ℝ × ℝ =>
        additiveGaussianKernelReal_observationSndDerivative v m z) := by
      unfold additiveGaussianKernelReal_observationSndDerivative
        additiveGaussianKernelReal radiusSquared
      fun_prop
    change AEStronglyMeasurable
      ((fun m : ℝ × ℝ => additiveGaussianKernelReal_observationSndDerivative v m z) ∘
        ouContractedInterpolation κ c t) standardGaussianMeasure
    exact (hkernel.comp (continuous_ouContractedInterpolation κ c t)).aestronglyMeasurable
  have hB_int : Integrable B standardGaussianMeasure := by
    simpa [B, P, L, add_assoc] using
      observationDerivativeSourceLinearMajorant_integrable hv c t (‖z‖ + 1)
  have hbound : ∀ᵐ x ∂standardGaussianMeasure,
      ∀ q ∈ Metric.closedBall z.2 1, ‖F' q x‖ ≤ B x :=
    Filter.Eventually.of_forall fun x q hq => by
      have hq' : |q - z.2| ≤ 1 := by
        simpa [Real.dist_eq] using hq
      have htarget : ‖(z.1, q)‖ ≤ ‖z‖ + 1 :=
        (norm_replace_snd_le_norm_add_abs_sub z q).trans
          (by linarith)
      have hcentre : ‖ouContractedInterpolation κ c t x‖ ≤ L * ‖x‖ := by
        simpa [L] using norm_ouContractedInterpolation_le_growth κ c t x
      have hinput : ‖(z.1, q)‖ + ‖ouContractedInterpolation κ c t x‖ ≤
          (‖z‖ + 1) + L * ‖x‖ := add_le_add htarget hcentre
      have hquotient :
          (‖(z.1, q)‖ + ‖ouContractedInterpolation κ c t x‖) / v ≤
            ((‖z‖ + 1) + L * ‖x‖) / v :=
        div_le_div_of_nonneg_right hinput hv.le
      rw [Real.norm_eq_abs]
      calc
        |F' q x| ≤ P *
            ((‖(z.1, q)‖ + ‖ouContractedInterpolation κ c t x‖) / v) := by
          simpa [F', P] using
            abs_additiveGaussianKernelReal_observationSndDerivative_le hv
              (ouContractedInterpolation κ c t x) (z.1, q)
        _ ≤ P * (((‖z‖ + 1) + L * ‖x‖) / v) :=
          mul_le_mul_of_nonneg_left hquotient hP
        _ = B x := by rfl
  have hdiff : ∀ᵐ x ∂standardGaussianMeasure,
      ∀ q ∈ Metric.closedBall z.2 1, HasDerivAt (F · x) (F' q x) q :=
    Filter.Eventually.of_forall fun x q _ => by
      change HasDerivAt
        (fun r : ℝ => additiveGaussianKernelReal v
          (ouContractedInterpolation κ c t x) (z.1, r))
        (-(q - (ouContractedInterpolation κ c t x).2) / v *
          additiveGaussianKernelReal v (ouContractedInterpolation κ c t x) (z.1, q)) q
      exact hasDerivAt_additiveGaussianKernelReal_snd hv
        (ouContractedInterpolation κ c t x) (z.1, q)
  have hresult := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := standardGaussianMeasure) (F := F) (x₀ := z.2)
    (s := Metric.closedBall z.2 1) (bound := B)
    (Metric.closedBall_mem_nhds _ (by norm_num : (0 : ℝ) < 1))
    hF_meas hF_int hF'_meas hbound hB_int hdiff
  simpa [F, F', v] using hresult.2

/-- First observation-coordinate derivative of the first real coordinate of
the genuine numerator integrand.  The displayed second term is forced by the
explicit observation displacement; a score-only derivative would omit it. -/
theorem hasDerivAt_posteriorNumeratorIntegrand_fst_fst
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z x : ℝ × ℝ) :
    letI : AddCommGroup ℝ := Real.normedCommRing.toAddCommGroup
    letI : Module ℝ ℝ := (NormedAlgebra.toNormedSpace ℝ).toModule
    HasDerivAt
      (fun q : ℝ =>
        additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation κ c t x) (q, z.2) *
          ((1 - t)⁻¹ * ((affineRadialTwist κ x).1 - q)))
      (additiveGaussianKernelReal_observationFstDerivative
          (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z *
          ((1 - t)⁻¹ * (affineRadialTwist κ x - z).1) -
        additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation κ c t x) z * (1 - t)⁻¹) z.1 := by
  have hv : 0 < ouPosteriorVariance c t := ouPosteriorVariance_pos hc ht
  have hkernel := hasDerivAt_additiveGaussianKernelReal_fst hv
    (ouContractedInterpolation κ c t x) z
  have hkernel' : HasDerivAt
      (fun q : ℝ => additiveGaussianKernelReal (ouPosteriorVariance c t)
        (ouContractedInterpolation κ c t x) (q, z.2))
      (additiveGaussianKernelReal_observationFstDerivative
        (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z) z.1 := by
    simpa [additiveGaussianKernelReal_observationFstDerivative] using hkernel
  have hdisplacement : HasDerivAt
      (fun q : ℝ => (1 - t)⁻¹ * ((affineRadialTwist κ x).1 - q))
      (-(1 - t)⁻¹) z.1 := by
    simpa using
      ((hasDerivAt_const z.1 (affineRadialTwist κ x).1).sub (hasDerivAt_id z.1)).const_mul
        ((1 - t)⁻¹)
  convert hkernel'.mul hdisplacement using 1
  · rfl
  · simp only [Prod.fst_sub]
    ring

/-- First observation-coordinate derivative of the second real coordinate of
the numerator integrand.  There is no displacement derivative in this
coordinate, which is recorded explicitly rather than inferred informally. -/
theorem hasDerivAt_posteriorNumeratorIntegrand_fst_snd
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z x : ℝ × ℝ) :
    letI : AddCommGroup ℝ := Real.normedCommRing.toAddCommGroup
    letI : Module ℝ ℝ := (NormedAlgebra.toNormedSpace ℝ).toModule
    HasDerivAt
      (fun q : ℝ =>
        additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation κ c t x) (q, z.2) *
          ((1 - t)⁻¹ * (affineRadialTwist κ x - z).2))
      (additiveGaussianKernelReal_observationFstDerivative
          (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z *
          ((1 - t)⁻¹ * (affineRadialTwist κ x - z).2)) z.1 := by
  have hv : 0 < ouPosteriorVariance c t := ouPosteriorVariance_pos hc ht
  have hkernel := hasDerivAt_additiveGaussianKernelReal_fst hv
    (ouContractedInterpolation κ c t x) z
  have hkernel' : HasDerivAt
      (fun q : ℝ => additiveGaussianKernelReal (ouPosteriorVariance c t)
        (ouContractedInterpolation κ c t x) (q, z.2))
      (additiveGaussianKernelReal_observationFstDerivative
        (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z) z.1 := by
    simpa [additiveGaussianKernelReal_observationFstDerivative] using hkernel
  exact hkernel'.mul_const ((1 - t)⁻¹ * (affineRadialTwist κ x - z).2)

/-- Second observation-coordinate derivative of the first real coordinate of
the numerator integrand. -/
theorem hasDerivAt_posteriorNumeratorIntegrand_snd_fst
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z x : ℝ × ℝ) :
    letI : AddCommGroup ℝ := Real.normedCommRing.toAddCommGroup
    letI : Module ℝ ℝ := (NormedAlgebra.toNormedSpace ℝ).toModule
    HasDerivAt
      (fun q : ℝ =>
        additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation κ c t x) (z.1, q) *
          ((1 - t)⁻¹ * (affineRadialTwist κ x - z).1))
      (additiveGaussianKernelReal_observationSndDerivative
          (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z *
          ((1 - t)⁻¹ * (affineRadialTwist κ x - z).1)) z.2 := by
  have hv : 0 < ouPosteriorVariance c t := ouPosteriorVariance_pos hc ht
  have hkernel := hasDerivAt_additiveGaussianKernelReal_snd hv
    (ouContractedInterpolation κ c t x) z
  have hkernel' : HasDerivAt
      (fun q : ℝ => additiveGaussianKernelReal (ouPosteriorVariance c t)
        (ouContractedInterpolation κ c t x) (z.1, q))
      (additiveGaussianKernelReal_observationSndDerivative
        (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z) z.2 := by
    simpa [additiveGaussianKernelReal_observationSndDerivative] using hkernel
  exact hkernel'.mul_const ((1 - t)⁻¹ * (affineRadialTwist κ x - z).1)

/-- Second observation-coordinate derivative of the second real coordinate
of the numerator integrand, including the nonzero displacement term. -/
theorem hasDerivAt_posteriorNumeratorIntegrand_snd_snd
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z x : ℝ × ℝ) :
    letI : AddCommGroup ℝ := Real.normedCommRing.toAddCommGroup
    letI : Module ℝ ℝ := (NormedAlgebra.toNormedSpace ℝ).toModule
    HasDerivAt
      (fun q : ℝ =>
        additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation κ c t x) (z.1, q) *
          ((1 - t)⁻¹ * ((affineRadialTwist κ x).2 - q)))
      (additiveGaussianKernelReal_observationSndDerivative
          (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z *
          ((1 - t)⁻¹ * (affineRadialTwist κ x - z).2) -
        additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation κ c t x) z * (1 - t)⁻¹) z.2 := by
  have hv : 0 < ouPosteriorVariance c t := ouPosteriorVariance_pos hc ht
  have hkernel := hasDerivAt_additiveGaussianKernelReal_snd hv
    (ouContractedInterpolation κ c t x) z
  have hkernel' : HasDerivAt
      (fun q : ℝ => additiveGaussianKernelReal (ouPosteriorVariance c t)
        (ouContractedInterpolation κ c t x) (z.1, q))
      (additiveGaussianKernelReal_observationSndDerivative
        (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z) z.2 := by
    simpa [additiveGaussianKernelReal_observationSndDerivative] using hkernel
  have hdisplacement : HasDerivAt
      (fun q : ℝ => (1 - t)⁻¹ * ((affineRadialTwist κ x).2 - q))
      (-(1 - t)⁻¹) z.2 := by
    simpa using
      ((hasDerivAt_const z.2 (affineRadialTwist κ x).2).sub (hasDerivAt_id z.2)).const_mul
        ((1 - t)⁻¹)
  convert hkernel'.mul hdisplacement using 1
  · rfl
  · simp only [Prod.snd_sub]
    ring

/-- A locally dominated differentiation-under-the-source-integral theorem
for the first scalar numerator coordinate in the first observation
coordinate.  This is still a source-integral result; the later projection
bridge to `posteriorNumerator` is deliberately kept separate. -/
theorem hasDerivAt_sourceNumeratorFstIntegral_fst
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    letI : AddCommGroup ℝ := Real.normedCommRing.toAddCommGroup
    letI : Module ℝ ℝ := (NormedAlgebra.toNormedSpace ℝ).toModule
    HasDerivAt
      (fun q : ℝ => ∫ x : ℝ × ℝ,
        additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation κ c t x) (q, z.2) *
          ((1 - t)⁻¹ * ((affineRadialTwist κ x).1 - q))
          ∂standardGaussianMeasure)
      (∫ x : ℝ × ℝ,
        additiveGaussianKernelReal_observationFstDerivative
          (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z *
          ((1 - t)⁻¹ * (affineRadialTwist κ x - z).1) -
        additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation κ c t x) z * (1 - t)⁻¹
          ∂standardGaussianMeasure) z.1 := by
  let v : ℝ := ouPosteriorVariance c t
  let L : ℝ := contractedInterpolationGrowth c t
  let P : ℝ := (2 * Real.pi * v)⁻¹
  let a : ℝ := |(1 - t)⁻¹|
  let A : ℝ := ‖z‖ + 1
  let F : ℝ → (ℝ × ℝ) → ℝ := fun q x =>
    additiveGaussianKernelReal v (ouContractedInterpolation κ c t x) (q, z.2) *
      ((1 - t)⁻¹ * ((affineRadialTwist κ x).1 - q))
  let F' : ℝ → (ℝ × ℝ) → ℝ := fun q x =>
    additiveGaussianKernelReal_observationFstDerivative v
        (ouContractedInterpolation κ c t x) (q, z.2) *
        ((1 - t)⁻¹ * ((affineRadialTwist κ x).1 - q)) -
      additiveGaussianKernelReal v (ouContractedInterpolation κ c t x) (q, z.2) *
        (1 - t)⁻¹
  let B : (ℝ × ℝ) → ℝ := fun x =>
    P * (a / v * ((A + L * ‖x‖) * (2 * ‖x‖ + A)) + a)
  have hv : 0 < v := by
    simpa [v] using ouPosteriorVariance_pos hc ht
  have hP : 0 ≤ P := by
    dsimp [P]
    exact (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) hv)).le
  have ha : 0 ≤ a := abs_nonneg _
  have hF_meas : ∀ᶠ q in nhds z.1, AEStronglyMeasurable (F q) standardGaussianMeasure :=
    Filter.Eventually.of_forall fun q => by
      have hvector := posteriorNumeratorIntegrand_integrable (κ := κ) hc ht (q, z.2)
      have hcoordinate := (ContinuousLinearMap.fst ℝ ℝ ℝ).integrable_comp hvector
      simpa [F, posteriorNumeratorIntegrand, v] using hcoordinate.aestronglyMeasurable
  have hF_int : Integrable (F z.1) standardGaussianMeasure := by
    have hvector := posteriorNumeratorIntegrand_integrable (κ := κ) hc ht z
    have hcoordinate := (ContinuousLinearMap.fst ℝ ℝ ℝ).integrable_comp hvector
    simpa [F, posteriorNumeratorIntegrand, v] using hcoordinate
  have hF'_meas : AEStronglyMeasurable (F' z.1) standardGaussianMeasure := by
    have hderivative : Continuous (fun x : ℝ × ℝ =>
        additiveGaussianKernelReal_observationFstDerivative v
          (ouContractedInterpolation κ c t x) z) := by
      have hbase : Continuous (fun m : ℝ × ℝ =>
          additiveGaussianKernelReal_observationFstDerivative v m z) := by
        unfold additiveGaussianKernelReal_observationFstDerivative
          additiveGaussianKernelReal radiusSquared
        fun_prop
      exact hbase.comp (continuous_ouContractedInterpolation κ c t)
    have hdisplacement : Continuous (fun x : ℝ × ℝ =>
        (1 - t)⁻¹ * (affineRadialTwist κ x - z).1) :=
      continuous_const.mul
        (continuous_fst.comp ((continuous_affineRadialTwist κ).sub continuous_const))
    have hkernel : Continuous (fun x : ℝ × ℝ =>
        additiveGaussianKernelReal v (ouContractedInterpolation κ c t x) z) := by
      have hbase : Continuous (fun m : ℝ × ℝ => additiveGaussianKernelReal v m z) := by
        unfold additiveGaussianKernelReal radiusSquared
        fun_prop
      exact hbase.comp (continuous_ouContractedInterpolation κ c t)
    change AEStronglyMeasurable
      (fun x : ℝ × ℝ =>
        additiveGaussianKernelReal_observationFstDerivative v
          (ouContractedInterpolation κ c t x) z *
          ((1 - t)⁻¹ * (affineRadialTwist κ x - z).1) -
        additiveGaussianKernelReal v (ouContractedInterpolation κ c t x) z * (1 - t)⁻¹)
      standardGaussianMeasure
    exact (hderivative.mul hdisplacement).sub (hkernel.mul continuous_const)
      |>.aestronglyMeasurable
  have hB_int : Integrable B standardGaussianMeasure := by
    have hquad : Integrable (fun x : ℝ × ℝ =>
        (A + L * ‖x‖) * (2 * ‖x‖ + A)) standardGaussianMeasure := by
      simpa [A, L] using contractedGrowth_velocityFactor_integrable c t (‖z‖ + 1)
    have hsum : Integrable (fun x : ℝ × ℝ =>
        (P * (a / v)) * ((A + L * ‖x‖) * (2 * ‖x‖ + A)) + P * a)
        standardGaussianMeasure :=
      (hquad.const_mul (P * (a / v))).add (integrable_const (P * a))
    convert hsum using 1
    ext x
    simp only [B]
    ring
  have hbound : ∀ᵐ x ∂standardGaussianMeasure,
      ∀ q ∈ Metric.closedBall z.1 1, ‖F' q x‖ ≤ B x :=
    Filter.Eventually.of_forall fun x q hq => by
      have hq' : |q - z.1| ≤ 1 := by
        simpa [Real.dist_eq] using hq
      have htarget : ‖(q, z.2)‖ ≤ A := by
        dsimp [A]
        exact (norm_replace_fst_le_norm_add_abs_sub z q).trans (by linarith)
      have hLnonneg : 0 ≤ L := by
        simpa [L] using contractedInterpolationGrowth_nonneg c t
      have hleft : ‖(q, z.2)‖ + L * ‖x‖ ≤ A + L * ‖x‖ :=
        add_le_add htarget le_rfl
      have hright : 2 * ‖x‖ + ‖(q, z.2)‖ ≤ 2 * ‖x‖ + A :=
        by linarith
      have hprod :
          (‖(q, z.2)‖ + L * ‖x‖) * (2 * ‖x‖ + ‖(q, z.2)‖) ≤
            (A + L * ‖x‖) * (2 * ‖x‖ + A) := by
        gcongr
      have hscale :
          P * (a / v * ((‖(q, z.2)‖ + L * ‖x‖) *
            (2 * ‖x‖ + ‖(q, z.2)‖)) + a) ≤ B x := by
        dsimp [B]
        have hav : 0 ≤ a / v := div_nonneg ha hv.le
        have hscaled := mul_le_mul_of_nonneg_left hprod hav
        exact mul_le_mul_of_nonneg_left (add_le_add hscaled le_rfl) hP
      rw [Real.norm_eq_abs]
      calc
        |F' q x| ≤ numeratorObservationDerivativeSourceMajorant c t (q, z.2) x := by
          simpa [F', v] using
            abs_posteriorNumeratorIntegrand_fst_fst_derivative_le_majorant hc ht (q, z.2) x
        _ = P * (a / v * ((‖(q, z.2)‖ + L * ‖x‖) *
              (2 * ‖x‖ + ‖(q, z.2)‖)) + a) := by
          simp only [numeratorObservationDerivativeSourceMajorant, P, a, v, L]
        _ ≤ B x := hscale
  have hdiff : ∀ᵐ x ∂standardGaussianMeasure,
      ∀ q ∈ Metric.closedBall z.1 1, HasDerivAt (F · x) (F' q x) q :=
    Filter.Eventually.of_forall fun x q _ => by
      simpa [F, F', v] using
        hasDerivAt_posteriorNumeratorIntegrand_fst_fst hc ht (q, z.2) x
  have hresult := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := standardGaussianMeasure) (F := F) (x₀ := z.1)
    (s := Metric.closedBall z.1 1) (bound := B)
    (Metric.closedBall_mem_nhds _ (by norm_num : (0 : ℝ) < 1))
    hF_meas hF_int hF'_meas hbound hB_int hdiff
  simpa [F, F', v] using hresult.2

/-- Exact projection bridge from the scalar source integral used above to the
first coordinate of the genuine Bochner numerator. -/
theorem sourceNumeratorFstIntegral_eq_posteriorNumerator_fst
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    (∫ x : ℝ × ℝ,
      additiveGaussianKernelReal (ouPosteriorVariance c t)
        (ouContractedInterpolation κ c t x) z *
        ((1 - t)⁻¹ * (affineRadialTwist κ x - z).1)
        ∂standardGaussianMeasure) = (posteriorNumerator κ c t z).1 := by
  have hvector := posteriorNumeratorIntegrand_integrable (κ := κ) hc ht z
  have hprojection := ContinuousLinearMap.integral_comp_comm
    (ContinuousLinearMap.fst ℝ ℝ ℝ) hvector
  simpa [posteriorNumerator, posteriorNumeratorIntegrand] using hprojection

/-- Actual first-coordinate derivative of the full Bochner posterior
numerator in the first observation coordinate.  The conclusion is still
fixed-refresh and has no quotient or global-tail implication. -/
theorem hasDerivAt_posteriorNumerator_fst_fst
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    letI : AddCommGroup ℝ := Real.normedCommRing.toAddCommGroup
    letI : Module ℝ ℝ := (NormedAlgebra.toNormedSpace ℝ).toModule
    HasDerivAt
      (fun q : ℝ => (posteriorNumerator κ c t (q, z.2)).1)
      (∫ x : ℝ × ℝ,
        additiveGaussianKernelReal_observationFstDerivative
          (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z *
          ((1 - t)⁻¹ * (affineRadialTwist κ x - z).1) -
        additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation κ c t x) z * (1 - t)⁻¹
          ∂standardGaussianMeasure) z.1 := by
  have hsource := hasDerivAt_sourceNumeratorFstIntegral_fst (κ := κ) hc ht z
  apply hsource.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun q => by
    symm
    simpa only [Prod.fst_sub] using
      sourceNumeratorFstIntegral_eq_posteriorNumerator_fst (κ := κ) hc ht (q, z.2)

/-- `deriv` form of the first fully justified coordinate derivative of the
actual Bochner numerator. -/
theorem deriv_posteriorNumerator_fst_fst
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    letI : AddCommGroup ℝ := Real.normedCommRing.toAddCommGroup
    letI : Module ℝ ℝ := (NormedAlgebra.toNormedSpace ℝ).toModule
    deriv (fun q : ℝ => (posteriorNumerator κ c t (q, z.2)).1) z.1 =
      ∫ x : ℝ × ℝ,
        additiveGaussianKernelReal_observationFstDerivative
          (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z *
          ((1 - t)⁻¹ * (affineRadialTwist κ x - z).1) -
        additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation κ c t x) z * (1 - t)⁻¹
          ∂standardGaussianMeasure :=
  (hasDerivAt_posteriorNumerator_fst_fst (κ := κ) hc ht z).deriv

/-- The non-diagonal first-observation derivative of the second numerator
coordinate has a fixed-refresh Gaussian source majorant.  Unlike the
diagonal case it has no displacement derivative, but it still carries the
full likelihood-score factor. -/
theorem abs_posteriorNumeratorIntegrand_fst_snd_derivative_le_majorant
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z x : ℝ × ℝ) :
    |additiveGaussianKernelReal_observationFstDerivative
        (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z *
        ((1 - t)⁻¹ * (affineRadialTwist κ x - z).2)| ≤
      numeratorObservationDerivativeSourceMajorant c t z x := by
  let v : ℝ := ouPosteriorVariance c t
  let L : ℝ := contractedInterpolationGrowth c t
  let P : ℝ := (2 * Real.pi * v)⁻¹
  let a : ℝ := |(1 - t)⁻¹|
  let m : ℝ × ℝ := ouContractedInterpolation κ c t x
  have hv : 0 < v := by simpa [v] using ouPosteriorVariance_pos hc ht
  have hP : 0 ≤ P := by
    dsimp [P]
    exact (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) hv)).le
  have hL : 0 ≤ L := by
    simpa [L] using contractedInterpolationGrowth_nonneg c t
  have hcentre : ‖m‖ ≤ L * ‖x‖ := by
    simpa [m, L] using norm_ouContractedInterpolation_le_growth κ c t x
  have hratio : (‖z‖ + ‖m‖) / v ≤ (‖z‖ + L * ‖x‖) / v :=
    div_le_div_of_nonneg_right (add_le_add le_rfl hcentre) hv.le
  have hscore : |additiveGaussianKernelReal_observationFstDerivative v m z| ≤
      P * ((‖z‖ + L * ‖x‖) / v) :=
    (abs_additiveGaussianKernelReal_observationFstDerivative_le hv m z).trans
      (mul_le_mul_of_nonneg_left hratio hP)
  have hdisp : |(affineRadialTwist κ x - z).2| ≤ 2 * ‖x‖ + ‖z‖ :=
    abs_affineRadialTwist_sub_snd_le κ x z
  have hscore_nonneg : 0 ≤ P * ((‖z‖ + L * ‖x‖) / v) := by
    apply mul_nonneg hP
    exact div_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))) hv.le
  have hproduct :
      |additiveGaussianKernelReal_observationFstDerivative v m z| *
        (a * |(affineRadialTwist κ x - z).2|) ≤
      (P * ((‖z‖ + L * ‖x‖) / v)) *
        (a * (2 * ‖x‖ + ‖z‖)) := by
    gcongr
  have hmain :
      (P * ((‖z‖ + L * ‖x‖) / v)) *
        (a * (2 * ‖x‖ + ‖z‖)) ≤
      P * (a / v * ((‖z‖ + L * ‖x‖) * (2 * ‖x‖ + ‖z‖)) + a) := by
    have hnonneg : 0 ≤ P * a / v * ((‖z‖ + L * ‖x‖) * (2 * ‖x‖ + ‖z‖)) := by
      apply mul_nonneg
      · exact div_nonneg (mul_nonneg hP (abs_nonneg _)) hv.le
      · exact mul_nonneg
          (add_nonneg (norm_nonneg _) (mul_nonneg hL (norm_nonneg _)))
          (add_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (norm_nonneg _))
    calc
      (P * ((‖z‖ + L * ‖x‖) / v)) *
          (a * (2 * ‖x‖ + ‖z‖)) =
        P * (a / v * ((‖z‖ + L * ‖x‖) * (2 * ‖x‖ + ‖z‖))) := by ring
      _ ≤ P * (a / v * ((‖z‖ + L * ‖x‖) * (2 * ‖x‖ + ‖z‖)) + a) := by
        nlinarith [mul_nonneg hP (abs_nonneg ((1 - t)⁻¹))]
  change |additiveGaussianKernelReal_observationFstDerivative v m z *
      ((1 - t)⁻¹ * (affineRadialTwist κ x - z).2)| ≤
    P * (a / v * ((‖z‖ + L * ‖x‖) * (2 * ‖x‖ + ‖z‖)) + a)
  calc
    |additiveGaussianKernelReal_observationFstDerivative v m z *
        ((1 - t)⁻¹ * (affineRadialTwist κ x - z).2)| =
      |additiveGaussianKernelReal_observationFstDerivative v m z| *
        (a * |(affineRadialTwist κ x - z).2|) := by
        rw [abs_mul, abs_mul]
    _ ≤ (P * ((‖z‖ + L * ‖x‖) / v)) *
          (a * (2 * ‖x‖ + ‖z‖)) := hproduct
    _ ≤ P * (a / v * ((‖z‖ + L * ‖x‖) * (2 * ‖x‖ + ‖z‖)) + a) := hmain

/-- Source integrability of the non-diagonal numerator derivative. -/
theorem posteriorNumeratorIntegrand_fst_snd_derivative_integrable_source
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    Integrable (fun x : ℝ × ℝ =>
      additiveGaussianKernelReal_observationFstDerivative
        (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z *
        ((1 - t)⁻¹ * (affineRadialTwist κ x - z).2))
      standardGaussianMeasure := by
  apply (numeratorObservationDerivativeSourceMajorant_integrable hc ht z).mono'
  · have hderivative : Continuous (fun x : ℝ × ℝ =>
        additiveGaussianKernelReal_observationFstDerivative
          (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z) := by
      have hbase : Continuous (fun m : ℝ × ℝ =>
          additiveGaussianKernelReal_observationFstDerivative
            (ouPosteriorVariance c t) m z) := by
        unfold additiveGaussianKernelReal_observationFstDerivative
          additiveGaussianKernelReal radiusSquared
        fun_prop
      exact hbase.comp (continuous_ouContractedInterpolation κ c t)
    have hdisplacement : Continuous (fun x : ℝ × ℝ =>
        (1 - t)⁻¹ * (affineRadialTwist κ x - z).2) :=
      continuous_const.mul
        (continuous_snd.comp ((continuous_affineRadialTwist κ).sub continuous_const))
    exact (hderivative.mul hdisplacement).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact abs_posteriorNumeratorIntegrand_fst_snd_derivative_le_majorant hc ht z x

/-- Locally dominated source-integral differentiation for the second
numerator coordinate in the first observation coordinate. -/
theorem hasDerivAt_sourceNumeratorSndIntegral_fst
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    letI : AddCommGroup ℝ := Real.normedCommRing.toAddCommGroup
    letI : Module ℝ ℝ := (NormedAlgebra.toNormedSpace ℝ).toModule
    HasDerivAt
      (fun q : ℝ => ∫ x : ℝ × ℝ,
        additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation κ c t x) (q, z.2) *
          ((1 - t)⁻¹ * (affineRadialTwist κ x - z).2)
          ∂standardGaussianMeasure)
      (∫ x : ℝ × ℝ,
        additiveGaussianKernelReal_observationFstDerivative
          (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z *
          ((1 - t)⁻¹ * (affineRadialTwist κ x - z).2)
          ∂standardGaussianMeasure) z.1 := by
  let v : ℝ := ouPosteriorVariance c t
  let L : ℝ := contractedInterpolationGrowth c t
  let P : ℝ := (2 * Real.pi * v)⁻¹
  let a : ℝ := |(1 - t)⁻¹|
  let A : ℝ := ‖z‖ + 1
  let F : ℝ → (ℝ × ℝ) → ℝ := fun q x =>
    additiveGaussianKernelReal v (ouContractedInterpolation κ c t x) (q, z.2) *
      ((1 - t)⁻¹ * (affineRadialTwist κ x - z).2)
  let F' : ℝ → (ℝ × ℝ) → ℝ := fun q x =>
    additiveGaussianKernelReal_observationFstDerivative v
      (ouContractedInterpolation κ c t x) (q, z.2) *
      ((1 - t)⁻¹ * (affineRadialTwist κ x - z).2)
  let B : (ℝ × ℝ) → ℝ := fun x =>
    P * (a / v * ((A + L * ‖x‖) * (2 * ‖x‖ + A)) + a)
  have hv : 0 < v := by simpa [v] using ouPosteriorVariance_pos hc ht
  have hP : 0 ≤ P := by
    dsimp [P]
    exact (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) hv)).le
  have ha : 0 ≤ a := abs_nonneg _
  have hF_meas : ∀ᶠ q in nhds z.1, AEStronglyMeasurable (F q) standardGaussianMeasure :=
    Filter.Eventually.of_forall fun q => by
      have hvector := posteriorNumeratorIntegrand_integrable (κ := κ) hc ht (q, z.2)
      have hcoordinate := (ContinuousLinearMap.snd ℝ ℝ ℝ).integrable_comp hvector
      simpa [F, posteriorNumeratorIntegrand, v, Prod.snd_sub] using hcoordinate.aestronglyMeasurable
  have hF_int : Integrable (F z.1) standardGaussianMeasure := by
    have hvector := posteriorNumeratorIntegrand_integrable (κ := κ) hc ht z
    have hcoordinate := (ContinuousLinearMap.snd ℝ ℝ ℝ).integrable_comp hvector
    simpa [F, posteriorNumeratorIntegrand, v, Prod.snd_sub] using hcoordinate
  have hF'_meas : AEStronglyMeasurable (F' z.1) standardGaussianMeasure := by
    have hd : Continuous (fun x : ℝ × ℝ => additiveGaussianKernelReal_observationFstDerivative v
        (ouContractedInterpolation κ c t x) z) := by
      have hb : Continuous (fun m : ℝ × ℝ => additiveGaussianKernelReal_observationFstDerivative v m z) := by
        unfold additiveGaussianKernelReal_observationFstDerivative additiveGaussianKernelReal radiusSquared
        fun_prop
      exact hb.comp (continuous_ouContractedInterpolation κ c t)
    have hu : Continuous (fun x : ℝ × ℝ => (1 - t)⁻¹ * (affineRadialTwist κ x - z).2) :=
      continuous_const.mul (continuous_snd.comp ((continuous_affineRadialTwist κ).sub continuous_const))
    change AEStronglyMeasurable (fun x : ℝ × ℝ =>
      additiveGaussianKernelReal_observationFstDerivative v (ouContractedInterpolation κ c t x) z *
      ((1 - t)⁻¹ * (affineRadialTwist κ x - z).2)) standardGaussianMeasure
    exact (hd.mul hu).aestronglyMeasurable
  have hB_int : Integrable B standardGaussianMeasure := by
    have hquad : Integrable (fun x : ℝ × ℝ => (A + L * ‖x‖) * (2 * ‖x‖ + A)) standardGaussianMeasure := by
      simpa [A, L] using contractedGrowth_velocityFactor_integrable c t (‖z‖ + 1)
    have hsum : Integrable (fun x : ℝ × ℝ =>
        (P * (a / v)) * ((A + L * ‖x‖) * (2 * ‖x‖ + A)) + P * a)
        standardGaussianMeasure :=
      (hquad.const_mul (P * (a / v))).add (integrable_const (P * a))
    convert hsum using 1
    ext x
    simp only [B]
    ring
  have hbound : ∀ᵐ x ∂standardGaussianMeasure,
      ∀ q ∈ Metric.closedBall z.1 1, ‖F' q x‖ ≤ B x :=
    Filter.Eventually.of_forall fun x q hq => by
      have htarget : ‖(q, z.2)‖ ≤ A := by
        dsimp [A]
        have : |q - z.1| ≤ 1 := by simpa [Real.dist_eq] using hq
        exact (norm_replace_fst_le_norm_add_abs_sub z q).trans (by linarith)
      have hL : 0 ≤ L := by simpa [L] using contractedInterpolationGrowth_nonneg c t
      have hp : (‖(q, z.2)‖ + L * ‖x‖) * (2 * ‖x‖ + ‖(q, z.2)‖) ≤
          (A + L * ‖x‖) * (2 * ‖x‖ + A) := by
        have hr : 2 * ‖x‖ + ‖(q, z.2)‖ ≤ 2 * ‖x‖ + A := by linarith
        gcongr
      have hs : P * (a / v * ((‖(q, z.2)‖ + L * ‖x‖) * (2 * ‖x‖ + ‖(q, z.2)‖)) + a) ≤ B x := by
        dsimp [B]
        exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hp (div_nonneg ha hv.le)) le_rfl) hP
      rw [Real.norm_eq_abs]
      calc
        |F' q x| ≤ numeratorObservationDerivativeSourceMajorant c t (q, z.2) x := by
          simpa [F', v] using abs_posteriorNumeratorIntegrand_fst_snd_derivative_le_majorant hc ht (q, z.2) x
        _ = P * (a / v * ((‖(q, z.2)‖ + L * ‖x‖) * (2 * ‖x‖ + ‖(q, z.2)‖)) + a) := by
          simp only [numeratorObservationDerivativeSourceMajorant, P, a, v, L]
        _ ≤ B x := hs
  have hdiff : ∀ᵐ x ∂standardGaussianMeasure,
      ∀ q ∈ Metric.closedBall z.1 1, HasDerivAt (F · x) (F' q x) q :=
    Filter.Eventually.of_forall fun x q _ => by
      simpa [F, F', v] using hasDerivAt_posteriorNumeratorIntegrand_fst_snd hc ht (q, z.2) x
  have hresult := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := standardGaussianMeasure) (F := F) (x₀ := z.1)
    (s := Metric.closedBall z.1 1) (bound := B)
    (Metric.closedBall_mem_nhds _ (by norm_num : (0 : ℝ) < 1))
    hF_meas hF_int hF'_meas hbound hB_int hdiff
  simpa [F, F', v] using hresult.2

/-- Projection bridge for the second Bochner numerator coordinate. -/
theorem sourceNumeratorSndIntegral_eq_posteriorNumerator_snd
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    (∫ x : ℝ × ℝ,
      additiveGaussianKernelReal (ouPosteriorVariance c t)
        (ouContractedInterpolation κ c t x) z *
        ((1 - t)⁻¹ * (affineRadialTwist κ x - z).2)
        ∂standardGaussianMeasure) = (posteriorNumerator κ c t z).2 := by
  have hvector := posteriorNumeratorIntegrand_integrable (κ := κ) hc ht z
  have hprojection := ContinuousLinearMap.integral_comp_comm
    (ContinuousLinearMap.snd ℝ ℝ ℝ) hvector
  simpa [posteriorNumerator, posteriorNumeratorIntegrand] using hprojection

/-- Actual non-diagonal derivative of the second coordinate of the Bochner
numerator with respect to the first observation coordinate. -/
theorem hasDerivAt_posteriorNumerator_fst_snd
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    letI : AddCommGroup ℝ := Real.normedCommRing.toAddCommGroup
    letI : Module ℝ ℝ := (NormedAlgebra.toNormedSpace ℝ).toModule
    HasDerivAt
      (fun q : ℝ => (posteriorNumerator κ c t (q, z.2)).2)
      (∫ x : ℝ × ℝ,
        additiveGaussianKernelReal_observationFstDerivative
          (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z *
          ((1 - t)⁻¹ * (affineRadialTwist κ x - z).2)
          ∂standardGaussianMeasure) z.1 := by
  have hsource := hasDerivAt_sourceNumeratorSndIntegral_fst (κ := κ) hc ht z
  apply hsource.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun q => by
    symm
    exact sourceNumeratorSndIntegral_eq_posteriorNumerator_snd (κ := κ) hc ht (q, z.2)

/-- Locally dominated differentiation of the **first** numerator coordinate
in the second observation coordinate.  This is not obtained by a formal
coordinate-swap slogan: the proof carries the real second-coordinate score,
the fixed first output coordinate, and the same Gaussian quadratic majorant
through the source integral. -/
theorem hasDerivAt_sourceNumeratorFstIntegral_snd
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    letI : AddCommGroup ℝ := Real.normedCommRing.toAddCommGroup
    letI : Module ℝ ℝ := (NormedAlgebra.toNormedSpace ℝ).toModule
    HasDerivAt
      (fun q : ℝ => ∫ x : ℝ × ℝ,
        additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation κ c t x) (z.1, q) *
          ((1 - t)⁻¹ * (affineRadialTwist κ x - z).1)
          ∂standardGaussianMeasure)
      (∫ x : ℝ × ℝ,
        additiveGaussianKernelReal_observationSndDerivative
          (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z *
          ((1 - t)⁻¹ * (affineRadialTwist κ x - z).1)
          ∂standardGaussianMeasure) z.2 := by
  let v : ℝ := ouPosteriorVariance c t
  let L : ℝ := contractedInterpolationGrowth c t
  let P : ℝ := (2 * Real.pi * v)⁻¹
  let a : ℝ := |(1 - t)⁻¹|
  let A : ℝ := ‖z‖ + 1
  let F : ℝ → (ℝ × ℝ) → ℝ := fun q x =>
    additiveGaussianKernelReal v (ouContractedInterpolation κ c t x) (z.1, q) *
      ((1 - t)⁻¹ * (affineRadialTwist κ x - z).1)
  let F' : ℝ → (ℝ × ℝ) → ℝ := fun q x =>
    additiveGaussianKernelReal_observationSndDerivative v
      (ouContractedInterpolation κ c t x) (z.1, q) *
      ((1 - t)⁻¹ * (affineRadialTwist κ x - z).1)
  let B : (ℝ × ℝ) → ℝ := fun x =>
    P * (a / v * ((A + L * ‖x‖) * (2 * ‖x‖ + A)) + a)
  have hv : 0 < v := by simpa [v] using ouPosteriorVariance_pos hc ht
  have hP : 0 ≤ P := by
    dsimp [P]
    exact (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) hv)).le
  have ha : 0 ≤ a := abs_nonneg _
  have hF_meas : ∀ᶠ q in nhds z.2, AEStronglyMeasurable (F q) standardGaussianMeasure :=
    Filter.Eventually.of_forall fun q => by
      have hvector := posteriorNumeratorIntegrand_integrable (κ := κ) hc ht (z.1, q)
      have hcoordinate := (ContinuousLinearMap.fst ℝ ℝ ℝ).integrable_comp hvector
      simpa [F, posteriorNumeratorIntegrand, v] using hcoordinate.aestronglyMeasurable
  have hF_int : Integrable (F z.2) standardGaussianMeasure := by
    have hvector := posteriorNumeratorIntegrand_integrable (κ := κ) hc ht z
    have hcoordinate := (ContinuousLinearMap.fst ℝ ℝ ℝ).integrable_comp hvector
    simpa [F, posteriorNumeratorIntegrand, v] using hcoordinate
  have hF'_meas : AEStronglyMeasurable (F' z.2) standardGaussianMeasure := by
    have hd : Continuous (fun x : ℝ × ℝ => additiveGaussianKernelReal_observationSndDerivative v
        (ouContractedInterpolation κ c t x) z) := by
      have hb : Continuous (fun m : ℝ × ℝ => additiveGaussianKernelReal_observationSndDerivative v m z) := by
        unfold additiveGaussianKernelReal_observationSndDerivative additiveGaussianKernelReal radiusSquared
        fun_prop
      exact hb.comp (continuous_ouContractedInterpolation κ c t)
    have hu : Continuous (fun x : ℝ × ℝ => (1 - t)⁻¹ * (affineRadialTwist κ x - z).1) :=
      continuous_const.mul (continuous_fst.comp ((continuous_affineRadialTwist κ).sub continuous_const))
    change AEStronglyMeasurable (fun x : ℝ × ℝ =>
      additiveGaussianKernelReal_observationSndDerivative v (ouContractedInterpolation κ c t x) z *
      ((1 - t)⁻¹ * (affineRadialTwist κ x - z).1)) standardGaussianMeasure
    exact (hd.mul hu).aestronglyMeasurable
  have hB_int : Integrable B standardGaussianMeasure := by
    have hquad : Integrable (fun x : ℝ × ℝ => (A + L * ‖x‖) * (2 * ‖x‖ + A)) standardGaussianMeasure := by
      simpa [A, L] using contractedGrowth_velocityFactor_integrable c t (‖z‖ + 1)
    have hsum : Integrable (fun x : ℝ × ℝ =>
        (P * (a / v)) * ((A + L * ‖x‖) * (2 * ‖x‖ + A)) + P * a)
        standardGaussianMeasure :=
      (hquad.const_mul (P * (a / v))).add (integrable_const (P * a))
    convert hsum using 1
    ext x
    simp only [B]
    ring
  have hbound : ∀ᵐ x ∂standardGaussianMeasure,
      ∀ q ∈ Metric.closedBall z.2 1, ‖F' q x‖ ≤ B x :=
    Filter.Eventually.of_forall fun x q hq => by
      have htarget : ‖(z.1, q)‖ ≤ A := by
        dsimp [A]
        have : |q - z.2| ≤ 1 := by simpa [Real.dist_eq] using hq
        exact (norm_replace_snd_le_norm_add_abs_sub z q).trans (by linarith)
      have hL : 0 ≤ L := by simpa [L] using contractedInterpolationGrowth_nonneg c t
      have hp : (‖(z.1, q)‖ + L * ‖x‖) * (2 * ‖x‖ + ‖(z.1, q)‖) ≤
          (A + L * ‖x‖) * (2 * ‖x‖ + A) := by
        have hr : 2 * ‖x‖ + ‖(z.1, q)‖ ≤ 2 * ‖x‖ + A := by linarith
        gcongr
      have hs : P * (a / v * ((‖(z.1, q)‖ + L * ‖x‖) * (2 * ‖x‖ + ‖(z.1, q)‖)) + a) ≤ B x := by
        dsimp [B]
        exact mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hp (div_nonneg ha hv.le)) le_rfl) hP
      have hscore : |additiveGaussianKernelReal_observationSndDerivative v
          (ouContractedInterpolation κ c t x) (z.1, q)| ≤
          P * ((‖(z.1, q)‖ + L * ‖x‖) / v) := by
        have hcentre : ‖ouContractedInterpolation κ c t x‖ ≤ L * ‖x‖ := by
          simpa [L] using norm_ouContractedInterpolation_le_growth κ c t x
        exact (abs_additiveGaussianKernelReal_observationSndDerivative_le hv
          (ouContractedInterpolation κ c t x) (z.1, q)).trans
          (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (add_le_add le_rfl hcentre) hv.le) hP)
      have hdisp : |(affineRadialTwist κ x - (z.1, q)).1| ≤ 2 * ‖x‖ + ‖(z.1, q)‖ :=
        abs_affineRadialTwist_sub_fst_le κ x (z.1, q)
      rw [Real.norm_eq_abs]
      calc
        |F' q x| = |additiveGaussianKernelReal_observationSndDerivative v
            (ouContractedInterpolation κ c t x) (z.1, q)| *
            (a * |(affineRadialTwist κ x - (z.1, q)).1|) := by
              rw [abs_mul, abs_mul]
              simp only [Prod.fst_sub]
              rfl
        _ ≤ (P * ((‖(z.1, q)‖ + L * ‖x‖) / v)) *
            (a * (2 * ‖x‖ + ‖(z.1, q)‖)) := by gcongr
        _ = P * (a / v * ((‖(z.1, q)‖ + L * ‖x‖) *
              (2 * ‖x‖ + ‖(z.1, q)‖))) := by ring
        _ ≤ P * (a / v * ((‖(z.1, q)‖ + L * ‖x‖) *
              (2 * ‖x‖ + ‖(z.1, q)‖)) + a) := by
              nlinarith [mul_nonneg hP (abs_nonneg ((1 - t)⁻¹))]
        _ ≤ B x := hs
  have hdiff : ∀ᵐ x ∂standardGaussianMeasure,
      ∀ q ∈ Metric.closedBall z.2 1, HasDerivAt (F · x) (F' q x) q :=
    Filter.Eventually.of_forall fun x q _ => by
      simpa [F, F', v] using hasDerivAt_posteriorNumeratorIntegrand_snd_fst hc ht (z.1, q) x
  have hresult := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := standardGaussianMeasure) (F := F) (x₀ := z.2)
    (s := Metric.closedBall z.2 1) (bound := B)
    (Metric.closedBall_mem_nhds _ (by norm_num : (0 : ℝ) < 1))
    hF_meas hF_int hF'_meas hbound hB_int hdiff
  simpa [F, F', v] using hresult.2

/-- Locally dominated differentiation of the second numerator coordinate in
the second observation coordinate.  This is the remaining diagonal source
interchange: its derivative contains both the second-coordinate likelihood
score and the explicit `-(1-t)⁻¹` displacement derivative. -/
theorem hasDerivAt_sourceNumeratorSndIntegral_snd
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    letI : AddCommGroup ℝ := Real.normedCommRing.toAddCommGroup
    letI : Module ℝ ℝ := (NormedAlgebra.toNormedSpace ℝ).toModule
    HasDerivAt
      (fun q : ℝ => ∫ x : ℝ × ℝ,
        additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation κ c t x) (z.1, q) *
          ((1 - t)⁻¹ * ((affineRadialTwist κ x).2 - q))
          ∂standardGaussianMeasure)
      (∫ x : ℝ × ℝ,
        additiveGaussianKernelReal_observationSndDerivative
          (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z *
          ((1 - t)⁻¹ * (affineRadialTwist κ x - z).2) -
        additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation κ c t x) z * (1 - t)⁻¹
          ∂standardGaussianMeasure) z.2 := by
  let v : ℝ := ouPosteriorVariance c t
  let L : ℝ := contractedInterpolationGrowth c t
  let P : ℝ := (2 * Real.pi * v)⁻¹
  let a : ℝ := |(1 - t)⁻¹|
  let A : ℝ := ‖z‖ + 1
  let F : ℝ → (ℝ × ℝ) → ℝ := fun q x =>
    additiveGaussianKernelReal v (ouContractedInterpolation κ c t x) (z.1, q) *
      ((1 - t)⁻¹ * ((affineRadialTwist κ x).2 - q))
  let F' : ℝ → (ℝ × ℝ) → ℝ := fun q x =>
    additiveGaussianKernelReal_observationSndDerivative v
        (ouContractedInterpolation κ c t x) (z.1, q) *
        ((1 - t)⁻¹ * ((affineRadialTwist κ x).2 - q)) -
      additiveGaussianKernelReal v (ouContractedInterpolation κ c t x) (z.1, q) *
        (1 - t)⁻¹
  let B : (ℝ × ℝ) → ℝ := fun x =>
    P * (a / v * ((A + L * ‖x‖) * (2 * ‖x‖ + A)) + a)
  have hv : 0 < v := by simpa [v] using ouPosteriorVariance_pos hc ht
  have hP : 0 ≤ P := by
    dsimp [P]
    exact (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) hv)).le
  have ha : 0 ≤ a := abs_nonneg _
  have hF_meas : ∀ᶠ q in nhds z.2, AEStronglyMeasurable (F q) standardGaussianMeasure :=
    Filter.Eventually.of_forall fun q => by
      have hvector := posteriorNumeratorIntegrand_integrable (κ := κ) hc ht (z.1, q)
      have hcoordinate := (ContinuousLinearMap.snd ℝ ℝ ℝ).integrable_comp hvector
      simpa [F, posteriorNumeratorIntegrand, v, Prod.snd_sub] using hcoordinate.aestronglyMeasurable
  have hF_int : Integrable (F z.2) standardGaussianMeasure := by
    have hvector := posteriorNumeratorIntegrand_integrable (κ := κ) hc ht z
    have hcoordinate := (ContinuousLinearMap.snd ℝ ℝ ℝ).integrable_comp hvector
    simpa [F, posteriorNumeratorIntegrand, v, Prod.snd_sub] using hcoordinate
  have hF'_meas : AEStronglyMeasurable (F' z.2) standardGaussianMeasure := by
    have hderivative : Continuous (fun x : ℝ × ℝ =>
        additiveGaussianKernelReal_observationSndDerivative v
          (ouContractedInterpolation κ c t x) z) := by
      have hbase : Continuous (fun m : ℝ × ℝ =>
          additiveGaussianKernelReal_observationSndDerivative v m z) := by
        unfold additiveGaussianKernelReal_observationSndDerivative additiveGaussianKernelReal radiusSquared
        fun_prop
      exact hbase.comp (continuous_ouContractedInterpolation κ c t)
    have hdisplacement : Continuous (fun x : ℝ × ℝ =>
        (1 - t)⁻¹ * (affineRadialTwist κ x - z).2) :=
      continuous_const.mul
        (continuous_snd.comp ((continuous_affineRadialTwist κ).sub continuous_const))
    have hkernel : Continuous (fun x : ℝ × ℝ =>
        additiveGaussianKernelReal v (ouContractedInterpolation κ c t x) z) := by
      have hbase : Continuous (fun m : ℝ × ℝ => additiveGaussianKernelReal v m z) := by
        unfold additiveGaussianKernelReal radiusSquared
        fun_prop
      exact hbase.comp (continuous_ouContractedInterpolation κ c t)
    change AEStronglyMeasurable
      (fun x : ℝ × ℝ =>
        additiveGaussianKernelReal_observationSndDerivative v
          (ouContractedInterpolation κ c t x) z *
          ((1 - t)⁻¹ * (affineRadialTwist κ x - z).2) -
        additiveGaussianKernelReal v (ouContractedInterpolation κ c t x) z * (1 - t)⁻¹)
      standardGaussianMeasure
    exact (hderivative.mul hdisplacement).sub (hkernel.mul continuous_const)
      |>.aestronglyMeasurable
  have hB_int : Integrable B standardGaussianMeasure := by
    have hquad : Integrable (fun x : ℝ × ℝ =>
        (A + L * ‖x‖) * (2 * ‖x‖ + A)) standardGaussianMeasure := by
      simpa [A, L] using contractedGrowth_velocityFactor_integrable c t (‖z‖ + 1)
    have hsum : Integrable (fun x : ℝ × ℝ =>
        (P * (a / v)) * ((A + L * ‖x‖) * (2 * ‖x‖ + A)) + P * a)
        standardGaussianMeasure :=
      (hquad.const_mul (P * (a / v))).add (integrable_const (P * a))
    convert hsum using 1
    ext x
    simp only [B]
    ring
  have hbound : ∀ᵐ x ∂standardGaussianMeasure,
      ∀ q ∈ Metric.closedBall z.2 1, ‖F' q x‖ ≤ B x :=
    Filter.Eventually.of_forall fun x q hq => by
      have htarget : ‖(z.1, q)‖ ≤ A := by
        dsimp [A]
        have : |q - z.2| ≤ 1 := by simpa [Real.dist_eq] using hq
        exact (norm_replace_snd_le_norm_add_abs_sub z q).trans (by linarith)
      have hLnonneg : 0 ≤ L := by simpa [L] using contractedInterpolationGrowth_nonneg c t
      have hleft : ‖(z.1, q)‖ + L * ‖x‖ ≤ A + L * ‖x‖ :=
        add_le_add htarget le_rfl
      have hright : 2 * ‖x‖ + ‖(z.1, q)‖ ≤ 2 * ‖x‖ + A := by linarith
      have hprod :
          (‖(z.1, q)‖ + L * ‖x‖) * (2 * ‖x‖ + ‖(z.1, q)‖) ≤
            (A + L * ‖x‖) * (2 * ‖x‖ + A) := by
        gcongr
      have hscale :
          P * (a / v * ((‖(z.1, q)‖ + L * ‖x‖) *
            (2 * ‖x‖ + ‖(z.1, q)‖)) + a) ≤ B x := by
        dsimp [B]
        have hav : 0 ≤ a / v := div_nonneg ha hv.le
        have hscaled := mul_le_mul_of_nonneg_left hprod hav
        exact mul_le_mul_of_nonneg_left (add_le_add hscaled le_rfl) hP
      rw [Real.norm_eq_abs]
      calc
        |F' q x| ≤ numeratorObservationDerivativeSourceMajorant c t (z.1, q) x := by
          simpa [F', v] using
            abs_posteriorNumeratorIntegrand_snd_snd_derivative_le_majorant hc ht (z.1, q) x
        _ = P * (a / v * ((‖(z.1, q)‖ + L * ‖x‖) *
              (2 * ‖x‖ + ‖(z.1, q)‖)) + a) := by
          simp only [numeratorObservationDerivativeSourceMajorant, P, a, v, L]
        _ ≤ B x := hscale
  have hdiff : ∀ᵐ x ∂standardGaussianMeasure,
      ∀ q ∈ Metric.closedBall z.2 1, HasDerivAt (F · x) (F' q x) q :=
    Filter.Eventually.of_forall fun x q _ => by
      simpa [F, F', v] using hasDerivAt_posteriorNumeratorIntegrand_snd_snd hc ht (z.1, q) x
  have hresult := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := standardGaussianMeasure) (F := F) (x₀ := z.2)
    (s := Metric.closedBall z.2 1) (bound := B)
    (Metric.closedBall_mem_nhds _ (by norm_num : (0 : ℝ) < 1))
    hF_meas hF_int hF'_meas hbound hB_int hdiff
  simpa [F, F', v] using hresult.2

/-- Actual second-observation derivative of the first Bochner numerator
coordinate.  The source projection is exact, so this is an actual posterior
statement rather than a surrogate score identity. -/
theorem hasDerivAt_posteriorNumerator_snd_fst
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    letI : AddCommGroup ℝ := Real.normedCommRing.toAddCommGroup
    letI : Module ℝ ℝ := (NormedAlgebra.toNormedSpace ℝ).toModule
    HasDerivAt
      (fun q : ℝ => (posteriorNumerator κ c t (z.1, q)).1)
      (∫ x : ℝ × ℝ,
        additiveGaussianKernelReal_observationSndDerivative
          (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z *
          ((1 - t)⁻¹ * (affineRadialTwist κ x - z).1)
          ∂standardGaussianMeasure) z.2 := by
  have hsource := hasDerivAt_sourceNumeratorFstIntegral_snd (κ := κ) hc ht z
  apply hsource.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun q => by
    symm
    exact sourceNumeratorFstIntegral_eq_posteriorNumerator_fst (κ := κ) hc ht (z.1, q)

/-- Actual second-observation derivative of the second Bochner numerator
coordinate, including the nonzero derivative of the observation displacement.
-/
theorem hasDerivAt_posteriorNumerator_snd_snd
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    letI : AddCommGroup ℝ := Real.normedCommRing.toAddCommGroup
    letI : Module ℝ ℝ := (NormedAlgebra.toNormedSpace ℝ).toModule
    HasDerivAt
      (fun q : ℝ => (posteriorNumerator κ c t (z.1, q)).2)
      (∫ x : ℝ × ℝ,
        additiveGaussianKernelReal_observationSndDerivative
          (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z *
          ((1 - t)⁻¹ * (affineRadialTwist κ x - z).2) -
        additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation κ c t x) z * (1 - t)⁻¹
          ∂standardGaussianMeasure) z.2 := by
  have hsource := hasDerivAt_sourceNumeratorSndIntegral_snd (κ := κ) hc ht z
  apply hsource.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun q => by
    symm
    simpa only [Prod.snd_sub] using
      sourceNumeratorSndIntegral_eq_posteriorNumerator_snd (κ := κ) hc ht (z.1, q)

/-- Second observation-coordinate derivative of the first coordinate of the
actual calibrated posterior velocity.  Together with the two first-column
theorems below, this gives three of the four genuine fixed-refresh Jacobian
entries by source-integral differentiation rather than symbolic quotient
manipulation. -/
theorem hasDerivAt_posteriorVelocity_snd_fst
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    letI : AddCommGroup ℝ := Real.normedCommRing.toAddCommGroup
    letI : Module ℝ ℝ := (NormedAlgebra.toNormedSpace ℝ).toModule
    HasDerivAt
      (fun q : ℝ => (posteriorVelocity κ c t (z.1, q)).1)
      (((∫ x : ℝ × ℝ,
          additiveGaussianKernelReal_observationSndDerivative
            (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z *
            ((1 - t)⁻¹ * (affineRadialTwist κ x - z).1)
            ∂standardGaussianMeasure) * posteriorDenominatorReal κ c t z -
        (posteriorNumerator κ c t z).1 *
          (∫ x : ℝ × ℝ,
            additiveGaussianKernelReal_observationSndDerivative
              (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z
              ∂standardGaussianMeasure)) /
        (posteriorDenominatorReal κ c t z) ^ 2) z.2 := by
  have hnum := hasDerivAt_posteriorNumerator_snd_fst (κ := κ) hc ht z
  have hsource_den := hasDerivAt_sourceKernel_integral_snd (κ := κ) hc ht z
  have hden : HasDerivAt
      (fun q : ℝ => posteriorDenominatorReal κ c t (z.1, q))
      (∫ x : ℝ × ℝ,
        additiveGaussianKernelReal_observationSndDerivative
          (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z
          ∂standardGaussianMeasure) z.2 := by
    apply hsource_den.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun q =>
      posteriorDenominatorReal_eq_source_integral hc ht (z.1, q)
  have hne : posteriorDenominatorReal κ c t z ≠ 0 :=
    ne_of_gt (posteriorDenominatorReal_pos hc ht z)
  convert hnum.div hden hne using 1
  · ext q
    simp [posteriorVelocity, branchVelocity, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- The final fixed-refresh coordinate derivative of the calibrated posterior
velocity.  All four entries of the observation Jacobian now come from
locally dominated differentiation of the genuine source integrals.  This is
still pointwise-in-`(c,t,z)`: no global Sobolev or RLF estimate is inferred.
-/
theorem hasDerivAt_posteriorVelocity_snd_snd
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    letI : AddCommGroup ℝ := Real.normedCommRing.toAddCommGroup
    letI : Module ℝ ℝ := (NormedAlgebra.toNormedSpace ℝ).toModule
    HasDerivAt
      (fun q : ℝ => (posteriorVelocity κ c t (z.1, q)).2)
      (((∫ x : ℝ × ℝ,
          additiveGaussianKernelReal_observationSndDerivative
            (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z *
            ((1 - t)⁻¹ * (affineRadialTwist κ x - z).2) -
          additiveGaussianKernelReal (ouPosteriorVariance c t)
            (ouContractedInterpolation κ c t x) z * (1 - t)⁻¹
            ∂standardGaussianMeasure) * posteriorDenominatorReal κ c t z -
        (posteriorNumerator κ c t z).2 *
          (∫ x : ℝ × ℝ,
            additiveGaussianKernelReal_observationSndDerivative
              (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z
              ∂standardGaussianMeasure)) /
        (posteriorDenominatorReal κ c t z) ^ 2) z.2 := by
  have hnum := hasDerivAt_posteriorNumerator_snd_snd (κ := κ) hc ht z
  have hsource_den := hasDerivAt_sourceKernel_integral_snd (κ := κ) hc ht z
  have hden : HasDerivAt
      (fun q : ℝ => posteriorDenominatorReal κ c t (z.1, q))
      (∫ x : ℝ × ℝ,
        additiveGaussianKernelReal_observationSndDerivative
          (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z
          ∂standardGaussianMeasure) z.2 := by
    apply hsource_den.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun q =>
      posteriorDenominatorReal_eq_source_integral hc ht (z.1, q)
  have hne : posteriorDenominatorReal κ c t z ≠ 0 :=
    ne_of_gt (posteriorDenominatorReal_pos hc ht z)
  convert hnum.div hden hne using 1
  · ext q
    simp [posteriorVelocity, branchVelocity, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- The first observation-coordinate derivative of the first coordinate of
the actual calibrated posterior velocity.  This is a fixed-refresh quotient
rule assembled from the real numerator and denominator interchanges; it does
not provide a global Jacobian estimate. -/
theorem hasDerivAt_posteriorVelocity_fst_fst
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    letI : AddCommGroup ℝ := Real.normedCommRing.toAddCommGroup
    letI : Module ℝ ℝ := (NormedAlgebra.toNormedSpace ℝ).toModule
    HasDerivAt
      (fun q : ℝ => (posteriorVelocity κ c t (q, z.2)).1)
      (((∫ x : ℝ × ℝ,
          additiveGaussianKernelReal_observationFstDerivative
            (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z *
            ((1 - t)⁻¹ * (affineRadialTwist κ x - z).1) -
          additiveGaussianKernelReal (ouPosteriorVariance c t)
            (ouContractedInterpolation κ c t x) z * (1 - t)⁻¹
            ∂standardGaussianMeasure) * posteriorDenominatorReal κ c t z -
        (posteriorNumerator κ c t z).1 *
          (∫ x : ℝ × ℝ,
            additiveGaussianKernelReal_observationFstDerivative
              (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z
              ∂standardGaussianMeasure)) /
        (posteriorDenominatorReal κ c t z) ^ 2) z.1 := by
  have hnum := hasDerivAt_posteriorNumerator_fst_fst (κ := κ) hc ht z
  have hsource_den := hasDerivAt_sourceKernel_integral_fst (κ := κ) hc ht z
  have hden : HasDerivAt
      (fun q : ℝ => posteriorDenominatorReal κ c t (q, z.2))
      (∫ x : ℝ × ℝ,
        additiveGaussianKernelReal_observationFstDerivative
          (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z
          ∂standardGaussianMeasure) z.1 := by
    apply hsource_den.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun q =>
      posteriorDenominatorReal_eq_source_integral hc ht (q, z.2)
  have hne : posteriorDenominatorReal κ c t z ≠ 0 :=
    ne_of_gt (posteriorDenominatorReal_pos hc ht z)
  convert hnum.div hden hne using 1
  · ext q
    simp [posteriorVelocity, branchVelocity, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- The first observation-coordinate derivative of the second coordinate of
the actual calibrated posterior velocity. -/
theorem hasDerivAt_posteriorVelocity_fst_snd
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    letI : AddCommGroup ℝ := Real.normedCommRing.toAddCommGroup
    letI : Module ℝ ℝ := (NormedAlgebra.toNormedSpace ℝ).toModule
    HasDerivAt
      (fun q : ℝ => (posteriorVelocity κ c t (q, z.2)).2)
      (((∫ x : ℝ × ℝ,
          additiveGaussianKernelReal_observationFstDerivative
            (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z *
            ((1 - t)⁻¹ * (affineRadialTwist κ x - z).2)
            ∂standardGaussianMeasure) * posteriorDenominatorReal κ c t z -
        (posteriorNumerator κ c t z).2 *
          (∫ x : ℝ × ℝ,
            additiveGaussianKernelReal_observationFstDerivative
              (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z
              ∂standardGaussianMeasure)) /
        (posteriorDenominatorReal κ c t z) ^ 2) z.1 := by
  have hnum := hasDerivAt_posteriorNumerator_fst_snd (κ := κ) hc ht z
  have hsource_den := hasDerivAt_sourceKernel_integral_fst (κ := κ) hc ht z
  have hden : HasDerivAt
      (fun q : ℝ => posteriorDenominatorReal κ c t (q, z.2))
      (∫ x : ℝ × ℝ,
        additiveGaussianKernelReal_observationFstDerivative
          (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z
          ∂standardGaussianMeasure) z.1 := by
    apply hsource_den.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun q =>
      posteriorDenominatorReal_eq_source_integral hc ht (q, z.2)
  have hne : posteriorDenominatorReal κ c t z ≠ 0 :=
    ne_of_gt (posteriorDenominatorReal_pos hc ht z)
  convert hnum.div hden hne using 1
  · ext q
    simp [posteriorVelocity, branchVelocity, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- The first coordinate derivative of the actual posterior normalizing
denominator.  This transfers the dominated source-integral derivative through
the already verified source representation; it does not yet differentiate the
vector numerator or the posterior quotient. -/
theorem hasDerivAt_posteriorDenominatorReal_fst
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    HasDerivAt
      (fun q : ℝ => posteriorDenominatorReal κ c t (q, z.2))
      (∫ x : ℝ × ℝ,
        additiveGaussianKernelReal_observationFstDerivative
          (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z
          ∂standardGaussianMeasure) z.1 := by
  have hsource := hasDerivAt_sourceKernel_integral_fst (κ := κ) hc ht z
  apply hsource.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun q =>
    posteriorDenominatorReal_eq_source_integral hc ht (q, z.2)

/-- The second coordinate derivative of the actual posterior normalizing
denominator, with the same exact signed kernel integral. -/
theorem hasDerivAt_posteriorDenominatorReal_snd
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    HasDerivAt
      (fun q : ℝ => posteriorDenominatorReal κ c t (z.1, q))
      (∫ x : ℝ × ℝ,
        additiveGaussianKernelReal_observationSndDerivative
          (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z
          ∂standardGaussianMeasure) z.2 := by
  have hsource := hasDerivAt_sourceKernel_integral_snd (κ := κ) hc ht z
  apply hsource.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun q =>
    posteriorDenominatorReal_eq_source_integral hc ht (z.1, q)

/-- Computable first-coordinate derivative identity for the actual posterior
normalizing denominator. -/
theorem deriv_posteriorDenominatorReal_fst
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    deriv (fun q : ℝ => posteriorDenominatorReal κ c t (q, z.2)) z.1 =
      ∫ x : ℝ × ℝ,
        additiveGaussianKernelReal_observationFstDerivative
          (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z
          ∂standardGaussianMeasure :=
  (hasDerivAt_posteriorDenominatorReal_fst (κ := κ) hc ht z).deriv

/-- Computable second-coordinate derivative identity for the actual posterior
normalizing denominator. -/
theorem deriv_posteriorDenominatorReal_snd
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    deriv (fun q : ℝ => posteriorDenominatorReal κ c t (z.1, q)) z.2 =
      ∫ x : ℝ × ℝ,
        additiveGaussianKernelReal_observationSndDerivative
          (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z
          ∂standardGaussianMeasure :=
  (hasDerivAt_posteriorDenominatorReal_snd (κ := κ) hc ht z).deriv

/-- The exact first signed likelihood derivative is source-integrable after
composition with the real contracted interpolation.  This establishes the
domination ingredient for one coordinate before any claim of
differentiation-under-the-integral or quotient regularity. -/
theorem observationFstDerivative_integrable_source
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    Integrable (fun x : ℝ × ℝ =>
      additiveGaussianKernelReal_observationFstDerivative
        (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z)
      standardGaussianMeasure := by
  letI : IsFiniteMeasure standardGaussianMeasure := by infer_instance
  let v : ℝ := ouPosteriorVariance c t
  let L : ℝ := contractedInterpolationGrowth c t
  let P : ℝ := (2 * Real.pi * v)⁻¹
  have hv : 0 < v := by
    simpa [v] using ouPosteriorVariance_pos hc ht
  have hP : 0 ≤ P := by
    dsimp [P]
    exact (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) hv)).le
  have hmajorant : Integrable (fun x : ℝ × ℝ =>
      P * ((‖z‖ + L * ‖x‖) / v)) standardGaussianMeasure := by
    simpa [P, L] using observationDerivativeSourceMajorant_integrable hv c t z
  apply hmajorant.mono'
  · have hkernel : Continuous (fun m : ℝ × ℝ =>
        additiveGaussianKernelReal_observationFstDerivative v m z) := by
      unfold additiveGaussianKernelReal_observationFstDerivative
        additiveGaussianKernelReal radiusSquared
      fun_prop
    exact (hkernel.comp (continuous_ouContractedInterpolation κ c t)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by
      have hcentre : ‖ouContractedInterpolation κ c t x‖ ≤ L * ‖x‖ := by
        simpa [L] using norm_ouContractedInterpolation_le_growth κ c t x
      have hinput : ‖z‖ + ‖ouContractedInterpolation κ c t x‖ ≤
          ‖z‖ + L * ‖x‖ := by linarith
      have hquotient :
          (‖z‖ + ‖ouContractedInterpolation κ c t x‖) / v ≤
            (‖z‖ + L * ‖x‖) / v :=
        div_le_div_of_nonneg_right hinput hv.le
      rw [Real.norm_eq_abs]
      calc
        |additiveGaussianKernelReal_observationFstDerivative v
            (ouContractedInterpolation κ c t x) z| ≤
            P * ((‖z‖ + ‖ouContractedInterpolation κ c t x‖) / v) := by
          simpa [P] using
            abs_additiveGaussianKernelReal_observationFstDerivative_le hv
              (ouContractedInterpolation κ c t x) z
        _ ≤ P * ((‖z‖ + L * ‖x‖) / v) :=
          mul_le_mul_of_nonneg_left hquotient hP

/-- Symmetric source-integrability theorem for the second signed likelihood
derivative. -/
theorem observationSndDerivative_integrable_source
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    Integrable (fun x : ℝ × ℝ =>
      additiveGaussianKernelReal_observationSndDerivative
        (ouPosteriorVariance c t) (ouContractedInterpolation κ c t x) z)
      standardGaussianMeasure := by
  letI : IsFiniteMeasure standardGaussianMeasure := by infer_instance
  let v : ℝ := ouPosteriorVariance c t
  let L : ℝ := contractedInterpolationGrowth c t
  let P : ℝ := (2 * Real.pi * v)⁻¹
  have hv : 0 < v := by
    simpa [v] using ouPosteriorVariance_pos hc ht
  have hP : 0 ≤ P := by
    dsimp [P]
    exact (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) hv)).le
  have hmajorant : Integrable (fun x : ℝ × ℝ =>
      P * ((‖z‖ + L * ‖x‖) / v)) standardGaussianMeasure := by
    simpa [P, L] using observationDerivativeSourceMajorant_integrable hv c t z
  apply hmajorant.mono'
  · have hkernel : Continuous (fun m : ℝ × ℝ =>
        additiveGaussianKernelReal_observationSndDerivative v m z) := by
      unfold additiveGaussianKernelReal_observationSndDerivative
        additiveGaussianKernelReal radiusSquared
      fun_prop
    exact (hkernel.comp (continuous_ouContractedInterpolation κ c t)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by
      have hcentre : ‖ouContractedInterpolation κ c t x‖ ≤ L * ‖x‖ := by
        simpa [L] using norm_ouContractedInterpolation_le_growth κ c t x
      have hinput : ‖z‖ + ‖ouContractedInterpolation κ c t x‖ ≤
          ‖z‖ + L * ‖x‖ := by linarith
      have hquotient :
          (‖z‖ + ‖ouContractedInterpolation κ c t x‖) / v ≤
            (‖z‖ + L * ‖x‖) / v :=
        div_le_div_of_nonneg_right hinput hv.le
      rw [Real.norm_eq_abs]
      calc
        |additiveGaussianKernelReal_observationSndDerivative v
            (ouContractedInterpolation κ c t x) z| ≤
            P * ((‖z‖ + ‖ouContractedInterpolation κ c t x‖) / v) := by
          simpa [P] using
            abs_additiveGaussianKernelReal_observationSndDerivative_le hv
              (ouContractedInterpolation κ c t x) z
        _ ≤ P * ((‖z‖ + L * ‖x‖) / v) :=
          mul_le_mul_of_nonneg_left hquotient hP

end

end VPSP.RadialTwistPosteriorKernelObservationDerivative

#print axioms
  VPSP.RadialTwistPosteriorKernelObservationDerivative.hasDerivAt_additiveGaussianKernelReal_fst
#print axioms
  VPSP.RadialTwistPosteriorKernelObservationDerivative.hasDerivAt_additiveGaussianKernelReal_snd
#print axioms
  VPSP.RadialTwistPosteriorKernelObservationDerivative.deriv_additiveGaussianKernelReal_fst
#print axioms
  VPSP.RadialTwistPosteriorKernelObservationDerivative.deriv_additiveGaussianKernelReal_snd
#print axioms
  VPSP.RadialTwistPosteriorKernelObservationDerivative.abs_additiveGaussianKernelReal_observationFstDerivative_le
#print axioms
  VPSP.RadialTwistPosteriorKernelObservationDerivative.abs_additiveGaussianKernelReal_observationSndDerivative_le
#print axioms
  VPSP.RadialTwistPosteriorKernelObservationDerivative.observationDerivativeSourceMajorant_integrable
#print axioms
  VPSP.RadialTwistPosteriorKernelObservationDerivative.observationFstDerivative_integrable_source
#print axioms
  VPSP.RadialTwistPosteriorKernelObservationDerivative.observationSndDerivative_integrable_source
#print axioms
  VPSP.RadialTwistPosteriorKernelObservationDerivative.hasDerivAt_sourceKernel_integral_fst
#print axioms
  VPSP.RadialTwistPosteriorKernelObservationDerivative.hasDerivAt_sourceKernel_integral_snd
#print axioms
  VPSP.RadialTwistPosteriorKernelObservationDerivative.hasDerivAt_posteriorDenominatorReal_fst
#print axioms
  VPSP.RadialTwistPosteriorKernelObservationDerivative.hasDerivAt_posteriorDenominatorReal_snd
#print axioms
  VPSP.RadialTwistPosteriorKernelObservationDerivative.deriv_posteriorDenominatorReal_fst
#print axioms
  VPSP.RadialTwistPosteriorKernelObservationDerivative.deriv_posteriorDenominatorReal_snd
#print axioms
  VPSP.RadialTwistPosteriorKernelObservationDerivative.hasDerivAt_posteriorNumeratorIntegrand_fst_fst
#print axioms
  VPSP.RadialTwistPosteriorKernelObservationDerivative.hasDerivAt_posteriorNumeratorIntegrand_fst_snd
#print axioms
  VPSP.RadialTwistPosteriorKernelObservationDerivative.hasDerivAt_posteriorNumeratorIntegrand_snd_fst
#print axioms
  VPSP.RadialTwistPosteriorKernelObservationDerivative.hasDerivAt_posteriorNumeratorIntegrand_snd_snd
#print axioms
  VPSP.RadialTwistPosteriorKernelObservationDerivative.numeratorObservationDerivativeSourceMajorant_integrable
#print axioms
  VPSP.RadialTwistPosteriorKernelObservationDerivative.posteriorNumeratorIntegrand_fst_fst_derivative_integrable_source
#print axioms
  VPSP.RadialTwistPosteriorKernelObservationDerivative.hasDerivAt_sourceNumeratorFstIntegral_fst
#print axioms
  VPSP.RadialTwistPosteriorKernelObservationDerivative.hasDerivAt_posteriorNumerator_fst_fst
#print axioms
  VPSP.RadialTwistPosteriorKernelObservationDerivative.deriv_posteriorNumerator_fst_fst
#print axioms
  VPSP.RadialTwistPosteriorKernelObservationDerivative.abs_posteriorNumeratorIntegrand_fst_snd_derivative_le_majorant
#print axioms
  VPSP.RadialTwistPosteriorKernelObservationDerivative.posteriorNumeratorIntegrand_fst_snd_derivative_integrable_source
#print axioms
  VPSP.RadialTwistPosteriorKernelObservationDerivative.hasDerivAt_sourceNumeratorSndIntegral_fst
#print axioms
  VPSP.RadialTwistPosteriorKernelObservationDerivative.hasDerivAt_posteriorNumerator_fst_snd
#print axioms
  VPSP.RadialTwistPosteriorKernelObservationDerivative.hasDerivAt_posteriorVelocity_fst_fst
#print axioms
  VPSP.RadialTwistPosteriorKernelObservationDerivative.hasDerivAt_posteriorVelocity_fst_snd
#print axioms
  VPSP.RadialTwistPosteriorKernelObservationDerivative.abs_posteriorNumeratorIntegrand_snd_snd_derivative_le_majorant
#print axioms
  VPSP.RadialTwistPosteriorKernelObservationDerivative.hasDerivAt_sourceNumeratorFstIntegral_snd
#print axioms
  VPSP.RadialTwistPosteriorKernelObservationDerivative.hasDerivAt_sourceNumeratorSndIntegral_snd
#print axioms
  VPSP.RadialTwistPosteriorKernelObservationDerivative.hasDerivAt_posteriorNumerator_snd_fst
#print axioms
  VPSP.RadialTwistPosteriorKernelObservationDerivative.hasDerivAt_posteriorNumerator_snd_snd
#print axioms
  VPSP.RadialTwistPosteriorKernelObservationDerivative.hasDerivAt_posteriorVelocity_snd_fst
#print axioms
  VPSP.RadialTwistPosteriorKernelObservationDerivative.hasDerivAt_posteriorVelocity_snd_snd
