import Mathlib.Analysis.Calculus.MeanValue
import Research.NoiseSelectedRectification.RadialTwistPositiveNoiseVelocity

/-!
# Local spatial modulus of the positive-noise posterior

This file isolates the observation-variable estimates needed before any ODE
well-posedness claim.  The Gaussian likelihood is controlled only on a fixed
observation ball, with explicit dependence on the kernel centre and the
positive variance.  The posterior quotient estimate keeps the exact
core/outside numerator and denominator increments visible.

There is deliberately no global Lipschitz assertion: the local kernel
constant grows with the centre, and passing it through the Gaussian source
integral requires separate moment estimates.
-/

namespace VPSP.RadialTwistPosteriorSpatialModulus

open Set
open VPSP.GaussianRadialTwist
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPositiveNoiseNumerator
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.PosteriorMultibranchQuotient

noncomputable section

/-- Squaring is Lipschitz on a bounded real interval, with the sharp elementary
factor obtained from `a^2 - b^2 = (a-b)(a+b)`. -/
theorem abs_sq_sub_sq_le {a b A : ℝ}
    (ha : |a| ≤ A) (hb : |b| ≤ A) :
    |a ^ 2 - b ^ 2| ≤ 2 * A * |a - b| := by
  have hA : 0 ≤ A := le_trans (abs_nonneg a) ha
  rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul]
  have hab : |a + b| ≤ 2 * A := by
    calc
      |a + b| ≤ |a| + |b| := abs_add_le a b
      _ ≤ A + A := add_le_add ha hb
      _ = 2 * A := by ring
  calc
    |a - b| * |a + b| ≤ |a - b| * (2 * A) :=
      mul_le_mul_of_nonneg_left hab (abs_nonneg _)
    _ = 2 * A * |a - b| := by ring

/-- On a product-norm observation ball, squared Euclidean distance to a fixed
centre has an explicit local modulus. -/
theorem abs_radiusSquared_sub_radiusSquared_le
    {z w m : ℝ × ℝ} {R : ℝ}
    (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    |radiusSquared (z - m) - radiusSquared (w - m)| ≤
      4 * (R + ‖m‖) * ‖z - w‖ := by
  have hR : 0 ≤ R := le_trans (norm_nonneg z) hz
  have hm1 : |m.1| ≤ ‖m‖ := by
    simpa [Real.norm_eq_abs] using norm_fst_le m
  have hm2 : |m.2| ≤ ‖m‖ := by
    simpa [Real.norm_eq_abs] using norm_snd_le m
  have hz1 : |z.1| ≤ R := by
    exact (show |z.1| ≤ ‖z‖ by
      simpa [Real.norm_eq_abs] using norm_fst_le z).trans hz
  have hz2 : |z.2| ≤ R := by
    exact (show |z.2| ≤ ‖z‖ by
      simpa [Real.norm_eq_abs] using norm_snd_le z).trans hz
  have hw1 : |w.1| ≤ R := by
    exact (show |w.1| ≤ ‖w‖ by
      simpa [Real.norm_eq_abs] using norm_fst_le w).trans hw
  have hw2 : |w.2| ≤ R := by
    exact (show |w.2| ≤ ‖w‖ by
      simpa [Real.norm_eq_abs] using norm_snd_le w).trans hw
  have hzm1 : |z.1 - m.1| ≤ R + ‖m‖ := by
    calc
      |z.1 - m.1| ≤ |z.1| + |m.1| := abs_sub _ _
      _ ≤ R + ‖m‖ := add_le_add hz1 hm1
  have hzm2 : |z.2 - m.2| ≤ R + ‖m‖ := by
    calc
      |z.2 - m.2| ≤ |z.2| + |m.2| := abs_sub _ _
      _ ≤ R + ‖m‖ := add_le_add hz2 hm2
  have hwm1 : |w.1 - m.1| ≤ R + ‖m‖ := by
    calc
      |w.1 - m.1| ≤ |w.1| + |m.1| := abs_sub _ _
      _ ≤ R + ‖m‖ := add_le_add hw1 hm1
  have hwm2 : |w.2 - m.2| ≤ R + ‖m‖ := by
    calc
      |w.2 - m.2| ≤ |w.2| + |m.2| := abs_sub _ _
      _ ≤ R + ‖m‖ := add_le_add hw2 hm2
  have hd1 : |z.1 - w.1| ≤ ‖z - w‖ := by
    simpa [Real.norm_eq_abs] using norm_fst_le (z - w)
  have hd2 : |z.2 - w.2| ≤ ‖z - w‖ := by
    simpa [Real.norm_eq_abs] using norm_snd_le (z - w)
  have hs1 := abs_sq_sub_sq_le hzm1 hwm1
  have hs2 := abs_sq_sub_sq_le hzm2 hwm2
  have hs1' : |(z.1 - m.1) ^ 2 - (w.1 - m.1) ^ 2| ≤
      2 * (R + ‖m‖) * |z.1 - w.1| := by
    simpa only [sub_sub_sub_cancel_right] using hs1
  have hs2' : |(z.2 - m.2) ^ 2 - (w.2 - m.2) ^ 2| ≤
      2 * (R + ‖m‖) * |z.2 - w.2| := by
    simpa only [sub_sub_sub_cancel_right] using hs2
  have hA : 0 ≤ R + ‖m‖ := add_nonneg hR (norm_nonneg _)
  unfold radiusSquared
  dsimp only [Prod.fst_sub, Prod.snd_sub]
  calc
    |((z.1 - m.1) ^ 2 + (z.2 - m.2) ^ 2) -
        ((w.1 - m.1) ^ 2 + (w.2 - m.2) ^ 2)| ≤
        |(z.1 - m.1) ^ 2 - (w.1 - m.1) ^ 2| +
          |(z.2 - m.2) ^ 2 - (w.2 - m.2) ^ 2| := by
      rw [show ((z.1 - m.1) ^ 2 + (z.2 - m.2) ^ 2) -
          ((w.1 - m.1) ^ 2 + (w.2 - m.2) ^ 2) =
          ((z.1 - m.1) ^ 2 - (w.1 - m.1) ^ 2) +
            ((z.2 - m.2) ^ 2 - (w.2 - m.2) ^ 2) by ring]
      exact abs_add_le _ _
    _ ≤ 2 * (R + ‖m‖) * |z.1 - w.1| +
          2 * (R + ‖m‖) * |z.2 - w.2| := add_le_add hs1' hs2'
    _ ≤ 2 * (R + ‖m‖) * ‖z - w‖ +
          2 * (R + ‖m‖) * ‖z - w‖ := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hd1 (mul_nonneg (by norm_num) hA))
        (mul_le_mul_of_nonneg_left hd2 (mul_nonneg (by norm_num) hA))
    _ = 4 * (R + ‖m‖) * ‖z - w‖ := by ring

/-- The exponential is one-Lipschitz on the nonpositive half-line.  This is
the exact one-dimensional mean-value step used by the Gaussian kernel bound. -/
theorem abs_exp_sub_exp_le_abs_sub_of_nonpos {a b : ℝ}
    (ha : a ≤ 0) (hb : b ≤ 0) :
    |Real.exp a - Real.exp b| ≤ |a - b| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.exp) (f' := Real.exp) (s := Set.Iic (0 : ℝ)) (C := 1)
    (fun x _hx => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    (fun x hx => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
      exact Real.exp_le_one_iff.mpr hx)
    (convex_Iic 0) hb ha
  simpa [Real.norm_eq_abs, abs_sub_comm] using h

/-- Concrete local spatial modulus for the planar additive Gaussian kernel.
The bound is local in `z,w`, and its centre dependence is retained rather
than hidden behind an invalid global constant. -/
theorem abs_additiveGaussianKernelReal_sub_le
    {v : ℝ} (hv : 0 < v) {z w m : ℝ × ℝ} {R : ℝ}
    (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    |additiveGaussianKernelReal v m z -
        additiveGaussianKernelReal v m w| ≤
      (2 * Real.pi * v)⁻¹ * (2 / v) * (R + ‖m‖) * ‖z - w‖ := by
  let qz : ℝ := -radiusSquared (z - m) / (2 * v)
  let qw : ℝ := -radiusSquared (w - m) / (2 * v)
  have hqz : qz ≤ 0 := by
    dsimp [qz]
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by unfold radiusSquared; positivity))
      (mul_nonneg (by norm_num) hv.le)
  have hqw : qw ≤ 0 := by
    dsimp [qw]
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by unfold radiusSquared; positivity))
      (mul_nonneg (by norm_num) hv.le)
  have hexp := abs_exp_sub_exp_le_abs_sub_of_nonpos hqz hqw
  have hradius := abs_radiusSquared_sub_radiusSquared_le hz hw (m := m)
  have hnormalizer : 0 ≤ (2 * Real.pi * v)⁻¹ :=
    (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) hv)).le
  have hvnonneg : 0 ≤ (2 * v)⁻¹ := (inv_pos.mpr (mul_pos (by norm_num) hv)).le
  unfold additiveGaussianKernelReal
  change |(2 * Real.pi * v)⁻¹ * Real.exp qz -
      (2 * Real.pi * v)⁻¹ * Real.exp qw| ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg hnormalizer]
  calc
    (2 * Real.pi * v)⁻¹ * |Real.exp qz - Real.exp qw| ≤
        (2 * Real.pi * v)⁻¹ * |qz - qw| :=
      mul_le_mul_of_nonneg_left hexp hnormalizer
    _ = (2 * Real.pi * v)⁻¹ *
        ((2 * v)⁻¹ *
          |radiusSquared (z - m) - radiusSquared (w - m)|) := by
      congr 1
      dsimp [qz, qw]
      rw [show -radiusSquared (z - m) / (2 * v) -
          -radiusSquared (w - m) / (2 * v) =
          -(2 * v)⁻¹ *
            (radiusSquared (z - m) - radiusSquared (w - m)) by
        field_simp [ne_of_gt hv]
        ring]
      rw [abs_mul, abs_neg, abs_of_nonneg hvnonneg]
    _ ≤ (2 * Real.pi * v)⁻¹ *
        ((2 * v)⁻¹ * (4 * (R + ‖m‖) * ‖z - w‖)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hradius hvnonneg) hnormalizer
    _ = (2 * Real.pi * v)⁻¹ * (2 / v) * (R + ‖m‖) * ‖z - w‖ := by
      field_simp [ne_of_gt hv]
      ring

/-- Full denominator-aware posterior quotient modulus.  The exact
core/outside increments remain on the right-hand side, so neither branch is
discarded when this estimate is used in a local ODE argument. -/
theorem norm_posteriorVelocity_sub_posteriorVelocity_le
    {kappa alpha c t : ℝ} (hc : 0 < c) (ht : t < 1)
    (z w : ℝ × ℝ) :
    ‖posteriorVelocity kappa c t z - posteriorVelocity kappa c t w‖ ≤
      (posteriorDenominatorReal kappa c t z)⁻¹ *
        ‖(corePosteriorNumerator kappa alpha c t z -
              corePosteriorNumerator kappa alpha c t w) +
          (outsidePosteriorNumerator kappa alpha c t z -
              outsidePosteriorNumerator kappa alpha c t w)‖ +
      (|(corePosteriorDenominatorReal kappa alpha c t z -
            corePosteriorDenominatorReal kappa alpha c t w) +
          (outsidePosteriorDenominatorReal kappa alpha c t z -
            outsidePosteriorDenominatorReal kappa alpha c t w)| /
        (posteriorDenominatorReal kappa c t z *
          posteriorDenominatorReal kappa c t w)) *
        ‖corePosteriorNumerator kappa alpha c t w +
          outsidePosteriorNumerator kappa alpha c t w‖ := by
  have hquot := norm_branchVelocity_sub_branchVelocity_le
    (posteriorNumerator kappa c t z) (posteriorNumerator kappa c t w)
    (denominator := posteriorDenominatorReal kappa c t z)
    (referenceDenominator := posteriorDenominatorReal kappa c t w)
    (posteriorDenominatorReal_pos hc ht z)
    (posteriorDenominatorReal_pos hc ht w)
  change ‖posteriorVelocity kappa c t z - posteriorVelocity kappa c t w‖ ≤ _ at hquot
  have hnz := posteriorNumerator_decomposition
    (κ := kappa) (α := alpha) hc ht z
  have hnw := posteriorNumerator_decomposition
    (κ := kappa) (α := alpha) hc ht w
  have hdz := posteriorDenominatorReal_decomposition
    (κ := kappa) (α := alpha) hc ht z
  have hdw := posteriorDenominatorReal_decomposition
    (κ := kappa) (α := alpha) hc ht w
  have hnumdiff : posteriorNumerator kappa c t z - posteriorNumerator kappa c t w =
      (corePosteriorNumerator kappa alpha c t z -
          corePosteriorNumerator kappa alpha c t w) +
        (outsidePosteriorNumerator kappa alpha c t z -
          outsidePosteriorNumerator kappa alpha c t w) := by
    rw [hnz, hnw]
    abel
  have hdendiff : posteriorDenominatorReal kappa c t z -
      posteriorDenominatorReal kappa c t w =
      (corePosteriorDenominatorReal kappa alpha c t z -
          corePosteriorDenominatorReal kappa alpha c t w) +
        (outsidePosteriorDenominatorReal kappa alpha c t z -
          outsidePosteriorDenominatorReal kappa alpha c t w) := by
    rw [hdz, hdw]
    ring
  rw [hnumdiff, hdendiff, hnw] at hquot
  exact hquot

end

end VPSP.RadialTwistPosteriorSpatialModulus

#print axioms VPSP.RadialTwistPosteriorSpatialModulus.abs_additiveGaussianKernelReal_sub_le
#print axioms VPSP.RadialTwistPosteriorSpatialModulus.norm_posteriorVelocity_sub_posteriorVelocity_le
