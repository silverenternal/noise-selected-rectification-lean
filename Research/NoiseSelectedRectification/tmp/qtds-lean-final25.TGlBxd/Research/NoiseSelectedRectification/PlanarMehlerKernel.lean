import Research.NoiseSelectedRectification.RadialTwistFullPushforwardDecomposition

/-!
# Concrete planar Mehler kernels

This module keeps two normalizations separate:

* `lebesgueMehlerKernel c x y` is the two-dimensional OU transition density
  with respect to Lebesgue measure;
* `gaussianMehlerKernel c x y` is its density relative to the standard planar
  Gaussian measure.

For fixed `0 < c < 1`, both kernels are measurable, finite, and strictly
positive.  Explicit lower bounds are proved when the source and observation
belong to two `radiusSquared` sublevel sets.  The constants depend on `c` and
the two radii; no endpoint-uniform conclusion is asserted.
-/

namespace VPSP.PlanarMehlerKernel

open Set MeasureTheory
open scoped ENNReal NNReal
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential

noncomputable section

/-- Conditional coordinate variance of the OU step `Y = c X + sqrt(1-c²) Z`. -/
def ouVariance (c : ℝ) : ℝ := 1 - c ^ 2

/-- Planar OU transition density relative to two-dimensional Lebesgue measure. -/
def lebesgueMehlerKernelReal (c : ℝ) (x y : ℝ × ℝ) : ℝ :=
  (2 * Real.pi * ouVariance c)⁻¹ *
    Real.exp (-radiusSquared (y - c • x) / (2 * ouVariance c))

def lebesgueMehlerKernel (c : ℝ) (x y : ℝ × ℝ) : ENNReal :=
  ENNReal.ofReal (lebesgueMehlerKernelReal c x y)

/-- Mehler kernel relative to the standard planar Gaussian reference measure.
This quotient definition prevents accidental mixing with the Lebesgue
normalization. -/
def gaussianMehlerKernel (c : ℝ) (x y : ℝ × ℝ) : ENNReal :=
  lebesgueMehlerKernel c x y / standardGaussianDensity y

theorem ouVariance_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    0 < ouVariance c := by
  unfold ouVariance
  nlinarith [mul_self_lt_mul_self hc0.le hc1]

/-- Elementary two-point radius estimate used by both compact lower bounds. -/
theorem radiusSquared_sub_smul_le (c : ℝ) (x y : ℝ × ℝ) :
    radiusSquared (y - c • x) ≤
      2 * (radiusSquared y + c ^ 2 * radiusSquared x) := by
  unfold radiusSquared
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  nlinarith [sq_nonneg (y.1 + c * x.1), sq_nonneg (y.2 + c * x.2)]

/-- Joint measurability in `(c,x,y)`. -/
theorem lebesgueMehlerKernel_measurable :
    Measurable (fun p : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) =>
      lebesgueMehlerKernel p.1 p.2.1 p.2.2) := by
  unfold lebesgueMehlerKernel lebesgueMehlerKernelReal ouVariance radiusSquared
  fun_prop

theorem lebesgueMehlerKernel_ne_top (c : ℝ) (x y : ℝ × ℝ) :
    lebesgueMehlerKernel c x y ≠ ∞ := ENNReal.ofReal_ne_top

theorem lebesgueMehlerKernel_pos {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (x y : ℝ × ℝ) :
    0 < lebesgueMehlerKernel c x y := by
  unfold lebesgueMehlerKernel
  rw [ENNReal.ofReal_pos]
  unfold lebesgueMehlerKernelReal
  exact mul_pos
    (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos)
      (ouVariance_pos hc0 hc1)))
    (Real.exp_pos _)

/-- Explicit Lebesgue-kernel lower bound on the product of the source ball
`radiusSquared x ≤ Rx` and observation ball `radiusSquared y ≤ Ry`. -/
def compactLebesgueLowerBound (c Rx Ry : ℝ) : ENNReal :=
  ENNReal.ofReal ((2 * Real.pi * ouVariance c)⁻¹ *
    Real.exp (-(Ry + c ^ 2 * Rx) / ouVariance c))

theorem compactLebesgueLowerBound_pos {c Rx Ry : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) :
    0 < compactLebesgueLowerBound c Rx Ry := by
  unfold compactLebesgueLowerBound
  rw [ENNReal.ofReal_pos]
  exact mul_pos
    (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos)
      (ouVariance_pos hc0 hc1)))
    (Real.exp_pos _)

theorem compactLebesgueLowerBound_le {c Rx Ry : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1)
    {x y : ℝ × ℝ}
    (hx : radiusSquared x ≤ Rx) (hy : radiusSquared y ≤ Ry) :
    compactLebesgueLowerBound c Rx Ry ≤ lebesgueMehlerKernel c x y := by
  apply ENNReal.ofReal_le_ofReal
  unfold lebesgueMehlerKernelReal
  apply mul_le_mul_of_nonneg_left
  · rw [Real.exp_le_exp]
    have hs := ouVariance_pos hc0 hc1
    rw [show -radiusSquared (y - c • x) / (2 * ouVariance c) =
      (-radiusSquared (y - c • x) / 2) / ouVariance c by ring]
    apply (div_le_div_iff_of_pos_right hs).2
    have hdist := radiusSquared_sub_smul_le c x y
    nlinarith
  · exact (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos)
      (ouVariance_pos hc0 hc1))).le

theorem standardGaussianDensity_pos (y : ℝ × ℝ) :
    0 < standardGaussianDensity y := by
  unfold standardGaussianDensity
  rw [ENNReal.ofReal_pos]
  exact mul_pos (inv_pos.mpr (mul_pos (by norm_num) Real.pi_pos)) (Real.exp_pos _)

theorem standardGaussianDensity_ne_top (y : ℝ × ℝ) :
    standardGaussianDensity y ≠ ∞ := ENNReal.ofReal_ne_top

/-- Joint measurability of the Gaussian-relative normalization. -/
theorem gaussianMehlerKernel_measurable :
    Measurable (fun p : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) =>
      gaussianMehlerKernel p.1 p.2.1 p.2.2) := by
  unfold gaussianMehlerKernel
  exact lebesgueMehlerKernel_measurable.fun_div
    (standardGaussianDensity_measurable.comp
      (measurable_snd.comp measurable_snd))

theorem gaussianMehlerKernel_ne_top (c : ℝ) (x y : ℝ × ℝ) :
    gaussianMehlerKernel c x y ≠ ∞ := by
  apply ENNReal.div_ne_top (lebesgueMehlerKernel_ne_top c x y)
  exact ne_of_gt (standardGaussianDensity_pos y)

theorem gaussianMehlerKernel_pos {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (x y : ℝ × ℝ) :
    0 < gaussianMehlerKernel c x y := by
  unfold gaussianMehlerKernel
  exact ENNReal.div_pos
    (ne_of_gt (lebesgueMehlerKernel_pos hc0 hc1 x y))
    (standardGaussianDensity_ne_top y)

/-- The global maximum of the normalized standard planar Gaussian density. -/
def gaussianDensityUpperBound : ENNReal :=
  ENNReal.ofReal ((2 * Real.pi)⁻¹)

theorem standardGaussianDensity_le_upper (y : ℝ × ℝ) :
    standardGaussianDensity y ≤ gaussianDensityUpperBound := by
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_of_le_one_right
  · exact (inv_pos.mpr (mul_pos (by norm_num) Real.pi_pos)).le
  · rw [Real.exp_le_one_iff]
    unfold radiusSquared
    nlinarith [sq_nonneg y.1, sq_nonneg y.2]

/-- Honest compact lower bound for the Gaussian-relative kernel, obtained by
dividing the Lebesgue lower bound by the global Gaussian-density upper bound. -/
def compactGaussianLowerBound (c Rx Ry : ℝ) : ENNReal :=
  compactLebesgueLowerBound c Rx Ry / gaussianDensityUpperBound

theorem compactGaussianLowerBound_pos {c Rx Ry : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) :
    0 < compactGaussianLowerBound c Rx Ry := by
  unfold compactGaussianLowerBound
  apply ENNReal.div_pos
  · exact ne_of_gt (compactLebesgueLowerBound_pos hc0 hc1)
  · exact ENNReal.ofReal_ne_top

theorem compactGaussianLowerBound_le {c Rx Ry : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1)
    {x y : ℝ × ℝ}
    (hx : radiusSquared x ≤ Rx) (hy : radiusSquared y ≤ Ry) :
    compactGaussianLowerBound c Rx Ry ≤ gaussianMehlerKernel c x y := by
  unfold compactGaussianLowerBound gaussianMehlerKernel
  exact ENNReal.div_le_div
    (compactLebesgueLowerBound_le hc0 hc1 hx hy)
    (standardGaussianDensity_le_upper y)

/-- The two normalizations agree after multiplying the Gaussian-relative
kernel by the Gaussian reference density. -/
theorem gaussian_normalization_identity {c : ℝ} (x y : ℝ × ℝ) :
    gaussianMehlerKernel c x y * standardGaussianDensity y =
      lebesgueMehlerKernel c x y := by
  unfold gaussianMehlerKernel
  exact ENNReal.div_mul_cancel
    (ne_of_gt (standardGaussianDensity_pos y))
    (standardGaussianDensity_ne_top y)

end

end VPSP.PlanarMehlerKernel

#print axioms VPSP.PlanarMehlerKernel.lebesgueMehlerKernel_measurable
#print axioms VPSP.PlanarMehlerKernel.compactLebesgueLowerBound_le
#print axioms VPSP.PlanarMehlerKernel.gaussianMehlerKernel_measurable
#print axioms VPSP.PlanarMehlerKernel.compactGaussianLowerBound_le
#print axioms VPSP.PlanarMehlerKernel.gaussian_normalization_identity
