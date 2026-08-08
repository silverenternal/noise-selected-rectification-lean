import Research.NoiseSelectedRectification.RadialTwistPosteriorNumeratorSpatialModulus
import Research.NoiseSelectedRectification.RadialTwistOUContractedInjectivity

/-!
# Full posterior numerator on a compact preterminal cylinder

The fixed-parameter numerator estimates contain inverse powers of the
posterior variance and the terminal gap.  On
`c ∈ [c₀,c₁]`, `t ∈ [0,T]`, with `0 < c₀` and `T < 1`, both quantities have
explicit positive floors.  This file substitutes those floors into the
actual full-source numerator bounds, without asserting a posterior quotient
or a characteristic theorem.
-/

namespace VPSP.RadialTwistPosteriorNumeratorCompactCylinder

open Set MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.GaussianRadialTwistProbability
open VPSP.GaussianRadialTwistFlow
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedInjectivity
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPositiveNoiseNumerator
open VPSP.PosteriorWeightedSeparationGate
open VPSP.RadialTwistPosteriorNumeratorSpatialModulus

noncomputable section

/-- Positive variance floor on the compact cylinder. -/
def compactPosteriorVarianceFloor (c0 T : ℝ) : ℝ :=
  (1 - T) ^ 2 * c0

/-- Uniform growth bound for the contracted source centre on `t ∈ [0,T]`. -/
def compactContractedGrowth (T : ℝ) : ℝ := 1 + T

/-- First/second Gaussian moment expression with compact-cylinder growth. -/
def compactNumeratorSpatialGaussianMoment (T R : ℝ) : ℝ :=
  2 * compactContractedGrowth T * standardGaussianProductNormSecondMoment +
    R * (2 + compactContractedGrowth T) *
      standardGaussianProductNormFirstMoment + R ^ 2

/-- Explicit uniform Lipschitz constant for the full numerator. -/
def compactNumeratorLipschitzConstant (c0 T R : ℝ) : ℝ :=
  (2 * Real.pi * compactPosteriorVarianceFloor c0 T)⁻¹ *
    (1 - T)⁻¹ *
      ((2 / compactPosteriorVarianceFloor c0 T) *
        compactNumeratorSpatialGaussianMoment T R + 1)

/-- Explicit uniform size constant for the full numerator. -/
def compactNumeratorNormConstant (c0 T R : ℝ) : ℝ :=
  (2 * Real.pi * compactPosteriorVarianceFloor c0 T)⁻¹ *
    (1 - T)⁻¹ * (2 * standardGaussianProductNormFirstMoment + R)

theorem compactPosteriorVarianceFloor_pos
    {c0 T : ℝ} (hc0 : 0 < c0) (hT : T < 1) :
    0 < compactPosteriorVarianceFloor c0 T := by
  unfold compactPosteriorVarianceFloor
  exact mul_pos (sq_pos_of_pos (sub_pos.mpr hT)) hc0

/-- The actual posterior variance is uniformly separated from zero. -/
theorem compactPosteriorVarianceFloor_le
    {c0 c T t : ℝ} (hc0 : 0 ≤ c0) (hc0c : c0 ≤ c)
    (htT : t ≤ T) (hT : T < 1) :
    compactPosteriorVarianceFloor c0 T ≤ ouPosteriorVariance c t := by
  have hgap0 : 0 ≤ 1 - T := (sub_pos.mpr hT).le
  have hgap : 1 - T ≤ 1 - t := by linarith
  have hsquare : (1 - T) ^ 2 ≤ (1 - t) ^ 2 := by
    nlinarith
  have hc : 0 ≤ c := hc0.trans hc0c
  unfold compactPosteriorVarianceFloor ouPosteriorVariance
  exact mul_le_mul hsquare hc0c hc0 (sq_nonneg _)

/-- The contracted-centre growth coefficient is uniform on the physical
compact cylinder.  The upper noise endpoint is used to keep the retained
scale in `[0,1]`. -/
theorem contractedInterpolationGrowth_le_compact
    {c c1 T t : ℝ} (hc0 : 0 ≤ c) (hcc1 : c ≤ c1) (hc1 : c1 ≤ 1)
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hT : T < 1) :
    contractedInterpolationGrowth c t ≤ compactContractedGrowth T := by
  have hc_le_one : c ≤ 1 := hcc1.trans hc1
  have hs := ouRetainedScale_mem_Icc hc0 hc_le_one
  have ht1 : t < 1 := htT.trans_lt hT
  rw [contractedInterpolationGrowth, compactContractedGrowth,
    abs_of_nonneg hs.1, abs_of_nonneg ht0, abs_of_nonneg (by linarith : 0 ≤ 1 - t)]
  calc
    (1 - t) * ouRetainedScale c + 2 * t ≤ (1 - t) * 1 + 2 * t := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hs.2 (by linarith)) le_rfl
    _ = 1 + t := by ring
    _ ≤ 1 + T := by linarith

theorem numeratorSpatialGaussianMoment_le_compact
    {c c1 T t R : ℝ} (hc0 : 0 ≤ c) (hcc1 : c ≤ c1) (hc1 : c1 ≤ 1)
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hT : T < 1) (hR : 0 ≤ R) :
    numeratorSpatialGaussianMoment c t R ≤
      compactNumeratorSpatialGaussianMoment T R := by
  have hgrowth := contractedInterpolationGrowth_le_compact
    hc0 hcc1 hc1 ht0 htT hT
  have hm1 := standardGaussianProductNormFirstMoment_nonneg
  have hm2 := standardGaussianProductNormSecondMoment_nonneg
  unfold numeratorSpatialGaussianMoment compactNumeratorSpatialGaussianMoment
  exact add_le_add
    (add_le_add
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hgrowth (by norm_num)) hm2)
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hgrowth) hR) hm1))
    le_rfl

/-- Uniform bound for the inverse terminal gap. -/
theorem abs_inv_one_sub_le_compact
    {T t : ℝ} (htT : t ≤ T) (hT : T < 1) :
    |(1 - t)⁻¹| ≤ (1 - T)⁻¹ := by
  have hTgap : 0 < 1 - T := sub_pos.mpr hT
  have htgap : 0 < 1 - t := by linarith
  rw [abs_of_pos (inv_pos.mpr htgap)]
  exact inv_anti₀ hTgap (by linarith)

/-- Uniform inverse-variance comparison. -/
theorem inv_posteriorVariance_le_compact
    {c0 c T t : ℝ} (hc0 : 0 < c0) (hc0c : c0 ≤ c)
    (htT : t ≤ T) (hT : T < 1) :
    (ouPosteriorVariance c t)⁻¹ ≤
      (compactPosteriorVarianceFloor c0 T)⁻¹ := by
  exact inv_anti₀ (compactPosteriorVarianceFloor_pos hc0 hT)
    (compactPosteriorVarianceFloor_le hc0.le hc0c htT hT)

/-- Fixed-parameter size estimate for the full numerator, before compact
uniformization. -/
theorem norm_posteriorNumerator_le
    {κ c t R : ℝ} (hc : 0 < c) (ht : t < 1)
    {z : ℝ × ℝ} (hz : ‖z‖ ≤ R) :
    ‖posteriorNumerator κ c t z‖ ≤
      ((2 * Real.pi * ouPosteriorVariance c t)⁻¹ * |(1 - t)⁻¹|) *
        (2 * standardGaussianProductNormFirstMoment + R) := by
  let A := (2 * Real.pi * ouPosteriorVariance c t)⁻¹ * |(1 - t)⁻¹|
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg
      (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos)
        (ouPosteriorVariance_pos hc ht))).le (abs_nonneg _)
  have hmajorant : Integrable (fun x : ℝ × ℝ => A * (2 * ‖x‖ + R))
      standardGaussianMeasure :=
    ((standardGaussianProductNormFirstMoment_integrable.const_mul 2).add
      (integrable_const R)).const_mul A
  unfold posteriorNumerator
  calc
    ‖∫ x, posteriorNumeratorIntegrand κ c t z x ∂standardGaussianMeasure‖ ≤
        ∫ x, A * (2 * ‖x‖ + R) ∂standardGaussianMeasure := by
      apply norm_integral_le_of_norm_le hmajorant
      exact Filter.Eventually.of_forall fun x =>
        (posteriorNumeratorIntegrand_norm_le hc ht z x).trans <|
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hz) hA
    _ = A * (2 * standardGaussianProductNormFirstMoment + R) := by
      rw [integral_const_mul, integral_add]
      · rw [integral_const_mul, integral_const]
        simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
        unfold standardGaussianProductNormFirstMoment
        rfl
      · exact standardGaussianProductNormFirstMoment_integrable.const_mul 2
      · exact integrable_const R
    _ = _ := by rfl

/-- Full numerator is uniformly spatially Lipschitz on the compact cylinder. -/
theorem norm_posteriorNumerator_sub_le_compactCylinder
    {κ c0 c c1 T t R : ℝ}
    (hc0 : 0 < c0) (hc : c0 ≤ c) (hcc1 : c ≤ c1) (hc1 : c1 ≤ 1)
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hT : T < 1)
    {z w : ℝ × ℝ} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    ‖posteriorNumerator κ c t z - posteriorNumerator κ c t w‖ ≤
      compactNumeratorLipschitzConstant c0 T R * ‖z - w‖ := by
  have hcpos : 0 < c := hc0.trans_le hc
  have ht1 : t < 1 := htT.trans_lt hT
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  have hlocal := norm_posteriorNumerator_sub_le hcpos ht1 hz hw (κ := κ)
  have hvfloor := compactPosteriorVarianceFloor_pos hc0 hT
  have hv := ouPosteriorVariance_pos hcpos ht1
  have hinv := inv_posteriorVariance_le_compact hc0 hc htT hT
  have hpre : (2 * Real.pi * ouPosteriorVariance c t)⁻¹ ≤
      (2 * Real.pi * compactPosteriorVarianceFloor c0 T)⁻¹ := by
    apply inv_anti₀
    · positivity
    · exact mul_le_mul_of_nonneg_left
        (compactPosteriorVarianceFloor_le hc0.le hc htT hT)
        (mul_nonneg (by norm_num) Real.pi_pos.le)
  have hgap := abs_inv_one_sub_le_compact htT hT
  have hmoment := numeratorSpatialGaussianMoment_le_compact
    hcpos.le hcc1 hc1 ht0 htT hT hR
  have hB : 2 / ouPosteriorVariance c t ≤
      2 / compactPosteriorVarianceFloor c0 T := by
    simpa [div_eq_mul_inv] using
      mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 2)
  have hmoment0 : 0 ≤ numeratorSpatialGaussianMoment c t R := by
    unfold numeratorSpatialGaussianMoment
    have hm1 := standardGaussianProductNormFirstMoment_nonneg
    have hm2 := standardGaussianProductNormSecondMoment_nonneg
    have hg := contractedInterpolationGrowth_nonneg c t
    positivity
  have hcompactMoment0 : 0 ≤ compactNumeratorSpatialGaussianMoment T R := by
    unfold compactNumeratorSpatialGaussianMoment compactContractedGrowth
    have hT0 : 0 ≤ T := ht0.trans htT
    have hm1 := standardGaussianProductNormFirstMoment_nonneg
    have hm2 := standardGaussianProductNormSecondMoment_nonneg
    positivity
  have hinner :
      (2 / ouPosteriorVariance c t) * numeratorSpatialGaussianMoment c t R + 1 ≤
        (2 / compactPosteriorVarianceFloor c0 T) *
          compactNumeratorSpatialGaussianMoment T R + 1 := by
    exact add_le_add
      (mul_le_mul hB hmoment hmoment0
        (by positivity : 0 ≤ 2 / compactPosteriorVarianceFloor c0 T)) le_rfl
  have hprefactor :
      (2 * Real.pi * ouPosteriorVariance c t)⁻¹ * |(1 - t)⁻¹| ≤
        (2 * Real.pi * compactPosteriorVarianceFloor c0 T)⁻¹ * (1 - T)⁻¹ := by
    exact mul_le_mul hpre hgap (abs_nonneg _)
      (by positivity : 0 ≤ (2 * Real.pi * compactPosteriorVarianceFloor c0 T)⁻¹)
  unfold compactNumeratorLipschitzConstant
  exact hlocal.trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul hprefactor hinner
      (add_nonneg (mul_nonneg (by positivity) hmoment0) (by norm_num))
      (mul_nonneg (by positivity) (by positivity))) (norm_nonneg _)

/-- Full numerator has a uniform size bound on the same cylinder. -/
theorem norm_posteriorNumerator_le_compactCylinder
    {κ c0 c c1 T t R : ℝ}
    (hc0 : 0 < c0) (hc : c0 ≤ c) (_hcc1 : c ≤ c1) (_hc1 : c1 ≤ 1)
    (_ht0 : 0 ≤ t) (htT : t ≤ T) (hT : T < 1)
    {z : ℝ × ℝ} (hz : ‖z‖ ≤ R) :
    ‖posteriorNumerator κ c t z‖ ≤ compactNumeratorNormConstant c0 T R := by
  have hcpos : 0 < c := hc0.trans_le hc
  have ht1 : t < 1 := htT.trans_lt hT
  have hlocal := norm_posteriorNumerator_le hcpos ht1 hz (κ := κ)
  have hpre : (2 * Real.pi * ouPosteriorVariance c t)⁻¹ ≤
      (2 * Real.pi * compactPosteriorVarianceFloor c0 T)⁻¹ := by
    apply inv_anti₀
    · exact mul_pos (mul_pos (by norm_num) Real.pi_pos)
        (compactPosteriorVarianceFloor_pos hc0 hT)
    · exact mul_le_mul_of_nonneg_left
        (compactPosteriorVarianceFloor_le hc0.le hc htT hT)
        (mul_nonneg (by norm_num) Real.pi_pos.le)
  have hgap := abs_inv_one_sub_le_compact htT hT
  have hfactor0 : 0 ≤ 2 * standardGaussianProductNormFirstMoment + R := by
    have hR : 0 ≤ R := (norm_nonneg z).trans hz
    have hm1 := standardGaussianProductNormFirstMoment_nonneg
    positivity
  unfold compactNumeratorNormConstant
  exact hlocal.trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul hpre hgap (abs_nonneg _)
      (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos)
        (compactPosteriorVarianceFloor_pos hc0 hT))).le)
    hfactor0

/-- Branch-explicit form of the uniform spatial estimate. -/
theorem norm_core_add_outside_numerator_increment_le_compactCylinder
    {κ α c0 c c1 T t R : ℝ}
    (hc0 : 0 < c0) (hc : c0 ≤ c) (hcc1 : c ≤ c1) (hc1 : c1 ≤ 1)
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hT : T < 1)
    {z w : ℝ × ℝ} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    ‖(corePosteriorNumerator κ α c t z - corePosteriorNumerator κ α c t w) +
        (outsidePosteriorNumerator κ α c t z -
          outsidePosteriorNumerator κ α c t w)‖ ≤
      compactNumeratorLipschitzConstant c0 T R * ‖z - w‖ := by
  have hfull := norm_posteriorNumerator_sub_le_compactCylinder
    (κ := κ) hc0 hc hcc1 hc1 ht0 htT hT hz hw
  have hzsplit := posteriorNumerator_decomposition
    (κ := κ) (α := α) (hc0.trans_le hc) (htT.trans_lt hT) z
  have hwsplit := posteriorNumerator_decomposition
    (κ := κ) (α := α) (hc0.trans_le hc) (htT.trans_lt hT) w
  rw [hzsplit, hwsplit] at hfull
  convert hfull using 1
  abel_nf

/-- Branch-explicit form of the uniform numerator size estimate. -/
theorem norm_core_add_outside_numerator_le_compactCylinder
    {κ α c0 c c1 T t R : ℝ}
    (hc0 : 0 < c0) (hc : c0 ≤ c) (hcc1 : c ≤ c1) (hc1 : c1 ≤ 1)
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hT : T < 1)
    {z : ℝ × ℝ} (hz : ‖z‖ ≤ R) :
    ‖corePosteriorNumerator κ α c t z +
        outsidePosteriorNumerator κ α c t z‖ ≤
      compactNumeratorNormConstant c0 T R := by
  have hfull := norm_posteriorNumerator_le_compactCylinder
    (κ := κ) hc0 hc hcc1 hc1 ht0 htT hT hz
  have hzsplit := posteriorNumerator_decomposition
    (κ := κ) (α := α) (hc0.trans_le hc) (htT.trans_lt hT) z
  rwa [hzsplit] at hfull

end

end VPSP.RadialTwistPosteriorNumeratorCompactCylinder

#print axioms VPSP.RadialTwistPosteriorNumeratorCompactCylinder.compactPosteriorVarianceFloor_le
#print axioms VPSP.RadialTwistPosteriorNumeratorCompactCylinder.norm_posteriorNumerator_sub_le_compactCylinder
#print axioms VPSP.RadialTwistPosteriorNumeratorCompactCylinder.norm_posteriorNumerator_le_compactCylinder
#print axioms VPSP.RadialTwistPosteriorNumeratorCompactCylinder.norm_core_add_outside_numerator_increment_le_compactCylinder
#print axioms VPSP.RadialTwistPosteriorNumeratorCompactCylinder.norm_core_add_outside_numerator_le_compactCylinder
