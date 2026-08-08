import Research.NoiseSelectedRectification.RadialTwistPosteriorDenominatorSpatialModulus

/-!
# Uniform denominator regularity on a compact parameter cylinder

The pointwise denominator modulus contains two inverse powers of the
posterior variance.  This file makes the compact-cylinder variance floor
explicit and derives a single observation-variable Lipschitz constant for

`c ∈ [c₀,c₁]`, `t ∈ [0,T]`, and `z` in a closed ball,

under `0 < c₀` and `T < 1`.  The upper endpoint `c₁` belongs to the
geometric cylinder but is not needed for the spatial estimate: the worst
inverse-variance constant occurs at the lower noise endpoint.

No joint parameter continuity or uniform positive floor is asserted here;
those require a separate parameter-dependent dominated-convergence theorem.
-/

namespace VPSP.RadialTwistPosteriorDenominatorCompactCylinder

open Set Metric
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus

noncomputable section

/-- Uniform positive variance floor on the compact time/noise rectangle. -/
def compactPosteriorVarianceFloor (c₀ T : ℝ) : ℝ :=
  (1 - T) ^ 2 * c₀

theorem compactPosteriorVarianceFloor_pos
    {c₀ T : ℝ} (hc₀ : 0 < c₀) (hT : T < 1) :
    0 < compactPosteriorVarianceFloor c₀ T := by
  unfold compactPosteriorVarianceFloor
  exact mul_pos (sq_pos_of_pos (sub_pos.mpr hT)) hc₀

/-- The actual posterior variance is bounded below by the compact-cylinder
floor.  This is the step that prevents the inverse-variance factors from
silently diverging inside the cylinder. -/
theorem compactPosteriorVarianceFloor_le
    {c₀ c t T : ℝ} (hc₀ : 0 < c₀) (hc : c₀ ≤ c)
    (_ht₀ : 0 ≤ t) (htT : t ≤ T) (hT : T < 1) :
    compactPosteriorVarianceFloor c₀ T ≤ ouPosteriorVariance c t := by
  have hleft : 0 ≤ 1 - T := (sub_pos.mpr hT).le
  have hright : 0 ≤ 1 - t := by linarith
  have hscale : (1 - T) ^ 2 ≤ (1 - t) ^ 2 := by
    nlinarith
  unfold compactPosteriorVarianceFloor ouPosteriorVariance
  exact mul_le_mul hscale hc hc₀.le (sq_nonneg _)

/-- A convenient explicit upper variance bound.  It is not needed for the
inverse-variance Lipschitz estimate, but records the other side of the
compact parameter rectangle. -/
theorem ouPosteriorVariance_le_noiseUpper
    {c c₁ t : ℝ} (hc₁ : c ≤ c₁) (hc : 0 ≤ c)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ouPosteriorVariance c t ≤ c₁ := by
  have hscale0 : 0 ≤ 1 - t := by linarith
  have hscale1 : 1 - t ≤ 1 := by linarith
  have hsquare : (1 - t) ^ 2 ≤ 1 := by nlinarith
  unfold ouPosteriorVariance
  calc
    (1 - t) ^ 2 * c ≤ 1 * c :=
      mul_le_mul_of_nonneg_right hsquare hc
    _ ≤ c₁ := by simpa using hc₁

/-- Uniform observation-variable Lipschitz constant on the compact cylinder.
The time-growth factor sharpens from the generic
`|1-t| + 2|t|` to `1 + T` on `0 ≤ t ≤ T < 1`. -/
def compactDenominatorSpatialConstant (c₀ T R : ℝ) : ℝ :=
  (2 * Real.pi * compactPosteriorVarianceFloor c₀ T)⁻¹ *
    (2 / compactPosteriorVarianceFloor c₀ T) *
    (R + (1 + T) * standardGaussianProductNormFirstMoment)

theorem posteriorDenominatorSpatialConstant_le_compact
    {c₀ c t T R : ℝ} (hc₀ : 0 < c₀) (hc : c₀ ≤ c)
    (ht₀ : 0 ≤ t) (htT : t ≤ T) (hT : T < 1)
    (hR : 0 ≤ R) :
    posteriorDenominatorSpatialConstant c t R ≤
      compactDenominatorSpatialConstant c₀ T R := by
  let v₀ := compactPosteriorVarianceFloor c₀ T
  let v := ouPosteriorVariance c t
  let A₀ := (2 * Real.pi * v₀)⁻¹ * (2 / v₀)
  let A := (2 * Real.pi * v)⁻¹ * (2 / v)
  let M := standardGaussianProductNormFirstMoment
  have hv₀ : 0 < v₀ := compactPosteriorVarianceFloor_pos hc₀ hT
  have hv : 0 < v := ouPosteriorVariance_pos (hc₀.trans_le hc) (htT.trans_lt hT)
  have hvorder : v₀ ≤ v :=
    compactPosteriorVarianceFloor_le hc₀ hc ht₀ htT hT
  have hnormalizerOrder : (2 * Real.pi * v)⁻¹ ≤
      (2 * Real.pi * v₀)⁻¹ := by
    rw [inv_le_inv₀
      (mul_pos (mul_pos (by norm_num) Real.pi_pos) hv)
      (mul_pos (mul_pos (by norm_num) Real.pi_pos) hv₀)]
    exact mul_le_mul_of_nonneg_left hvorder
      (mul_nonneg (by norm_num) Real.pi_pos.le)
  have hinverseOrder : 2 / v ≤ 2 / v₀ := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      ((inv_le_inv₀ hv hv₀).2 hvorder) (by norm_num)
  have hA : A ≤ A₀ := by
    dsimp [A, A₀]
    exact mul_le_mul hnormalizerOrder hinverseOrder
      (div_nonneg (by norm_num) hv.le)
      (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) hv₀)).le
  have hA0 : 0 ≤ A₀ := by
    dsimp [A₀]
    exact mul_nonneg
      (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) hv₀)).le
      (div_nonneg (by norm_num) hv₀.le)
  have hM : 0 ≤ M := standardGaussianProductNormFirstMoment_nonneg
  have hTabs : |1 - t| + 2 * |t| ≤ 1 + T := by
    rw [abs_of_nonneg (by linarith : 0 ≤ 1 - t), abs_of_nonneg ht₀]
    linarith
  have hmoment : R + (|1 - t| + 2 * |t|) * M ≤
      R + (1 + T) * M := by
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hTabs hM)
  have hcurrentMoment : 0 ≤ R + (|1 - t| + 2 * |t|) * M :=
    add_nonneg hR (mul_nonneg
      (add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _))) hM)
  unfold posteriorDenominatorSpatialConstant compactDenominatorSpatialConstant
  change A * (R + (|1 - t| + 2 * |t|) * M) ≤
    A₀ * (R + (1 + T) * M)
  exact mul_le_mul hA hmoment
    hcurrentMoment hA0

/-- Uniform `z`-Lipschitz control for the true full denominator on the whole
compact parameter cylinder.  The interval upper endpoint `c₁` is retained
in the hypotheses to state membership in the intended cylinder, while the
constant correctly depends only on its lower endpoint `c₀`. -/
theorem abs_posteriorDenominatorReal_sub_le_compactCylinder
    {c₀ c₁ T R κ c t : ℝ}
    (hc₀ : 0 < c₀) (hT : T < 1)
    (hc : c ∈ Set.Icc c₀ c₁) (ht : t ∈ Set.Icc 0 T)
    {z w : ℝ × ℝ}
    (hz : z ∈ Metric.closedBall 0 R)
    (hw : w ∈ Metric.closedBall 0 R) :
    |posteriorDenominatorReal κ c t z -
        posteriorDenominatorReal κ c t w| ≤
      compactDenominatorSpatialConstant c₀ T R * ‖z - w‖ := by
  have hcpos : 0 < c := hc₀.trans_le hc.1
  have htone : t < 1 := ht.2.trans_lt hT
  have hznorm : ‖z‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hwnorm : ‖w‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hw
  have hR : 0 ≤ R := le_trans (norm_nonneg z) hznorm
  have hlocal := abs_posteriorDenominatorReal_sub_le
    hcpos htone hznorm hwnorm (κ := κ)
  exact hlocal.trans (mul_le_mul_of_nonneg_right
    (posteriorDenominatorSpatialConstant_le_compact
      hc₀ hc.1 ht.1 ht.2 hT hR) (norm_nonneg _))

end

end VPSP.RadialTwistPosteriorDenominatorCompactCylinder

#print axioms VPSP.RadialTwistPosteriorDenominatorCompactCylinder.compactPosteriorVarianceFloor_le
#print axioms VPSP.RadialTwistPosteriorDenominatorCompactCylinder.abs_posteriorDenominatorReal_sub_le_compactCylinder
