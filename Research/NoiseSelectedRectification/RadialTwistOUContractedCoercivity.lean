import Research.NoiseSelectedRectification.PlanarEnergyNormBridge
import Research.NoiseSelectedRectification.RadialTwistOUContractedMap

/-!
# Global radial coercivity of the OU-contracted centre

The implemented `affineRadialTwist` is the rotation `R_{θ(x)} x`, not
`x + R_{θ(x)} x`.  Hence the proposed lower bound with coefficient
`a = (1-t)sqrt(1-c)` is false: the two summands can cancel when `a=t`.

The true Euclidean-energy identity gives the global lower coefficient
`|a-t|`.  Since the ambient Lean norm on `ℝ × ℝ` is the product max norm,
passing back from `radiusSquared` costs a factor two.  This file also records
the resulting likelihood-tail separation parent; no injectivity or controlled
inverse image is assumed.
-/

namespace VPSP.RadialTwistOUContractedCoercivity

open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistOUContractedMap
open VPSP.PlanarEnergyNormBridge

noncomputable section

def contractedIdentityCoefficient (c t : ℝ) : ℝ :=
  (1 - t) * ouRetainedScale c

/-- Exact Euclidean-energy formula for the contracted centre. -/
theorem radiusSquared_ouContractedInterpolation
    (κ c t : ℝ) (x : ℝ × ℝ) :
    radiusSquared (ouContractedInterpolation κ c t x) =
      (contractedIdentityCoefficient c t ^ 2 + t ^ 2 +
        2 * contractedIdentityCoefficient c t * t *
          Real.cos (affineProfile κ (radiusSquared x))) * radiusSquared x := by
  let θ := affineProfile κ (radiusSquared x)
  let a := contractedIdentityCoefficient c t
  unfold ouContractedInterpolation affineRadialTwist radialTwist rotate
  rw [smul_smul]
  change radiusSquared (a • x + t •
    (Real.cos θ * x.1 - Real.sin θ * x.2,
      Real.sin θ * x.1 + Real.cos θ * x.2)) = _
  calc
    radiusSquared (a • x + t •
        (Real.cos θ * x.1 - Real.sin θ * x.2,
          Real.sin θ * x.1 + Real.cos θ * x.2)) =
      (a ^ 2 + 2 * a * t * Real.cos θ +
        t ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2)) *
          radiusSquared x := by
      unfold radiusSquared
      dsimp
      ring
    _ = (a ^ 2 + t ^ 2 + 2 * a * t * Real.cos θ) *
          radiusSquared x := by
      rw [Real.sin_sq_add_cos_sq]
      ring
    _ = _ := by rfl

theorem contractedIdentityCoefficient_nonneg
    {c t : ℝ} (_hc : c ≤ 1) (_ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    0 ≤ contractedIdentityCoefficient c t := by
  unfold contractedIdentityCoefficient ouRetainedScale
  exact mul_nonneg (sub_nonneg.mpr ht₁) (Real.sqrt_nonneg _)

/-- True global coercivity in Euclidean energy.  It degenerates precisely
when the identity and rotated coefficients have equal magnitudes. -/
theorem sq_coercivity_le_radiusSquared
    {κ c t : ℝ} (hc : c ≤ 1) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (x : ℝ × ℝ) :
    (contractedIdentityCoefficient c t - t) ^ 2 * radiusSquared x ≤
      radiusSquared (ouContractedInterpolation κ c t x) := by
  let a := contractedIdentityCoefficient c t
  let θ := affineProfile κ (radiusSquared x)
  have ha : 0 ≤ a := contractedIdentityCoefficient_nonneg hc ht₀ ht₁
  have hcos : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hplus : 0 ≤ Real.cos θ + 1 := by linarith
  have hcross : 0 ≤ 2 * a * t * (Real.cos θ + 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha) ht₀) hplus
  have hcoefficient : (a - t) ^ 2 ≤
      a ^ 2 + t ^ 2 + 2 * a * t * Real.cos θ := by
    nlinarith
  rw [radiusSquared_ouContractedInterpolation]
  exact mul_le_mul_of_nonneg_right hcoefficient
    (by unfold radiusSquared; positivity)

/-- Product-max-norm form of the true global coercivity.  The factor two is
the explicit `radiusSquared`/product-norm conversion loss. -/
theorem abs_gap_mul_norm_le_two_norm
    {κ c t : ℝ} (hc : c ≤ 1) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (x : ℝ × ℝ) :
    |contractedIdentityCoefficient c t - t| * ‖x‖ ≤
      2 * ‖ouContractedInterpolation κ c t x‖ := by
  let q := |contractedIdentityCoefficient c t - t| * ‖x‖
  let y := ‖ouContractedInterpolation κ c t x‖
  have henergy := sq_coercivity_le_radiusSquared hc ht₀ ht₁ x (κ := κ)
  have hxbridge := productNormSq_le_radiusSquared x
  have hybridge := radiusSquared_le_two_productNormSq
    (ouContractedInterpolation κ c t x)
  have hq2 : q ^ 2 ≤ 2 * y ^ 2 := by
    calc
      q ^ 2 = (contractedIdentityCoefficient c t - t) ^ 2 * ‖x‖ ^ 2 := by
        dsimp [q]
        rw [mul_pow, sq_abs]
      _ ≤ (contractedIdentityCoefficient c t - t) ^ 2 *
          radiusSquared x := by
        exact mul_le_mul_of_nonneg_left hxbridge (sq_nonneg _)
      _ ≤ radiusSquared (ouContractedInterpolation κ c t x) := henergy
      _ ≤ 2 * y ^ 2 := by simpa [y] using hybridge
  have hq4 : q ^ 2 ≤ (2 * y) ^ 2 := by
    calc
      q ^ 2 ≤ 2 * y ^ 2 := hq2
      _ ≤ (2 * y) ^ 2 := by nlinarith [sq_nonneg y]
  exact (sq_le_sq₀
    (mul_nonneg (abs_nonneg _) (norm_nonneg _))
    (mul_nonneg (by norm_num) (norm_nonneg _))).mp hq4

/-- Equivalent lower bound with the product-norm coercivity coefficient
displayed on the left. -/
theorem half_abs_gap_mul_norm_le
    {κ c t : ℝ} (hc : c ≤ 1) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (x : ℝ × ℝ) :
    (|contractedIdentityCoefficient c t - t| / 2) * ‖x‖ ≤
      ‖ouContractedInterpolation κ c t x‖ := by
  have h := abs_gap_mul_norm_le_two_norm hc ht₀ ht₁ x (κ := κ)
  linarith

/-- The proposed sharp `a`-coercivity is false for the implemented map.
At this physical parameter point the identity and rotated terms cancel
exactly at a nonzero source point. -/
theorem explicit_physical_cancellation :
    ouContractedInterpolation (-Real.pi / 3) (3 / 4) (1 / 3)
        ((1, 0) : ℝ × ℝ) = 0 ∧
      0 < contractedIdentityCoefficient (3 / 4) (1 / 3) *
        ‖((1, 0) : ℝ × ℝ)‖ := by
  have hs : Real.sqrt (1 - (3 / 4 : ℝ)) = 1 / 2 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
    norm_num
  constructor
  · unfold ouContractedInterpolation ouRetainedScale affineRadialTwist
      radialTwist affineProfile radiusSquared rotate
    rw [hs]
    norm_num
  · unfold contractedIdentityCoefficient ouRetainedScale
    rw [hs]
    norm_num [Prod.norm_def]

/-- Coercivity yields the exact likelihood-tail separation parent.  It does
not assert a controlled inverse or a denominator comparison. -/
theorem coercivity_gap_sub_observation_norm_le_likelihood_distance
    {κ c t : ℝ} (hc : c ≤ 1) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (x z : ℝ × ℝ) :
    (|contractedIdentityCoefficient c t - t| / 2) * ‖x‖ - ‖z‖ ≤
      ‖z - ouContractedInterpolation κ c t x‖ := by
  have hcoercive := half_abs_gap_mul_norm_le hc ht₀ ht₁ x (κ := κ)
  have hreverse := norm_sub_norm_le
    (ouContractedInterpolation κ c t x) z
  rw [norm_sub_rev] at hreverse
  linarith

/-- Beyond the observation-dependent radius, the likelihood distance grows
linearly in the source norm.  This is the numerator-tail estimate that must
later be compared with a matching denominator lower bound. -/
theorem half_coercivity_tail_separation
    {κ c t : ℝ} (hc : c ≤ 1) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (x z : ℝ × ℝ)
    (htail : 2 * ‖z‖ ≤
      (|contractedIdentityCoefficient c t - t| / 2) * ‖x‖) :
    (|contractedIdentityCoefficient c t - t| / 4) * ‖x‖ ≤
      ‖z - ouContractedInterpolation κ c t x‖ := by
  have hbase := coercivity_gap_sub_observation_norm_le_likelihood_distance
    hc ht₀ ht₁ x z (κ := κ)
  linarith

end

end VPSP.RadialTwistOUContractedCoercivity

#print axioms VPSP.RadialTwistOUContractedCoercivity.radiusSquared_ouContractedInterpolation
#print axioms VPSP.RadialTwistOUContractedCoercivity.explicit_physical_cancellation
#print axioms VPSP.RadialTwistOUContractedCoercivity.half_coercivity_tail_separation
