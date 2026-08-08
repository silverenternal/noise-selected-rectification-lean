import Research.NoiseSelectedRectification.RadialTwistCoreJacobian

/-!
# The OU-contracted interpolation map

The zero-noise straight interpolation and the positive-noise posterior use
different deterministic centre maps.  This file makes that distinction part
of the formal interface.  For source refresh

`U_c = sqrt (1-c) X + sqrt c W`

the interpolation observation is a Gaussian perturbation of

`G_{c,t}(x) = (1-t) sqrt (1-c) x + t T(x)`,

not of the zero-noise map `F_t(x) = (1-t)x+tT(x)` unless `c=0`.

Only exact algebra and the positive posterior variance are proved here.  No
injectivity, density quotient, or endpoint-uniform estimate for `G_{c,t}` is
inferred from the corresponding theorem for `F_t`.
-/

namespace VPSP.RadialTwistOUContractedMap

open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistCoreJacobian

noncomputable section

/-- The OU-retained fraction of the original source coordinate. -/
def ouRetainedScale (c : ℝ) : ℝ := Real.sqrt (1 - c)

/-- Source refresh by an independent standard-Gaussian coordinate. -/
def ouRefreshedSource (c : ℝ) (x w : ℝ × ℝ) : ℝ × ℝ :=
  ouRetainedScale c • x + Real.sqrt c • w

/-- Deterministic centre of the positive-noise interpolation posterior. -/
def ouContractedInterpolation (κ c t : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (1 - t) • (ouRetainedScale c • x) + t • affineRadialTwist κ x

/-- Full interpolation observation before conditioning. -/
def ouInterpolationObservation (κ c t : ℝ) (x w : ℝ × ℝ) : ℝ × ℝ :=
  (1 - t) • ouRefreshedSource c x w + t • affineRadialTwist κ x

/-- Scalar standard deviation of the independent posterior noise. -/
def ouPosteriorNoiseScale (c t : ℝ) : ℝ := (1 - t) * Real.sqrt c

/-- Lebesgue-Gaussian variance in the conditional observation kernel. -/
def ouPosteriorVariance (c t : ℝ) : ℝ := (1 - t) ^ 2 * c

@[simp] theorem ouRetainedScale_zero : ouRetainedScale 0 = 1 := by
  simp [ouRetainedScale]

/-- At zero OU noise the contracted centre is exactly the already studied
straight interpolation. -/
@[simp] theorem ouContractedInterpolation_zero (κ t : ℝ) :
    ouContractedInterpolation κ 0 t = straightInterpolation κ t := by
  funext x
  simp [ouContractedInterpolation, straightInterpolation]

/-- At the terminal interpolation time the centre is the target map,
independently of the OU noise level. -/
@[simp] theorem ouContractedInterpolation_one (κ c : ℝ) (x : ℝ × ℝ) :
    ouContractedInterpolation κ c 1 x = affineRadialTwist κ x := by
  simp [ouContractedInterpolation]

/-- Exact deterministic mismatch between the positive-noise centre and the
zero-noise centre.  This term must be estimated before reusing core inverse
or Jacobian results at positive noise. -/
theorem ouContractedInterpolation_sub_straightInterpolation
    (κ c t : ℝ) (x : ℝ × ℝ) :
    ouContractedInterpolation κ c t x - straightInterpolation κ t x =
      ((1 - t) * (ouRetainedScale c - 1)) • x := by
  ext <;>
    simp [ouContractedInterpolation, straightInterpolation, smul_eq_mul] <;>
    ring

/-- The random interpolation observation is exactly its contracted centre
plus independent Gaussian noise with the displayed scale. -/
theorem ouInterpolationObservation_eq_center_add_noise
    (κ c t : ℝ) (x w : ℝ × ℝ) :
    ouInterpolationObservation κ c t x w =
      ouContractedInterpolation κ c t x + ouPosteriorNoiseScale c t • w := by
  ext <;>
    simp [ouInterpolationObservation, ouRefreshedSource,
      ouContractedInterpolation, ouPosteriorNoiseScale, smul_eq_mul] <;>
    ring

/-- The square of the posterior noise scale equals the named variance when
`c` is in the physical nonnegative range. -/
theorem sq_ouPosteriorNoiseScale {c t : ℝ} (hc : 0 ≤ c) :
    ouPosteriorNoiseScale c t ^ 2 = ouPosteriorVariance c t := by
  unfold ouPosteriorNoiseScale ouPosteriorVariance
  rw [mul_pow, Real.sq_sqrt hc]

/-- Away from `t=1`, every positive OU noise level gives a genuinely positive
Lebesgue-Gaussian kernel variance. -/
theorem ouPosteriorVariance_pos {c t : ℝ} (hc : 0 < c) (ht : t < 1) :
    0 < ouPosteriorVariance c t := by
  unfold ouPosteriorVariance
  exact mul_pos (sq_pos_of_pos (sub_pos.mpr ht)) hc

/-- Once `(x,z)` are fixed, the interpolation identity eliminates the refreshed
source from the rectification displacement.  This is the algebra behind the
posterior numerator `(T(x)-z)/(1-t)`; it is valid only away from `t=1`. -/
theorem conditional_displacement_eq_inv_smul
    {t : ℝ} (ht : t ≠ 1) {u y z : ℝ × ℝ}
    (hz : z = (1 - t) • u + t • y) :
    y - u = (1 - t)⁻¹ • (y - z) := by
  have hone : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
  ext
  · have hz1 := congrArg Prod.fst hz
    simp [smul_eq_mul] at hz1 ⊢
    field_simp
    linarith
  · have hz2 := congrArg Prod.snd hz
    simp [smul_eq_mul] at hz2 ⊢
    field_simp
    linarith

end

end VPSP.RadialTwistOUContractedMap

#print axioms VPSP.RadialTwistOUContractedMap.ouContractedInterpolation_zero
#print axioms VPSP.RadialTwistOUContractedMap.ouContractedInterpolation_sub_straightInterpolation
#print axioms VPSP.RadialTwistOUContractedMap.ouInterpolationObservation_eq_center_add_noise
#print axioms VPSP.RadialTwistOUContractedMap.ouPosteriorVariance_pos
#print axioms VPSP.RadialTwistOUContractedMap.conditional_displacement_eq_inv_smul
