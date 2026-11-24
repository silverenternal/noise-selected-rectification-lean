import Research.NoiseSelectedRectification.RadialTwistOUContractedMap

/-!
# Preterminal refresh-limit atom

For fixed `t < 1`, the deterministic OU contraction moves a zero-noise
interpolation branch by order `c`, whereas the posterior standard deviation is
order `sqrt c`.  This file proves the exact standardized squared displacement
and its `c -> 0+` limit.  It does not assert a posterior quotient limit: at a
multibranch or caustic value every branch must still be retained.
-/

namespace VPSP.RadialTwistPreterminalRefreshLimitAtom

open Filter Topology
open scoped Topology
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistCoreJacobian
open VPSP.RadialTwistOUContractedMap

noncomputable section

private theorem radiusSquared_smul (a : ℝ) (x : ℝ × ℝ) :
    radiusSquared (a • x) = a ^ 2 * radiusSquared x := by
  change (a * x.1) ^ 2 + (a * x.2) ^ 2 =
    a ^ 2 * (x.1 ^ 2 + x.2 ^ 2)
  ring

/-- The exact squared displacement between the positive-refresh contracted
centre and the zero-refresh straight-interpolation centre. -/
theorem radiusSquared_contracted_sub_straight
    (κ c t : ℝ) (x : ℝ × ℝ) :
    radiusSquared
        (ouContractedInterpolation κ c t x - straightInterpolation κ t x) =
      ((1 - t) * (ouRetainedScale c - 1)) ^ 2 * radiusSquared x := by
  rw [ouContractedInterpolation_sub_straightInterpolation]
  exact radiusSquared_smul _ _

/-- After normalization by twice the posterior variance, the contracted-centre
penalty is independent of the fixed preterminal time.  Its exact value is
order `c`; hence the contraction does not suppress any fixed zero-noise branch
on the posterior `sqrt c` scale. -/
theorem standardized_contracted_shift_eq
    {c t : ℝ} (hc : 0 < c) (hc1 : c < 1) (ht : t ≠ 1)
    (κ : ℝ) (x : ℝ × ℝ) :
    radiusSquared
        (ouContractedInterpolation κ c t x - straightInterpolation κ t x) /
          (2 * ouPosteriorVariance c t) =
      c * radiusSquared x /
        (2 * (1 + Real.sqrt (1 - c)) ^ 2) := by
  rw [radiusSquared_contracted_sub_straight]
  have hc0 : c ≠ 0 := ne_of_gt hc
  have ht0 : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
  have hsqrtSq : (Real.sqrt (1 - c)) ^ 2 = 1 - c := by
    rw [Real.sq_sqrt]
    linarith
  have hrationalize :
      (Real.sqrt (1 - c) - 1) * (1 + Real.sqrt (1 - c)) = -c := by
    calc
      (Real.sqrt (1 - c) - 1) * (1 + Real.sqrt (1 - c)) =
          (Real.sqrt (1 - c)) ^ 2 - 1 := by ring
      _ = -c := by rw [hsqrtSq]; ring
  have hrationalizeSq :
      (Real.sqrt (1 - c) - 1) ^ 2 *
          (1 + Real.sqrt (1 - c)) ^ 2 = c ^ 2 := by
    calc
      (Real.sqrt (1 - c) - 1) ^ 2 *
          (1 + Real.sqrt (1 - c)) ^ 2 =
          ((Real.sqrt (1 - c) - 1) *
            (1 + Real.sqrt (1 - c))) ^ 2 := by ring
      _ = (-c) ^ 2 := by rw [hrationalize]
      _ = c ^ 2 := by ring
  unfold ouRetainedScale ouPosteriorVariance
  field_simp [hc0, ht0]
  calc
    (Real.sqrt (1 - c) - 1) ^ 2 * radiusSquared x *
        (1 + Real.sqrt (1 - c)) ^ 2 =
        ((Real.sqrt (1 - c) - 1) ^ 2 *
          (1 + Real.sqrt (1 - c)) ^ 2) * radiusSquared x := by ring
    _ = c ^ 2 * radiusSquared x := by rw [hrationalizeSq]

/-- The standardized squared contracted-centre penalty tends to zero for
every fixed source point as the refresh variance vanishes from above. -/
theorem standardized_contracted_shift_tendsto_zero
    (κ t : ℝ) (ht : t ≠ 1) (x : ℝ × ℝ) :
    Tendsto
      (fun c : ℝ =>
        radiusSquared
            (ouContractedInterpolation κ c t x -
              straightInterpolation κ t x) /
          (2 * ouPosteriorVariance c t))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hformula : ∀ᶠ c in 𝓝[>] (0 : ℝ),
      radiusSquared
          (ouContractedInterpolation κ c t x - straightInterpolation κ t x) /
            (2 * ouPosteriorVariance c t) =
        c * radiusSquared x /
          (2 * (1 + Real.sqrt (1 - c)) ^ 2) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono inf_le_left]
      with c hc hc1
    exact standardized_contracted_shift_eq hc hc1 ht κ x
  have hcontinuous : ContinuousAt
      (fun c : ℝ =>
        c * radiusSquared x /
          (2 * (1 + Real.sqrt (1 - c)) ^ 2)) 0 := by
    have hsqrt : ContinuousAt (fun c : ℝ => Real.sqrt (1 - c)) 0 :=
      Real.continuous_sqrt.continuousAt.comp
        (continuousAt_const.sub continuousAt_id)
    have hden : ContinuousAt
        (fun c : ℝ => 2 * (1 + Real.sqrt (1 - c)) ^ 2) 0 :=
      continuousAt_const.mul ((continuousAt_const.add hsqrt).pow 2)
    have hden0 : 2 * (1 + Real.sqrt (1 - (0 : ℝ))) ^ 2 ≠ 0 := by
      norm_num
    exact (continuousAt_id.mul continuousAt_const).div hden hden0
  have hright : Tendsto
      (fun c : ℝ =>
        c * radiusSquared x /
          (2 * (1 + Real.sqrt (1 - c)) ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) := inf_le_left
    simpa using hcontinuous.tendsto.mono_left hle
  apply hright.congr'
  filter_upwards [hformula] with c hc
  exact hc.symm

end

end VPSP.RadialTwistPreterminalRefreshLimitAtom

#print axioms VPSP.RadialTwistPreterminalRefreshLimitAtom.radiusSquared_contracted_sub_straight
#print axioms VPSP.RadialTwistPreterminalRefreshLimitAtom.standardized_contracted_shift_eq
#print axioms VPSP.RadialTwistPreterminalRefreshLimitAtom.standardized_contracted_shift_tendsto_zero
