import Research.NoiseSelectedRectification.RadialTwistPosteriorDenominatorParameterContinuity
import Research.NoiseSelectedRectification.RadialTwistPosteriorNumeratorCompactCylinder

/-!
# Actual posterior velocity on a compact physical cylinder

This file assembles the concrete numerator and denominator estimates.  Joint
parameter continuity supplies one positive denominator floor on the full
`(c,t,z)` cylinder.  For every fixed `(c,t)` in that cylinder, the actual
posterior velocity then inherits a uniform norm bound and an explicit
observation-variable Lipschitz constant from `CompactPositiveQuotientGate`.

Neither the floor nor quotient regularity is assumed here.
-/

namespace VPSP.RadialTwistPosteriorVelocityCompactCylinder

open Set Metric
open scoped NNReal
open VPSP.RadialTwistPositiveNoiseNumerator
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.PosteriorMultibranchQuotient
open VPSP.PosteriorWeightedSeparationGate
open VPSP.RadialTwistPosteriorNumeratorSpatialModulus
open VPSP.RadialTwistPosteriorDenominatorCompactCylinder
open VPSP.RadialTwistPosteriorDenominatorParameterContinuity
open VPSP.RadialTwistPosteriorNumeratorCompactCylinder
open VPSP.CompactPositiveQuotientGate

noncomputable section

def compactNumeratorNormNNReal (c₀ T R : ℝ) : ℝ≥0 :=
  Real.toNNReal (compactNumeratorNormConstant c₀ T R)

def compactNumeratorLipschitzNNReal (c₀ T R : ℝ) : ℝ≥0 :=
  Real.toNNReal (compactNumeratorLipschitzConstant c₀ T R)

def compactDenominatorLipschitzNNReal (c₀ T R : ℝ) : ℝ≥0 :=
  Real.toNNReal (compactDenominatorSpatialConstant c₀ T R)

theorem compactNumeratorNormConstant_nonneg
    {c₀ T R : ℝ} (hc₀ : 0 < c₀) (hT : T < 1) (hR : 0 ≤ R) :
    0 ≤ compactNumeratorNormConstant c₀ T R := by
  have hv :=
    RadialTwistPosteriorNumeratorCompactCylinder.compactPosteriorVarianceFloor_pos
      hc₀ hT
  have hm :=
    PosteriorWeightedSeparationGate.standardGaussianProductNormFirstMoment_nonneg
  unfold compactNumeratorNormConstant
  exact mul_nonneg
    (mul_nonneg
      (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) hv)).le
      (inv_pos.mpr (sub_pos.mpr hT)).le)
    (add_nonneg (mul_nonneg (by norm_num) hm) hR)

theorem compactNumeratorLipschitzConstant_nonneg
    {c₀ T R : ℝ} (hc₀ : 0 < c₀)
    (hT₀ : 0 ≤ T) (hT : T < 1) (hR : 0 ≤ R) :
    0 ≤ compactNumeratorLipschitzConstant c₀ T R := by
  have hv :=
    RadialTwistPosteriorNumeratorCompactCylinder.compactPosteriorVarianceFloor_pos
      hc₀ hT
  have hm1 :=
    PosteriorWeightedSeparationGate.standardGaussianProductNormFirstMoment_nonneg
  have hm2 :=
    RadialTwistPosteriorNumeratorSpatialModulus.standardGaussianProductNormSecondMoment_nonneg
  have hmoment : 0 ≤ compactNumeratorSpatialGaussianMoment T R := by
    unfold compactNumeratorSpatialGaussianMoment compactContractedGrowth
    positivity
  unfold compactNumeratorLipschitzConstant
  exact mul_nonneg
    (mul_nonneg
      (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) hv)).le
      (inv_pos.mpr (sub_pos.mpr hT)).le)
    (add_nonneg
      (mul_nonneg (div_nonneg (by norm_num) hv.le) hmoment)
      (by norm_num))

theorem compactDenominatorSpatialConstant_nonneg
    {c₀ T R : ℝ} (hc₀ : 0 < c₀)
    (hT₀ : 0 ≤ T) (hT : T < 1) (hR : 0 ≤ R) :
    0 ≤ compactDenominatorSpatialConstant c₀ T R := by
  have hv :=
    RadialTwistPosteriorDenominatorCompactCylinder.compactPosteriorVarianceFloor_pos
      hc₀ hT
  have hm :=
    RadialTwistPosteriorDenominatorSpatialModulus.standardGaussianProductNormFirstMoment_nonneg
  unfold compactDenominatorSpatialConstant
  exact mul_nonneg
    (mul_nonneg
      (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) hv)).le
      (div_nonneg (by norm_num) hv.le))
    (add_nonneg hR (mul_nonneg
      (add_nonneg (by norm_num) hT₀) hm))

theorem coe_compactNumeratorNormNNReal
    {c₀ T R : ℝ} (hc₀ : 0 < c₀) (hT : T < 1) (hR : 0 ≤ R) :
    (compactNumeratorNormNNReal c₀ T R : ℝ) =
      compactNumeratorNormConstant c₀ T R := by
  exact Real.coe_toNNReal _
    (compactNumeratorNormConstant_nonneg hc₀ hT hR)

theorem coe_compactNumeratorLipschitzNNReal
    {c₀ T R : ℝ} (hc₀ : 0 < c₀)
    (hT₀ : 0 ≤ T) (hT : T < 1) (hR : 0 ≤ R) :
    (compactNumeratorLipschitzNNReal c₀ T R : ℝ) =
      compactNumeratorLipschitzConstant c₀ T R := by
  exact Real.coe_toNNReal _
    (compactNumeratorLipschitzConstant_nonneg hc₀ hT₀ hT hR)

theorem coe_compactDenominatorLipschitzNNReal
    {c₀ T R : ℝ} (hc₀ : 0 < c₀)
    (hT₀ : 0 ≤ T) (hT : T < 1) (hR : 0 ≤ R) :
    (compactDenominatorLipschitzNNReal c₀ T R : ℝ) =
      compactDenominatorSpatialConstant c₀ T R := by
  exact Real.coe_toNNReal _
    (compactDenominatorSpatialConstant_nonneg hc₀ hT₀ hT hR)

/-- Fixed-cylinder numerator bound in the exact `NNReal` interface required
by the compact quotient gate. -/
theorem posteriorNumerator_norm_le_nnreal
    {κ c₀ c₁ T R c t : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : c₁ ≤ 1)
    (hT : T < 1) (hR : 0 ≤ R)
    (hc : c ∈ Set.Icc c₀ c₁) (ht : t ∈ Set.Icc 0 T)
    {z : ℝ × ℝ} (hz : z ∈ Metric.closedBall 0 R) :
    ‖posteriorNumerator κ c t z‖ ≤
      (compactNumeratorNormNNReal c₀ T R : ℝ) := by
  have hznorm : ‖z‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  rw [coe_compactNumeratorNormNNReal hc₀ hT hR]
  exact norm_posteriorNumerator_le_compactCylinder
    hc₀ hc.1 hc.2 hc₁ ht.1 ht.2 hT hznorm

theorem posteriorNumerator_lipschitzOnWith
    {κ c₀ c₁ T R c t : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : c₁ ≤ 1)
    (hT₀ : 0 ≤ T) (hT : T < 1) (hR : 0 ≤ R)
    (hc : c ∈ Set.Icc c₀ c₁) (ht : t ∈ Set.Icc 0 T) :
    LipschitzOnWith (compactNumeratorLipschitzNNReal c₀ T R)
      (posteriorNumerator κ c t) (Metric.closedBall 0 R) := by
  refine LipschitzOnWith.of_dist_le_mul ?_
  intro z hz w hw
  have hznorm : ‖z‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hwnorm : ‖w‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hw
  have hbound := norm_posteriorNumerator_sub_le_compactCylinder
    hc₀ hc.1 hc.2 hc₁ ht.1 ht.2 hT hznorm hwnorm (κ := κ)
  rw [dist_eq_norm, dist_eq_norm,
    coe_compactNumeratorLipschitzNNReal hc₀ hT₀ hT hR]
  exact hbound

theorem posteriorDenominator_lipschitzOnWith
    {κ c₀ c₁ T R c t : ℝ}
    (hc₀ : 0 < c₀) (hT₀ : 0 ≤ T) (hT : T < 1) (hR : 0 ≤ R)
    (hc : c ∈ Set.Icc c₀ c₁) (ht : t ∈ Set.Icc 0 T) :
    LipschitzOnWith (compactDenominatorLipschitzNNReal c₀ T R)
      (posteriorDenominatorReal κ c t) (Metric.closedBall 0 R) := by
  refine LipschitzOnWith.of_dist_le_mul ?_
  intro z hz w hw
  have hbound := abs_posteriorDenominatorReal_sub_le_compactCylinder
    hc₀ hT hc ht hz hw (κ := κ)
  rw [Real.dist_eq, dist_eq_norm,
    coe_compactDenominatorLipschitzNNReal hc₀ hT₀ hT hR]
  exact hbound

/-- Complete compact-cylinder package for the actual posterior velocity.
The same denominator floor works for every `(c,t,z)` in the cylinder, while
the Lipschitz conclusion is in the observation variable for each fixed
physical `(c,t)`. -/
theorem exists_floor_actual_posteriorVelocity_bounds
    {κ c₀ c₁ T R : ℝ}
    (hc₀ : 0 < c₀) (hc : c₀ ≤ c₁) (hc₁ : c₁ ≤ 1)
    (hT₀ : 0 ≤ T) (hT : T < 1) (hR : 0 ≤ R) :
    ∃ m : ℝ≥0, 0 < m ∧
      (∀ c ∈ Set.Icc c₀ c₁, ∀ t ∈ Set.Icc 0 T,
        ∀ z ∈ Metric.closedBall 0 R,
          ‖posteriorVelocity κ c t z‖ ≤
            ((compactNumeratorNormNNReal c₀ T R / m : ℝ≥0) : ℝ)) ∧
      (∀ c ∈ Set.Icc c₀ c₁, ∀ t ∈ Set.Icc 0 T,
        LipschitzOnWith
          (compactNumeratorLipschitzNNReal c₀ T R / m +
            compactNumeratorNormNNReal c₀ T R *
              compactDenominatorLipschitzNNReal c₀ T R / (m * m))
          (posteriorVelocity κ c t) (Metric.closedBall 0 R)) := by
  obtain ⟨m, hm, hlower⟩ := exists_uniform_positive_denominator_floor
    (κ := κ) hc₀ hc hT₀ hT hR
  refine ⟨m, hm, ?_, ?_⟩
  · intro c hcMem t htMem z hz
    have hlowerZ : ∀ y ∈ Metric.closedBall 0 R,
        (m : ℝ) ≤ posteriorDenominatorReal κ c t y := by
      intro y hy
      exact hlower (c, (t, y)) ⟨hcMem, htMem, hy⟩
    have hnorm := norm_positiveQuotient_le
      (numerator := posteriorNumerator κ c t)
      (denominator := posteriorDenominatorReal κ c t) hm hlowerZ
      (fun y hy => posteriorNumerator_norm_le_nnreal
        hc₀ hc₁ hT hR hcMem htMem hy) hz
    simpa [positiveQuotient, posteriorVelocity, branchVelocity] using hnorm
  · intro c hcMem t htMem
    have hlowerZ : ∀ y ∈ Metric.closedBall 0 R,
        (m : ℝ) ≤ posteriorDenominatorReal κ c t y := by
      intro y hy
      exact hlower (c, (t, y)) ⟨hcMem, htMem, hy⟩
    have hquot := positiveQuotient_lipschitzOnWith
      (numerator := posteriorNumerator κ c t)
      (denominator := posteriorDenominatorReal κ c t) hm hlowerZ
      (fun y hy => posteriorNumerator_norm_le_nnreal
        hc₀ hc₁ hT hR hcMem htMem hy)
      (posteriorNumerator_lipschitzOnWith
        hc₀ hc₁ hT₀ hT hR hcMem htMem)
      (posteriorDenominator_lipschitzOnWith
        hc₀ hT₀ hT hR hcMem htMem)
    refine LipschitzOnWith.of_dist_le_mul ?_
    intro z hz w hw
    have hdist := hquot.dist_le_mul z hz w hw
    simpa [positiveQuotient, posteriorVelocity, branchVelocity] using hdist

end

end VPSP.RadialTwistPosteriorVelocityCompactCylinder

#print axioms VPSP.RadialTwistPosteriorVelocityCompactCylinder.exists_floor_actual_posteriorVelocity_bounds
