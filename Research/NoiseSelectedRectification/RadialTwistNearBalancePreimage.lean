import Research.NoiseSelectedRectification.RadialTwistCM4CoverObstruction

/-!
# Time-dependent phase-selected preimages near balance

The CM4 obstruction is caused by transporting an exact-balance preimage in
time.  The natural repair is to select a fresh phase root at the actual time.
This file supplies the vector lift and its explicit quadratic radius budget.
Only the genuine peak/valley bracket is assumed; no inverse coercivity factor
is introduced.
-/

namespace VPSP.RadialTwistNearBalancePreimage

open Set
open VPSP.GaussianRadialTwist
open VPSP.RadialTwistCausticRadiusSummability
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedCoercivity
open VPSP.RadialTwistOUContractedRadialSurjectivity
open VPSP.RadialTwistOUContractedSurjectivity
open VPSP.RadialTwistBalancedRadialPreimage

noncomputable section

/-- Vector lift of a genuine phase-selected radial root at the actual time.
This is the near-balance analogue of the exact-balance lift. -/
theorem exists_nearBalance_vector_preimage_below_caustic
    {kappa c t : ℝ} (hkappa : 0 < kappa) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (z : ℝ × ℝ) (n : ℕ)
    (hvalley : |contractedIdentityCoefficient c t - t| *
        Real.sqrt (positiveCausticRadiusSq kappa n) ≤
          Real.sqrt (radiusSquared z))
    (hpeak : Real.sqrt (radiusSquared z) ≤
        (contractedIdentityCoefficient c t + t) *
          Real.sqrt (positiveAlignedRadiusSq kappa n)) :
    ∃ x : ℝ × ℝ,
      ouContractedInterpolation kappa c t x = z ∧
      radiusSquared x ≤ positiveCausticRadiusSq kappa n := by
  have hz0 : 0 ≤ radiusSquared z := by
    unfold radiusSquared
    positivity
  obtain ⟨r, hr, hout⟩ := exists_radius_between_nearBalance_peak_and_valley
    hkappa hc1 ht0 ht1 n hvalley hpeak
  let u : ℝ × ℝ := (r, 0)
  have henergy : radiusSquared (ouContractedInterpolation kappa c t u) =
      radiusSquared z := by
    have hsq := sq_contractedRadialOutputModulus
      (κ := kappa) (c := c) (t := t) (r := r) hc1 ht0 ht1
    rw [hout, Real.sq_sqrt hz0] at hsq
    simpa [u, radiusSquared] using hsq.symm
  obtain ⟨phi, hphi⟩ := exists_rotate_eq_of_radiusSquared_eq henergy
  refine ⟨rotate phi u, ?_, ?_⟩
  · rw [ouContractedInterpolation_rotate]
    exact hphi
  · rw [radiusSquared_rotate]
    dsimp [u, radiusSquared]
    norm_num
    have hr0 : 0 ≤ r := (Real.sqrt_nonneg _).trans hr.1
    have hR0 : 0 ≤ Real.sqrt (positiveCausticRadiusSq kappa n) :=
      Real.sqrt_nonneg _
    calc
      r ^ 2 ≤ (Real.sqrt (positiveCausticRadiusSq kappa n)) ^ 2 :=
        (sq_le_sq₀ hr0 hR0).2 hr.2
      _ = positiveCausticRadiusSq kappa n :=
        Real.sq_sqrt (by linarith [positiveCausticRadiusSq_ge_four hkappa n])

/-- Small-target branch: continuity from the origin to the first aligned peak
provides an actual-time preimage with a fixed source-radius budget.  No
valley inequality is needed in this branch. -/
theorem exists_smallTarget_nearBalance_vector_preimage
    {kappa c t : ℝ} (hkappa : 0 < kappa) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (z : ℝ × ℝ)
    (hsmall : Real.sqrt (radiusSquared z) ≤
      (contractedIdentityCoefficient c t + t) *
        Real.sqrt (positiveAlignedRadiusSq kappa 0)) :
    ∃ x : ℝ × ℝ,
      ouContractedInterpolation kappa c t x = z ∧
      radiusSquared x ≤ positiveAlignedRadiusSq kappa 0 := by
  have hz0 : 0 ≤ radiusSquared z := by
    unfold radiusSquared
    positivity
  have hE0 : 0 ≤ positiveAlignedRadiusSq kappa 0 :=
    positiveAlignedRadiusSq_nonneg hkappa 0
  have hinterval : (0 : ℝ) ≤ Real.sqrt (positiveAlignedRadiusSq kappa 0) :=
    Real.sqrt_nonneg _
  have hrange : Real.sqrt (radiusSquared z) ∈ Set.Icc
      (contractedRadialOutputModulus kappa c t 0)
      (contractedRadialOutputModulus kappa c t
        (Real.sqrt (positiveAlignedRadiusSq kappa 0))) := by
    rw [contractedRadialOutputModulus_zero,
      radialOutput_at_positiveAligned hkappa hc1 ht0 ht1 0]
    exact ⟨Real.sqrt_nonneg _, hsmall⟩
  obtain ⟨r, hr, hout⟩ := intermediate_value_Icc hinterval
    (continuous_contractedRadialOutputModulus kappa c t).continuousOn hrange
  let u : ℝ × ℝ := (r, 0)
  have henergy : radiusSquared (ouContractedInterpolation kappa c t u) =
      radiusSquared z := by
    have hsq := sq_contractedRadialOutputModulus
      (κ := kappa) (c := c) (t := t) (r := r) hc1 ht0 ht1
    rw [hout, Real.sq_sqrt hz0] at hsq
    simpa [u, radiusSquared] using hsq.symm
  obtain ⟨phi, hphi⟩ := exists_rotate_eq_of_radiusSquared_eq henergy
  refine ⟨rotate phi u, ?_, ?_⟩
  · rw [ouContractedInterpolation_rotate]
    exact hphi
  · rw [radiusSquared_rotate]
    dsimp [u, radiusSquared]
    norm_num
    have hr0 : 0 ≤ r := hr.1
    have hupper0 : 0 ≤ Real.sqrt (positiveAlignedRadiusSq kappa 0) :=
      Real.sqrt_nonneg _
    calc
      r ^ 2 ≤ (Real.sqrt (positiveAlignedRadiusSq kappa 0)) ^ 2 :=
        (sq_le_sq₀ hr0 hupper0).2 hr.2
      _ = positiveAlignedRadiusSq kappa 0 := Real.sq_sqrt hE0

/-- Select the first actual-time peak above the target.  Its following
caustic has a quadratic budget with denominator `(a+t)^2`, which remains
nonsingular near balance.  The valley inequality is deliberately left as a
separate scalar gate rather than hidden in a conclusion-shaped assumption. -/
theorem exists_actualTime_phase_peak_with_quadratic_budget
    {kappa c t : ℝ} (hkappa : 0 < kappa)
    (hphase : 0 < contractedIdentityCoefficient c t + t)
    (z : ℝ × ℝ) :
    ∃ n : ℕ,
      Real.sqrt (radiusSquared z) ≤
          (contractedIdentityCoefficient c t + t) *
            Real.sqrt (positiveAlignedRadiusSq kappa n) ∧
      positiveCausticRadiusSq kappa n <
        4 + radiusSquared z /
          (contractedIdentityCoefficient c t + t) ^ 2 +
          3 * Real.pi / kappa := by
  have hz0 : 0 ≤ radiusSquared z := by
    unfold radiusSquared
    positivity
  let p := contractedIdentityCoefficient c t + t
  have hp2 : 0 < p / 2 := by dsimp [p]; positivity
  obtain ⟨n, hpeak, hbudget⟩ := exists_phase_peak_with_quadratic_caustic_budget
    hkappa hp2 (Real.sqrt_nonneg (radiusSquared z))
  have hpeak' : Real.sqrt (radiusSquared z) ≤
      p * Real.sqrt (positiveAlignedRadiusSq kappa n) := by
    have heq : 2 * (p / 2) = p := by ring
    rw [heq] at hpeak
    exact hpeak
  have hbudget' : positiveCausticRadiusSq kappa n <
      4 + radiusSquared z / p ^ 2 + 3 * Real.pi / kappa := by
    calc
      positiveCausticRadiusSq kappa n <
          4 + Real.sqrt (radiusSquared z) ^ 2 /
            (4 * (p / 2) ^ 2) + 3 * Real.pi / kappa := hbudget
      _ = 4 + radiusSquared z / p ^ 2 + 3 * Real.pi / kappa := by
        rw [Real.sq_sqrt hz0]
        ring
  exact ⟨n, by simpa [p] using hpeak', by simpa [p] using hbudget'⟩

/-- Scalar peak-to-valley comparison.  A fixed lower bound on the peak
coefficient and a positive target-radius cutoff turn a sufficiently small
near-balance gap into the genuine valley bracket. -/
theorem valley_le_target_of_quadratic_budget
    {kappa p p0 rho rho0 gap R : ℝ}
    (hkappa : 0 < kappa) (hp0 : 0 < p0) (hp : p0 ≤ p)
    (hrho0 : 0 < rho0) (hrho : rho0 ≤ rho) (hgap : 0 ≤ gap)
    (hgapP : gap ≤ p0 / 2)
    (hgapBase : gap * Real.sqrt (4 + 3 * Real.pi / kappa) ≤ rho0 / 2)
    (hR0 : 0 ≤ R)
    (hR : R ≤ 4 + rho ^ 2 / p ^ 2 + 3 * Real.pi / kappa) :
    gap * Real.sqrt R ≤ rho := by
  let A := 4 + 3 * Real.pi / kappa
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hpPos : 0 < p := hp0.trans_le hp
  have hrhoPos : 0 < rho := hrho0.trans_le hrho
  have hpsq : p0 ^ 2 ≤ p ^ 2 :=
    (sq_le_sq₀ hp0.le hpPos.le).2 hp
  have hdiv : rho ^ 2 / p ^ 2 ≤ rho ^ 2 / p0 ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg rho) (sq_pos_of_pos hp0) hpsq
  have hRsq : R ≤ (Real.sqrt A + rho / p0) ^ 2 := by
    have hAsq := Real.sq_sqrt hA
    have hcross : 0 ≤ Real.sqrt A * (rho / p0) := by positivity
    have hratioSq : (rho / p0) ^ 2 = rho ^ 2 / p0 ^ 2 := by
      field_simp [ne_of_gt hp0]
    have hRA : R ≤ A + rho ^ 2 / p ^ 2 := by
      convert hR using 1
      all_goals dsimp [A]; ring
    calc
      R ≤ A + rho ^ 2 / p ^ 2 := hRA
      _ ≤ A + rho ^ 2 / p0 ^ 2 := add_le_add_right hdiv A
      _ = A + (rho / p0) ^ 2 := by rw [hratioSq]
      _ ≤ (Real.sqrt A + rho / p0) ^ 2 := by nlinarith
  have hsqrt : Real.sqrt R ≤ Real.sqrt A + rho / p0 := by
    have hright : 0 ≤ Real.sqrt A + rho / p0 := by positivity
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) hright).mp
    rw [Real.sq_sqrt hR0]
    exact hRsq
  have hgapR : gap * Real.sqrt R ≤
      gap * (Real.sqrt A + rho / p0) :=
    mul_le_mul_of_nonneg_left hsqrt hgap
  have hgapRatio : gap * (rho / p0) ≤ rho / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hgapP hrhoPos.le
    field_simp [ne_of_gt hp0] at hmul ⊢
    nlinarith
  dsimp [A] at hgapBase hgapR
  nlinarith

/-- Large-target transition branch.  A fresh actual-time phase root exists
with a quadratic source budget under transparent, target-independent
near-balance gap constraints.  This removes the shrinking-time-radius defect
for every target outside the fixed origin branch. -/
theorem exists_largeTarget_nearBalance_vector_preimage_with_quadratic_budget
    {kappa c t p0 rho0 : ℝ} (hkappa : 0 < kappa) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hp0 : 0 < p0)
    (hphaseLower : p0 ≤ contractedIdentityCoefficient c t + t)
    (hrho0 : 0 < rho0) (z : ℝ × ℝ)
    (hrho : rho0 ≤ Real.sqrt (radiusSquared z))
    (hgapP : |contractedIdentityCoefficient c t - t| ≤ p0 / 2)
    (hgapBase : |contractedIdentityCoefficient c t - t| *
        Real.sqrt (4 + 3 * Real.pi / kappa) ≤ rho0 / 2) :
    ∃ x : ℝ × ℝ,
      ouContractedInterpolation kappa c t x = z ∧
      radiusSquared x <
        4 + radiusSquared z /
          (contractedIdentityCoefficient c t + t) ^ 2 +
          3 * Real.pi / kappa := by
  have hphase : 0 < contractedIdentityCoefficient c t + t :=
    hp0.trans_le hphaseLower
  obtain ⟨n, hpeak, hbudget⟩ :=
    exists_actualTime_phase_peak_with_quadratic_budget
      hkappa hphase z
  have hR0 : 0 ≤ positiveCausticRadiusSq kappa n := by
    linarith [positiveCausticRadiusSq_ge_four hkappa n]
  have hvalley : |contractedIdentityCoefficient c t - t| *
      Real.sqrt (positiveCausticRadiusSq kappa n) ≤
        Real.sqrt (radiusSquared z) := by
    have hz0 : 0 ≤ radiusSquared z := by
      unfold radiusSquared
      positivity
    have hbudgetSqrt : positiveCausticRadiusSq kappa n ≤
        4 + Real.sqrt (radiusSquared z) ^ 2 /
          (contractedIdentityCoefficient c t + t) ^ 2 +
          3 * Real.pi / kappa := by
      rw [Real.sq_sqrt hz0]
      exact hbudget.le
    exact valley_le_target_of_quadratic_budget
      hkappa hp0 hphaseLower hrho0 hrho (abs_nonneg _) hgapP hgapBase
      hR0 hbudgetSqrt
  obtain ⟨x, hx, hxR⟩ := exists_nearBalance_vector_preimage_below_caustic
    hkappa hc1 ht0 ht1 z n hvalley hpeak
  exact ⟨x, hx, hxR.trans_lt hbudget⟩

/-- Relative-gap form of the large-target valley estimate.  The threshold is
dimensionless: `gap/(a+t) ≤ theta`.  Its explicit constant accounts for the
one-period ceil overshoot and is independent of the target. -/
theorem valley_le_target_of_relative_gap
    {kappa p rho gap theta R : ℝ}
    (hkappa : 0 < kappa) (hp : 0 < p) (hgap0 : 0 ≤ gap)
    (htheta0 : 0 ≤ theta)
    (hlarge : p * Real.sqrt (positiveAlignedRadiusSq kappa 0) < rho)
    (hrelative : gap ≤ theta * p)
    (htheta : theta ^ 2 *
      (1 + (4 + 3 * Real.pi / kappa) / 4) ≤ 1)
    (hR0 : 0 ≤ R)
    (hR : R ≤ 4 + rho ^ 2 / p ^ 2 + 3 * Real.pi / kappa) :
    gap * Real.sqrt R ≤ rho := by
  have hA0 : positiveAlignedRadiusSq kappa 0 = 4 := by
    unfold positiveAlignedRadiusSq
    norm_num
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq_eq_abs]
    norm_num
  have hlarge2 : 2 * p < rho := by
    rw [hA0, hsqrt4] at hlarge
    nlinarith
  have hrho : 0 < rho := by
    nlinarith
  have hgapSq : gap ^ 2 ≤ theta ^ 2 * p ^ 2 := by
    have hright : 0 ≤ theta * p := mul_nonneg htheta0 hp.le
    have hsquare := (sq_le_sq₀ hgap0 hright).2 hrelative
    nlinarith
  let C := 4 + 3 * Real.pi / kappa
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hpR : p ^ 2 * R ≤ p ^ 2 * C + rho ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hR (sq_nonneg p)
    dsimp [C]
    calc
      p ^ 2 * R ≤ p ^ 2 *
          (4 + rho ^ 2 / p ^ 2 + 3 * Real.pi / kappa) := hmul
      _ = p ^ 2 * (4 + 3 * Real.pi / kappa) + rho ^ 2 := by
        field_simp [ne_of_gt hp]
        ring
  have hpSq : p ^ 2 ≤ rho ^ 2 / 4 := by
    have hsquare := (sq_lt_sq₀ (by positivity : 0 ≤ 2 * p) hrho.le).2 hlarge2
    nlinarith
  have hpC : p ^ 2 * C ≤ (rho ^ 2 / 4) * C :=
    mul_le_mul_of_nonneg_right hpSq hC
  have hinner : p ^ 2 * C + rho ^ 2 ≤
      rho ^ 2 * (1 + C / 4) := by
    calc
      p ^ 2 * C + rho ^ 2 ≤ (rho ^ 2 / 4) * C + rho ^ 2 :=
        add_le_add_left hpC _
      _ = rho ^ 2 * (1 + C / 4) := by ring
  have hgapR : gap ^ 2 * R ≤ theta ^ 2 * (p ^ 2 * R) := by
    calc
      gap ^ 2 * R ≤ (theta ^ 2 * p ^ 2) * R :=
        mul_le_mul_of_nonneg_right hgapSq hR0
      _ = theta ^ 2 * (p ^ 2 * R) := by ring
  have htheta' : theta ^ 2 * (1 + C / 4) ≤ 1 := by
    simpa [C] using htheta
  have hfinalSq : gap ^ 2 * R ≤ rho ^ 2 := by
    calc
      gap ^ 2 * R ≤ theta ^ 2 * (p ^ 2 * R) := hgapR
      _ ≤ theta ^ 2 * (p ^ 2 * C + rho ^ 2) :=
        mul_le_mul_of_nonneg_left hpR (sq_nonneg theta)
      _ ≤ theta ^ 2 * (rho ^ 2 * (1 + C / 4)) :=
        mul_le_mul_of_nonneg_left hinner (sq_nonneg theta)
      _ = (theta ^ 2 * (1 + C / 4)) * rho ^ 2 := by ring
      _ ≤ 1 * rho ^ 2 := mul_le_mul_of_nonneg_right htheta' (sq_nonneg rho)
      _ = rho ^ 2 := one_mul _
  have hleft : 0 ≤ gap * Real.sqrt R := mul_nonneg hgap0 (Real.sqrt_nonneg _)
  apply (sq_le_sq₀ hleft hrho.le).mp
  rw [mul_pow, Real.sq_sqrt hR0]
  exact hfinalSq

/-- Full target split at the actual time.  Under one relative-gap condition,
every target has a fresh phase-selected preimage with a uniform quadratic
budget: the origin-to-first-peak IVT handles small targets, and the selected
peak/valley bracket handles the remainder. -/
theorem exists_relativeGap_nearBalance_vector_preimage_with_quadratic_budget
    {kappa c t theta : ℝ} (hkappa : 0 < kappa) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hphase : 0 < contractedIdentityCoefficient c t + t)
    (htheta0 : 0 ≤ theta)
    (htheta : theta ^ 2 *
      (1 + (4 + 3 * Real.pi / kappa) / 4) ≤ 1)
    (hrelative : |contractedIdentityCoefficient c t - t| ≤
      theta * (contractedIdentityCoefficient c t + t))
    (z : ℝ × ℝ) :
    ∃ x : ℝ × ℝ,
      ouContractedInterpolation kappa c t x = z ∧
      radiusSquared x <
        4 + radiusSquared z /
          (contractedIdentityCoefficient c t + t) ^ 2 +
          3 * Real.pi / kappa := by
  let p := contractedIdentityCoefficient c t + t
  let rho := Real.sqrt (radiusSquared z)
  have hz0 : 0 ≤ radiusSquared z := by
    unfold radiusSquared
    positivity
  by_cases hsmall : rho ≤ p * Real.sqrt (positiveAlignedRadiusSq kappa 0)
  · obtain ⟨x, hx, hxR⟩ := exists_smallTarget_nearBalance_vector_preimage
      hkappa hc1 ht0 ht1 z (by simpa [p, rho] using hsmall)
    refine ⟨x, hx, hxR.trans_lt ?_⟩
    have hpi : 0 < 3 * Real.pi / kappa := by positivity
    have hdiv : 0 ≤ radiusSquared z / p ^ 2 := by positivity
    have hA0 : positiveAlignedRadiusSq kappa 0 = 4 := by
      unfold positiveAlignedRadiusSq
      norm_num
    rw [hA0]
    linarith
  · have hlarge : p * Real.sqrt (positiveAlignedRadiusSq kappa 0) < rho :=
      lt_of_not_ge hsmall
    obtain ⟨n, hpeak, hbudget⟩ :=
      exists_actualTime_phase_peak_with_quadratic_budget hkappa hphase z
    have hR0 : 0 ≤ positiveCausticRadiusSq kappa n := by
      linarith [positiveCausticRadiusSq_ge_four hkappa n]
    have hvalley : |contractedIdentityCoefficient c t - t| *
        Real.sqrt (positiveCausticRadiusSq kappa n) ≤ rho := by
      exact valley_le_target_of_relative_gap hkappa hphase (abs_nonneg _)
        htheta0 hlarge (by simpa [p] using hrelative) htheta hR0
        (by simpa [p, rho, Real.sq_sqrt hz0] using hbudget.le)
    obtain ⟨x, hx, hxR⟩ := exists_nearBalance_vector_preimage_below_caustic
      hkappa hc1 ht0 ht1 z n (by simpa [rho] using hvalley) hpeak
    exact ⟨x, hx, hxR.trans_lt hbudget⟩

end

end VPSP.RadialTwistNearBalancePreimage

#print axioms VPSP.RadialTwistNearBalancePreimage.exists_actualTime_phase_peak_with_quadratic_budget
#print axioms VPSP.RadialTwistNearBalancePreimage.exists_largeTarget_nearBalance_vector_preimage_with_quadratic_budget
#print axioms VPSP.RadialTwistNearBalancePreimage.exists_smallTarget_nearBalance_vector_preimage
#print axioms VPSP.RadialTwistNearBalancePreimage.exists_relativeGap_nearBalance_vector_preimage_with_quadratic_budget
