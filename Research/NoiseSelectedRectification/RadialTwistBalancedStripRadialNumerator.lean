import Research.NoiseSelectedRectification.RadialTwistBalancedStripRadialDenominator

/-!
# Radial numerator estimates on the balance strip

This file turns the two explicit remainder terms in the genuine strip
quotient into Gaussian radial profiles.  The retained good phase is controlled
by a freely chosen separation strength; the all-integer bad phase is controlled
by the remote caustic exponent and an explicitly linear tube-profile factor.
-/

namespace VPSP.RadialTwistBalancedStripRadialNumerator

open Set MeasureTheory Filter Topology
open VPSP.RadialTwistCausticRadiusSummability
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedCoercivity
open VPSP.RadialTwistOUContractedBalanceTime
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus
open VPSP.RadialTwistBalancedRemoteTubeCutoff
open VPSP.RadialTwistBalancedAllIntegerBadTail
open VPSP.RadialTwistBalancedStripDenominator
open VPSP.RadialTwistBalancedStripParameterSelection
open VPSP.RadialTwistBalancedStripRadialDenominator
open VPSP.OUPosteriorBoundaryLayer

noncomputable section

def balancedStripVarianceFloor (c : ℝ) : ℝ :=
  ((1 - contractedBalanceTime c) / 2) ^ 2 * c

def remoteProfileGeometricMass (kappa : ℝ) : ℝ :=
  ∑' n : ℕ, Real.exp (-(Real.pi / kappa) * (n : ℝ))

def remoteProfileLinearMass (kappa : ℝ) : ℝ :=
  ∑' n : ℕ, ((n : ℝ) + 1) *
    Real.exp (-(Real.pi / kappa) * (n : ℝ))

def remoteProfileLinearCoefficient (kappa S w : ℝ) : ℝ :=
  (Real.sqrt (balancedStripPreimageBase kappa + w) *
      remoteProfileGeometricMass kappa +
    Real.sqrt (2 * Real.pi / kappa) * remoteProfileLinearMass kappa) +
  S * remoteProfileGeometricMass kappa

def balancedStripBadRadialCoefficient (kappa c S w : ℝ) : ℝ :=
  (2 * Real.pi * balancedStripVarianceFloor c)⁻¹ *
    remoteProfileLinearCoefficient kappa S w

theorem balancedStripVarianceFloor_pos
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    0 < balancedStripVarianceFloor c := by
  unfold balancedStripVarianceFloor
  have ht := contractedBalanceTime_lt_one hc0.le hc1
  positivity

theorem balancedStripVarianceFloor_le
    {kappa c eta t : ℝ} (_hkappa : 0 < kappa) (hc0 : 0 < c)
    (hc1 : c < 1) (_heta : 0 < eta) (_ht : t ∈ Set.Ico (0 : ℝ) 1)
    (z : ℝ × ℝ)
    (htime : |t - contractedBalanceTime c| ≤
      balancedStripTimeRadius kappa c eta z) :
    balancedStripVarianceFloor c ≤ ouPosteriorVariance c t := by
  let tstar := contractedBalanceTime c
  have htime' : |t - tstar| ≤ (1 - tstar) / 2 :=
    htime.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hgap : (1 - tstar) / 2 ≤ 1 - t := by
    have hraw : t - tstar ≤ (1 - tstar) / 2 :=
      (le_abs_self (t - tstar)).trans htime'
    linarith
  have hgap0 : 0 ≤ (1 - tstar) / 2 := by
    linarith [contractedBalanceTime_lt_one hc0.le hc1]
  have hgapT : 0 ≤ 1 - t := by linarith [_ht.2]
  have hsq := (sq_le_sq₀ hgap0 hgapT).2 hgap
  unfold balancedStripVarianceFloor ouPosteriorVariance
  exact mul_le_mul_of_nonneg_right hsq hc0.le

theorem ouPosteriorVariance_le_c
    {c t : ℝ} (hc0 : 0 ≤ c) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    ouPosteriorVariance c t ≤ c := by
  unfold ouPosteriorVariance
  have hgap0 : 0 ≤ 1 - t := by linarith [ht.2]
  have hgap1 : 1 - t ≤ 1 := by linarith [ht.1]
  have hsq : (1 - t) ^ 2 ≤ 1 := by nlinarith
  nlinarith

theorem summable_remoteProfileGeometric
    {kappa : ℝ} (hkappa : 0 < kappa) :
    Summable (fun n : ℕ =>
      Real.exp (-(Real.pi / kappa) * (n : ℝ))) := by
  simpa only [pow_zero, one_mul] using
    (Real.summable_pow_mul_exp_neg_nat_mul 0 (by positivity : 0 < Real.pi / kappa))

theorem summable_remoteProfileLinear
    {kappa : ℝ} (hkappa : 0 < kappa) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) *
      Real.exp (-(Real.pi / kappa) * (n : ℝ))) := by
  have h0 := summable_remoteProfileGeometric hkappa
  have h1 : Summable (fun n : ℕ => (n : ℝ) *
      Real.exp (-(Real.pi / kappa) * (n : ℝ))) := by
    simpa only [pow_one] using
      (Real.summable_pow_mul_exp_neg_nat_mul 1
        (by positivity : 0 < Real.pi / kappa))
  convert h1.add h0 using 1
  ext n
  ring

theorem remoteProfileGeometricMass_nonneg (kappa : ℝ) :
    0 ≤ remoteProfileGeometricMass kappa :=
  tsum_nonneg fun _ => (Real.exp_pos _).le

theorem remoteProfileLinearMass_nonneg (kappa : ℝ) :
    0 ≤ remoteProfileLinearMass kappa :=
  tsum_nonneg fun n => mul_nonneg (by positivity) (Real.exp_pos _).le

theorem tsum_remoteTubeFirstMomentProfile_eq
    {kappa R w : ℝ} (hkappa : 0 < kappa) :
    (∑' n : ℕ, remoteTubeFirstMomentProfile kappa R w n) =
      Real.sqrt (R + w) * remoteProfileGeometricMass kappa +
        Real.sqrt (2 * Real.pi / kappa) * remoteProfileLinearMass kappa := by
  have h0 := summable_remoteProfileGeometric hkappa
  have h1 := summable_remoteProfileLinear hkappa
  have h0' := h0.mul_left (Real.sqrt (R + w))
  have h1' := h1.mul_left (Real.sqrt (2 * Real.pi / kappa))
  calc
    (∑' n : ℕ, remoteTubeFirstMomentProfile kappa R w n) =
        ∑' n : ℕ, (
          Real.sqrt (R + w) * Real.exp (-(Real.pi / kappa) * (n : ℝ)) +
          Real.sqrt (2 * Real.pi / kappa) * (((n : ℝ) + 1) *
            Real.exp (-(Real.pi / kappa) * (n : ℝ)))) := by
      apply tsum_congr
      intro n
      unfold remoteTubeFirstMomentProfile
      ring
    _ = (∑' n : ℕ, Real.sqrt (R + w) *
          Real.exp (-(Real.pi / kappa) * (n : ℝ))) +
        ∑' n : ℕ, Real.sqrt (2 * Real.pi / kappa) * (((n : ℝ) + 1) *
          Real.exp (-(Real.pi / kappa) * (n : ℝ))) := h0'.tsum_add h1'
    _ = _ := by
      rw [tsum_mul_left, tsum_mul_left]
      rfl

theorem remoteProfileLinearCoefficient_nonneg
    {kappa S w : ℝ} (hkappa : 0 < kappa) (hS : 0 ≤ S) (hw : 0 ≤ w) :
    0 ≤ remoteProfileLinearCoefficient kappa S w := by
  unfold remoteProfileLinearCoefficient
  have hA : 0 ≤ balancedStripPreimageBase kappa + w := by
    linarith [balancedStripPreimageBase_pos hkappa]
  have hG := remoteProfileGeometricMass_nonneg kappa
  have hL := remoteProfileLinearMass_nonneg kappa
  exact add_nonneg
    (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hG)
      (mul_nonneg (Real.sqrt_nonneg _) hL))
    (mul_nonneg hS hG)

/-- The factored tube profile grows at most linearly in target radius. -/
theorem remoteTubeProfile_tsum_le_linear
    {kappa S rho w : ℝ} (hkappa : 0 < kappa) (hS : 0 ≤ S)
    (hrho : 0 ≤ rho) (hw : 0 ≤ w) :
    (∑' n : ℕ, remoteTubeFirstMomentProfile kappa
        (positiveCausticRadiusSq kappa
          (balancedRemoteCausticIndex kappa S rho)) w n) ≤
      remoteProfileLinearCoefficient kappa S w * (1 + rho) := by
  let R := positiveCausticRadiusSq kappa
    (balancedRemoteCausticIndex kappa S rho)
  let A := balancedStripPreimageBase kappa + w
  let u := S * (1 + rho)
  have hR := balancedRemoteCausticIndex_upper
    (kappa := kappa) (S := S) (rho := rho) hkappa
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity [balancedStripPreimageBase_pos hkappa]
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hRw : R + w ≤ A + u ^ 2 := by
    dsimp [R, A, u, balancedStripPreimageBase] at hR ⊢
    nlinarith
  have hsqrt : Real.sqrt (R + w) ≤ Real.sqrt A + u := by
    have hRw0 : 0 ≤ R + w := by
      dsimp [R]
      have hfour := positiveCausticRadiusSq_ge_four hkappa
        (balancedRemoteCausticIndex kappa S rho)
      linarith
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · have hAsq := Real.sq_sqrt hA
      have hRwsq := Real.sq_sqrt hRw0
      nlinarith [mul_nonneg (Real.sqrt_nonneg A) hu]
  rw [tsum_remoteTubeFirstMomentProfile_eq hkappa]
  unfold remoteProfileLinearCoefficient
  have hG := remoteProfileGeometricMass_nonneg kappa
  have hL := remoteProfileLinearMass_nonneg kappa
  have hr1 : 1 ≤ 1 + rho := by linarith
  have hsqrtq : 0 ≤ Real.sqrt (2 * Real.pi / kappa) := Real.sqrt_nonneg _
  calc
    Real.sqrt (R + w) * remoteProfileGeometricMass kappa +
        Real.sqrt (2 * Real.pi / kappa) * remoteProfileLinearMass kappa ≤
      (Real.sqrt A + u) * remoteProfileGeometricMass kappa +
        Real.sqrt (2 * Real.pi / kappa) * remoteProfileLinearMass kappa := by
      gcongr
    _ ≤ ((Real.sqrt A * remoteProfileGeometricMass kappa +
          Real.sqrt (2 * Real.pi / kappa) * remoteProfileLinearMass kappa) +
        S * remoteProfileGeometricMass kappa) * (1 + rho) := by
      dsimp [u]
      nlinarith [mul_nonneg (Real.sqrt_nonneg A) hG,
        mul_nonneg hsqrtq hL, mul_nonneg hS hG]
    _ = _ := by rfl

/-- Uniform Gaussian estimate for the retained good phase. -/
theorem stripGoodNumerator_le_radial
    {kappa c eta t S q : ℝ} (hkappa : 0 < kappa) (hc0 : 0 < c)
    (hc1 : c < 1) (heta : 0 < eta) (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (z : ℝ × ℝ)
    (htime : |t - contractedBalanceTime c| ≤
      balancedStripTimeRadius kappa c eta z)
    (hS : 0 ≤ S) (hq : 0 ≤ q)
    (hstrength : q ≤
      Real.sqrt (2 * contractedIdentityCoefficient c t * t) *
        Real.sin (kappa * balancedCanonicalTubeWidth kappa / 2) * S) :
    posteriorKernelReal c t
        ((Real.sqrt (2 * contractedIdentityCoefficient c t * t) *
          Real.sin (kappa * balancedCanonicalTubeWidth kappa / 2) *
          balancedBadCoreRadius kappa S ‖z‖
            (balancedCanonicalTubeWidth kappa) / 2) ^ 2) *
        standardGaussianProductNormFirstMoment ≤
      (2 * Real.pi * balancedStripVarianceFloor c)⁻¹ *
        standardGaussianProductNormFirstMoment *
        Real.exp (-(q ^ 2 / (8 * c)) * ‖z‖ ^ 2) := by
  let lambda := Real.sqrt (2 * contractedIdentityCoefficient c t * t) *
    Real.sin (kappa * balancedCanonicalTubeWidth kappa / 2)
  let R := balancedBadCoreRadius kappa S ‖z‖ (balancedCanonicalTubeWidth kappa)
  have hv0 := balancedStripVarianceFloor_le hkappa hc0 hc1 heta ht z htime
  have hv := ouPosteriorVariance_pos hc0 ht.2
  have hvc := ouPosteriorVariance_le_c hc0.le ht
  have hR := scale_le_balancedBadCoreRadius hkappa hS (norm_nonneg z)
    (balancedCanonicalTubeWidth_pos hkappa).le
  have hlambda : 0 ≤ lambda := by
    dsimp [lambda]
    exact mul_nonneg (Real.sqrt_nonneg _)
      (sin_canonicalTubeWidth_pos hkappa).le
  have hsep : q * (1 + ‖z‖) ≤ lambda * R := by
    calc
      q * (1 + ‖z‖) ≤ (lambda * S) * (1 + ‖z‖) := by gcongr
      _ = lambda * (S * (1 + ‖z‖)) := by ring
      _ ≤ lambda * R := mul_le_mul_of_nonneg_left (by simpa [R] using hR) hlambda
  have hsep0 : 0 ≤ q * (1 + ‖z‖) := by positivity
  have hlambdaR0 : 0 ≤ lambda * R := mul_nonneg hlambda (balancedBadCoreRadius_nonneg _ _ _ _)
  have hsq := (sq_le_sq₀ hsep0 hlambdaR0).2 hsep
  have hqarg : q ^ 2 * ‖z‖ ^ 2 / 4 ≤ (lambda * R / 2) ^ 2 := by
    have hnorm := norm_nonneg z
    nlinarith [sq_nonneg (q * (1 + ‖z‖)), sq_nonneg (q * ‖z‖)]
  have hpref : (2 * Real.pi * ouPosteriorVariance c t)⁻¹ ≤
      (2 * Real.pi * balancedStripVarianceFloor c)⁻¹ :=
    (inv_le_inv₀
      (mul_pos (mul_pos (by norm_num) Real.pi_pos) hv)
      (mul_pos (mul_pos (by norm_num) Real.pi_pos)
        (balancedStripVarianceFloor_pos hc0 hc1))).2
      (mul_le_mul_of_nonneg_left hv0 (by positivity))
  have hexponent :
      -((lambda * R / 2) ^ 2) / (2 * ouPosteriorVariance c t) ≤
        -(q ^ 2 / (8 * c)) * ‖z‖ ^ 2 := by
    have hden : 2 * ouPosteriorVariance c t ≤ 2 * c := by linarith
    have hratio : (q ^ 2 * ‖z‖ ^ 2 / 4) / (2 * c) ≤
        (lambda * R / 2) ^ 2 / (2 * ouPosteriorVariance c t) := by
      calc
        (q ^ 2 * ‖z‖ ^ 2 / 4) / (2 * c) ≤
            (lambda * R / 2) ^ 2 / (2 * c) := by gcongr
        _ ≤ (lambda * R / 2) ^ 2 /
            (2 * ouPosteriorVariance c t) := by
          exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
    have heq : (q ^ 2 * ‖z‖ ^ 2 / 4) / (2 * c) =
        (q ^ 2 / (8 * c)) * ‖z‖ ^ 2 := by
      field_simp [ne_of_gt hc0]
      ring
    calc
      -((lambda * R / 2) ^ 2) / (2 * ouPosteriorVariance c t) =
          -((lambda * R / 2) ^ 2 /
            (2 * ouPosteriorVariance c t)) := by ring
      _ ≤ -((q ^ 2 * ‖z‖ ^ 2 / 4) / (2 * c)) := neg_le_neg hratio
      _ = -(q ^ 2 / (8 * c)) * ‖z‖ ^ 2 := by rw [heq]; ring
  unfold posteriorKernelReal
  dsimp [lambda, R] at *
  have hM := standardGaussianProductNormFirstMoment_nonneg
  have hmain := mul_le_mul_of_nonneg_right
    (mul_le_mul hpref (Real.exp_le_exp.mpr hexponent)
      (Real.exp_pos _).le
      (inv_nonneg.mpr (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
        (balancedStripVarianceFloor_pos hc0 hc1).le))) hM
  simpa [mul_assoc, mul_left_comm, mul_comm] using hmain

theorem balancedStripBadRadialCoefficient_nonneg
    {kappa c S w : ℝ} (hkappa : 0 < kappa) (hc0 : 0 < c)
    (hc1 : c < 1) (hS : 0 ≤ S) (hw : 0 ≤ w) :
    0 ≤ balancedStripBadRadialCoefficient kappa c S w := by
  unfold balancedStripBadRadialCoefficient
  exact mul_nonneg
    (inv_nonneg.mpr (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
      (balancedStripVarianceFloor_pos hc0 hc1).le))
    (remoteProfileLinearCoefficient_nonneg hkappa hS hw)

/-- Uniform radial estimate for the displayed all-integer remote-tail term in
the genuine strip quotient. -/
theorem stripBadFactoredNumerator_le_radial
    {kappa c eta t S w : ℝ} (hkappa : 0 < kappa) (hc0 : 0 < c)
    (hc1 : c < 1) (heta : 0 < eta) (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (z : ℝ × ℝ)
    (htime : |t - contractedBalanceTime c| ≤
      balancedStripTimeRadius kappa c eta z)
    (hS : 0 ≤ S) (hw : 0 ≤ w) (hw4 : w ≤ 4) :
    (2 * Real.pi * ouPosteriorVariance c t)⁻¹ *
        (Real.exp (-(positiveCausticRadiusSq kappa
          (balancedRemoteCausticIndex kappa S ‖z‖) - w) / 2) *
          ∑' n : ℕ, remoteTubeFirstMomentProfile kappa
            (positiveCausticRadiusSq kappa
              (balancedRemoteCausticIndex kappa S ‖z‖)) w n) ≤
      balancedStripBadRadialCoefficient kappa c S w * (1 + ‖z‖) *
        Real.exp (-(S ^ 2 / 2) * ‖z‖ ^ 2) := by
  have hv0 := balancedStripVarianceFloor_le hkappa hc0 hc1 heta ht z htime
  have hv := ouPosteriorVariance_pos hc0 ht.2
  have hpref : (2 * Real.pi * ouPosteriorVariance c t)⁻¹ ≤
      (2 * Real.pi * balancedStripVarianceFloor c)⁻¹ :=
    (inv_le_inv₀
      (mul_pos (mul_pos (by norm_num) Real.pi_pos) hv)
      (mul_pos (mul_pos (by norm_num) Real.pi_pos)
        (balancedStripVarianceFloor_pos hc0 hc1))).2
      (mul_le_mul_of_nonneg_left hv0 (by positivity))
  have hlead := remoteTubeLeadingExp_le_targetGaussian
    (kappa := kappa) (S := S) (rho := ‖z‖) (w := w) hkappa hw4
  have htarget : Real.exp (-(S ^ 2 * (1 + ‖z‖) ^ 2) / 2) ≤
      Real.exp (-(S ^ 2 / 2) * ‖z‖ ^ 2) := by
    rw [Real.exp_le_exp]
    have hz := norm_nonneg z
    nlinarith [sq_nonneg S]
  have hprofile := remoteTubeProfile_tsum_le_linear
    hkappa hS (norm_nonneg z) hw
  have hprofile0 : 0 ≤ ∑' n : ℕ, remoteTubeFirstMomentProfile kappa
      (positiveCausticRadiusSq kappa
        (balancedRemoteCausticIndex kappa S ‖z‖)) w n :=
    tsum_nonneg fun n => by
      unfold remoteTubeFirstMomentProfile
      positivity
  have hP0 : 0 ≤ remoteProfileLinearCoefficient kappa S w :=
    remoteProfileLinearCoefficient_nonneg hkappa hS hw
  have hr1 : 0 ≤ 1 + ‖z‖ := by positivity
  have hleft1 :
      Real.exp (-(positiveCausticRadiusSq kappa
          (balancedRemoteCausticIndex kappa S ‖z‖) - w) / 2) *
        (∑' n : ℕ, remoteTubeFirstMomentProfile kappa
          (positiveCausticRadiusSq kappa
            (balancedRemoteCausticIndex kappa S ‖z‖)) w n) ≤
      Real.exp (-(S ^ 2 / 2) * ‖z‖ ^ 2) *
        (remoteProfileLinearCoefficient kappa S w * (1 + ‖z‖)) := by
    calc
      _ ≤ Real.exp (-(S ^ 2 * (1 + ‖z‖) ^ 2) / 2) *
          (∑' n : ℕ, remoteTubeFirstMomentProfile kappa
            (positiveCausticRadiusSq kappa
              (balancedRemoteCausticIndex kappa S ‖z‖)) w n) := by
        exact mul_le_mul_of_nonneg_right hlead hprofile0
      _ ≤ Real.exp (-(S ^ 2 / 2) * ‖z‖ ^ 2) *
          (remoteProfileLinearCoefficient kappa S w * (1 + ‖z‖)) :=
        mul_le_mul htarget hprofile (by positivity)
          (Real.exp_pos _).le
  have hmain := mul_le_mul hpref hleft1 (by positivity)
    (inv_nonneg.mpr (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
      (balancedStripVarianceFloor_pos hc0 hc1).le))
  unfold balancedStripBadRadialCoefficient
  simpa [mul_assoc, mul_left_comm, mul_comm] using hmain

end

end VPSP.RadialTwistBalancedStripRadialNumerator

#print axioms VPSP.RadialTwistBalancedStripRadialNumerator.remoteTubeProfile_tsum_le_linear
#print axioms VPSP.RadialTwistBalancedStripRadialNumerator.stripGoodNumerator_le_radial
#print axioms VPSP.RadialTwistBalancedStripRadialNumerator.stripBadFactoredNumerator_le_radial
