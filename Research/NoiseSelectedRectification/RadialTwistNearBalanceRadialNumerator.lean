import Research.NoiseSelectedRectification.RadialTwistBalancedStripRadialNumerator
import Research.NoiseSelectedRectification.RadialTwistNearBalanceQuotient

/-!
# Compact-uniform radial numerator bounds in the transition regime

On a compact preterminal time box, the posterior variance has a fixed positive
floor.  The good phase and all-integer remote phase can therefore be bounded by
radial Gaussians without using a transported balance-strip root.
-/

namespace VPSP.RadialTwistNearBalanceRadialNumerator

open Set
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedCoercivity
open VPSP.RadialTwistCausticRadiusSummability
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus
open VPSP.RadialTwistBalancedRemoteTubeCutoff
open VPSP.RadialTwistBalancedAllIntegerBadTail
open VPSP.RadialTwistBalancedStripParameterSelection
open VPSP.RadialTwistBalancedStripRadialDenominator
open VPSP.RadialTwistBalancedStripRadialNumerator
open VPSP.RadialTwistNearBalanceQuotient
open VPSP.OUPosteriorBoundaryLayer

noncomputable section

def transitionVarianceFloor (cMin T : ℝ) : ℝ :=
  (1 - T) ^ 2 * cMin

def transitionBadRadialCoefficient (kappa cMin T S w : ℝ) : ℝ :=
  (2 * Real.pi * transitionVarianceFloor cMin T)⁻¹ *
    remoteProfileLinearCoefficient kappa S w

theorem transitionVarianceFloor_pos
    {cMin T : ℝ} (hcMin : 0 < cMin) (hT : T < 1) :
    0 < transitionVarianceFloor cMin T := by
  unfold transitionVarianceFloor
  positivity

theorem transitionVarianceFloor_le
    {cMin c t T : ℝ} (hcMin : 0 < cMin) (hcMinC : cMin ≤ c)
    (htT : t ≤ T) (hT : T < 1) :
    transitionVarianceFloor cMin T ≤ ouPosteriorVariance c t := by
  have hgap : 0 < 1 - T := sub_pos.mpr hT
  have hgapLe : 1 - T ≤ 1 - t := sub_le_sub_left htT 1
  have ht1 : t < 1 := htT.trans_lt hT
  have hsq : (1 - T) ^ 2 ≤ (1 - t) ^ 2 := by
    exact (sq_le_sq₀ hgap.le (sub_pos.mpr ht1).le).2 hgapLe
  unfold transitionVarianceFloor ouPosteriorVariance
  calc
    (1 - T) ^ 2 * cMin ≤ (1 - t) ^ 2 * cMin :=
      mul_le_mul_of_nonneg_right hsq hcMin.le
    _ ≤ (1 - t) ^ 2 * c :=
      mul_le_mul_of_nonneg_left hcMinC (sq_nonneg _)

theorem transitionBadRadialCoefficient_nonneg
    {kappa cMin T S w : ℝ} (hkappa : 0 < kappa)
    (hcMin : 0 < cMin) (hT : T < 1) (hS : 0 ≤ S) (hw : 0 ≤ w) :
    0 ≤ transitionBadRadialCoefficient kappa cMin T S w := by
  unfold transitionBadRadialCoefficient
  exact mul_nonneg (inv_nonneg.mpr (by
    positivity [transitionVarianceFloor_pos hcMin hT]))
    (remoteProfileLinearCoefficient_nonneg hkappa hS hw)

/-- Compact-uniform Gaussian estimate for the retained good phase. -/
theorem transitionGoodNumerator_le_radial
    {kappa cMin c cMax t T S q : ℝ}
    (hkappa : 0 < kappa) (hcMin : 0 < cMin) (hcMinC : cMin ≤ c)
    (hcCMax : c ≤ cMax) (ht0 : 0 ≤ t) (htT : t ≤ T) (hT : T < 1)
    (z : ℝ × ℝ) (w : ℝ) (hw0 : 0 ≤ w)
    (hcover : kappa * w ≤ Real.pi) (hS : 0 ≤ S) (hq : 0 ≤ q)
    (hstrength : q ≤
      Real.sqrt (2 * contractedIdentityCoefficient c t * t) *
        Real.sin (kappa * w / 2) * S) :
    posteriorKernelReal c t
        ((Real.sqrt (2 * contractedIdentityCoefficient c t * t) *
          Real.sin (kappa * w / 2) *
          balancedBadCoreRadius kappa S ‖z‖ w / 2) ^ 2) *
        standardGaussianProductNormFirstMoment ≤
      (2 * Real.pi * transitionVarianceFloor cMin T)⁻¹ *
        standardGaussianProductNormFirstMoment *
        Real.exp (-(q ^ 2 / (8 * cMax)) * ‖z‖ ^ 2) := by
  let lambda := Real.sqrt (2 * contractedIdentityCoefficient c t * t) *
    Real.sin (kappa * w / 2)
  let R := balancedBadCoreRadius kappa S ‖z‖ w
  have hc : 0 < c := hcMin.trans_le hcMinC
  have hcMax : 0 < cMax := hc.trans_le hcCMax
  have ht1 : t < 1 := htT.trans_lt hT
  have hv0 := transitionVarianceFloor_le hcMin hcMinC htT hT
  have hv := ouPosteriorVariance_pos hc ht1
  have hvc : ouPosteriorVariance c t ≤ cMax := by
    exact (ouPosteriorVariance_le_c hc.le ⟨ht0, ht1⟩).trans hcCMax
  have hR := scale_le_balancedBadCoreRadius
    (kappa := kappa) hkappa hS (norm_nonneg z) hw0
  have hlambda : 0 ≤ lambda := by
    dsimp [lambda]
    exact mul_nonneg (Real.sqrt_nonneg _)
      (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by linarith [Real.pi_pos]))
  have hsep : q * (1 + ‖z‖) ≤ lambda * R := by
    calc
      q * (1 + ‖z‖) ≤ (lambda * S) * (1 + ‖z‖) := by gcongr
      _ = lambda * (S * (1 + ‖z‖)) := by ring
      _ ≤ lambda * R := mul_le_mul_of_nonneg_left (by simpa [R] using hR) hlambda
  have hqarg : q ^ 2 * ‖z‖ ^ 2 / 4 ≤ (lambda * R / 2) ^ 2 := by
    have hqr : q * ‖z‖ ≤ lambda * R := by
      calc
        q * ‖z‖ ≤ q * (1 + ‖z‖) := by nlinarith
        _ ≤ lambda * R := hsep
    have hqr0 : 0 ≤ q * ‖z‖ := by positivity
    have hlambdaR0 : 0 ≤ lambda * R :=
      mul_nonneg hlambda (balancedBadCoreRadius_nonneg _ _ _ _)
    have hsquare := (sq_le_sq₀ hqr0 hlambdaR0).2 hqr
    calc
      q ^ 2 * ‖z‖ ^ 2 / 4 = (q * ‖z‖) ^ 2 / 4 := by ring
      _ ≤ (lambda * R) ^ 2 / 4 := by gcongr
      _ = (lambda * R / 2) ^ 2 := by ring
  have hpref : (2 * Real.pi * ouPosteriorVariance c t)⁻¹ ≤
      (2 * Real.pi * transitionVarianceFloor cMin T)⁻¹ :=
    (inv_le_inv₀
      (mul_pos (mul_pos (by norm_num) Real.pi_pos) hv)
      (mul_pos (mul_pos (by norm_num) Real.pi_pos)
        (transitionVarianceFloor_pos hcMin hT))).2
      (mul_le_mul_of_nonneg_left hv0 (by positivity))
  have hexponent :
      -((lambda * R / 2) ^ 2) / (2 * ouPosteriorVariance c t) ≤
        -(q ^ 2 / (8 * cMax)) * ‖z‖ ^ 2 := by
    have hden : 2 * ouPosteriorVariance c t ≤ 2 * cMax := by linarith
    have hratio : (q ^ 2 * ‖z‖ ^ 2 / 4) / (2 * cMax) ≤
        (lambda * R / 2) ^ 2 / (2 * ouPosteriorVariance c t) := by
      calc
        (q ^ 2 * ‖z‖ ^ 2 / 4) / (2 * cMax) ≤
            (lambda * R / 2) ^ 2 / (2 * cMax) := by gcongr
        _ ≤ (lambda * R / 2) ^ 2 /
            (2 * ouPosteriorVariance c t) := by
          exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
    have heq : (q ^ 2 * ‖z‖ ^ 2 / 4) / (2 * cMax) =
        (q ^ 2 / (8 * cMax)) * ‖z‖ ^ 2 := by
      field_simp [ne_of_gt hcMax]
      ring
    calc
      -((lambda * R / 2) ^ 2) / (2 * ouPosteriorVariance c t) =
          -((lambda * R / 2) ^ 2 /
            (2 * ouPosteriorVariance c t)) := by ring
      _ ≤ -((q ^ 2 * ‖z‖ ^ 2 / 4) / (2 * cMax)) := neg_le_neg hratio
      _ = -(q ^ 2 / (8 * cMax)) * ‖z‖ ^ 2 := by rw [heq]; ring
  unfold posteriorKernelReal
  dsimp [lambda, R] at *
  have hM := standardGaussianProductNormFirstMoment_nonneg
  have hmain := mul_le_mul_of_nonneg_right
    (mul_le_mul hpref (Real.exp_le_exp.mpr hexponent)
      (Real.exp_pos _).le
      (inv_nonneg.mpr (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
        (transitionVarianceFloor_pos hcMin hT).le))) hM
  simpa [mul_assoc, mul_left_comm, mul_comm] using hmain

/-- Compact-uniform radial estimate for the factored remote phase. -/
theorem transitionBadFactoredNumerator_le_radial
    {kappa cMin c t T S w : ℝ}
    (hkappa : 0 < kappa) (hcMin : 0 < cMin) (hcMinC : cMin ≤ c)
    (htT : t ≤ T) (hT : T < 1) (z : ℝ × ℝ)
    (hS : 0 ≤ S) (hw : 0 ≤ w) (hw4 : w ≤ 4) :
    (2 * Real.pi * ouPosteriorVariance c t)⁻¹ *
        (Real.exp (-(positiveCausticRadiusSq kappa
          (balancedRemoteCausticIndex kappa S ‖z‖) - w) / 2) *
          ∑' n : ℕ, remoteTubeFirstMomentProfile kappa
            (positiveCausticRadiusSq kappa
              (balancedRemoteCausticIndex kappa S ‖z‖)) w n) ≤
      transitionBadRadialCoefficient kappa cMin T S w * (1 + ‖z‖) *
        Real.exp (-(S ^ 2 / 2) * ‖z‖ ^ 2) := by
  have hc : 0 < c := hcMin.trans_le hcMinC
  have ht1 : t < 1 := htT.trans_lt hT
  have hv0 := transitionVarianceFloor_le hcMin hcMinC htT hT
  have hv := ouPosteriorVariance_pos hc ht1
  have hpref : (2 * Real.pi * ouPosteriorVariance c t)⁻¹ ≤
      (2 * Real.pi * transitionVarianceFloor cMin T)⁻¹ :=
    (inv_le_inv₀
      (mul_pos (mul_pos (by norm_num) Real.pi_pos) hv)
      (mul_pos (mul_pos (by norm_num) Real.pi_pos)
        (transitionVarianceFloor_pos hcMin hT))).2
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
    tsum_nonneg fun n => by unfold remoteTubeFirstMomentProfile; positivity
  have hleft :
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
              (balancedRemoteCausticIndex kappa S ‖z‖)) w n) :=
        mul_le_mul_of_nonneg_right hlead hprofile0
      _ ≤ Real.exp (-(S ^ 2 / 2) * ‖z‖ ^ 2) *
          (remoteProfileLinearCoefficient kappa S w * (1 + ‖z‖)) :=
        mul_le_mul htarget hprofile (by positivity) (Real.exp_pos _).le
  have hmain := mul_le_mul hpref hleft (by positivity)
    (inv_nonneg.mpr (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
      (transitionVarianceFloor_pos hcMin hT).le))
  unfold transitionBadRadialCoefficient
  simpa [mul_assoc, mul_left_comm, mul_comm] using hmain

end

end VPSP.RadialTwistNearBalanceRadialNumerator

#print axioms VPSP.RadialTwistNearBalanceRadialNumerator.transitionGoodNumerator_le_radial
#print axioms VPSP.RadialTwistNearBalanceRadialNumerator.transitionBadFactoredNumerator_le_radial
