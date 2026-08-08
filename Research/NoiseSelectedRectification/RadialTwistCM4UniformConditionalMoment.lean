import Research.NoiseSelectedRectification.RadialTwistCM4RelativeRegimeCover
import Research.NoiseSelectedRectification.RadialTwistNearBalanceLinearMoment

/-!
# CM4: compact preterminal uniform conditional moment

The physical compact cylinder is split by a fixed positive coercivity gap.
The far branch uses CM2; its complement automatically satisfies the
dimensionless actual-time transition condition and uses the new fresh-root
bound.  All witnesses are selected before time and observation.
-/

namespace VPSP.RadialTwistCM4UniformConditionalMoment

open Set
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedCoercivity
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistPosteriorVelocityGrowth
open VPSP.RadialTwistOUOffBalanceConditionalMoment
open VPSP.RadialTwistCM4RelativeRegimeCover
open VPSP.RadialTwistNearBalanceLinearMoment

noncomputable section

theorem relativeTransitionThreshold_le_half
    {kappa : ℝ} (hkappa : 0 < kappa) :
    relativeTransitionThreshold kappa ≤ 1 / 2 := by
  let C := 1 + (4 + 3 * Real.pi / kappa) / 4
  have htail : 1 ≤ (4 + 3 * Real.pi / kappa) / 4 := by
    have hpi : 0 ≤ 3 * Real.pi / kappa := by positivity
    nlinarith
  have hC : 2 ≤ C := by dsimp [C]; linarith
  have hCpos : 0 < C := (by norm_num : (0 : ℝ) < 2).trans_le hC
  unfold relativeTransitionThreshold
  change C⁻¹ ≤ 1 / 2
  simpa only [one_div] using
    (inv_le_inv₀ hCpos (by norm_num : (0 : ℝ) < 2)).2 hC

theorem retainedScale_cMax_le
    {c cMax : ℝ} (hcCMax : c ≤ cMax) :
    Real.sqrt (1 - cMax) ≤ ouRetainedScale c := by
  unfold ouRetainedScale
  exact Real.sqrt_le_sqrt (by linarith)

/-- A concrete slope satisfying the CM2 Gaussian exponent slack. -/
def cm4OffBalanceSlope (cMax delta : ℝ) : ℝ :=
  4 + 64 * cMax / delta ^ 2

theorem cm4OffBalanceSlope_ge_four
    {cMax delta : ℝ} (hcMax : 0 ≤ cMax) :
    4 ≤ cm4OffBalanceSlope cMax delta := by
  unfold cm4OffBalanceSlope
  exact le_add_of_nonneg_right (by positivity)

theorem cm4OffBalanceSlope_slack
    {cMax delta : ℝ} (hcMax : 0 < cMax) (hdelta : 0 < delta) :
    2 / delta ^ 2 <
      cm4OffBalanceSlope cMax delta ^ 2 / (32 * cMax) := by
  let x := 64 * cMax / delta ^ 2
  have hx : 0 < x := by dsimp [x]; positivity
  have hs : cm4OffBalanceSlope cMax delta = 4 + x := by
    rfl
  have hprod : 256 * cMax / delta ^ 2 <
      cm4OffBalanceSlope cMax delta ^ 2 := by
    rw [hs]
    rw [show 256 * cMax / delta ^ 2 = 4 * x by dsimp [x]; ring]
    nlinarith [sq_nonneg x]
  apply (lt_div_iff₀ (by positivity : 0 < 32 * cMax)).2
  calc
    2 / delta ^ 2 * (32 * cMax) = 64 * cMax / delta ^ 2 := by ring
    _ < 256 * cMax / delta ^ 2 := by
      have hratio : 0 < cMax / delta ^ 2 := by positivity
      calc
        64 * cMax / delta ^ 2 = 64 * (cMax / delta ^ 2) := by ring
        _ < 256 * (cMax / delta ^ 2) :=
          mul_lt_mul_of_pos_right (by norm_num) hratio
        _ = 256 * cMax / delta ^ 2 := by ring
    _ < cm4OffBalanceSlope cMax delta ^ 2 := hprod

/-- **CM4 (compact preterminal form).**  For fixed twist and every compact
positive-noise cylinder bounded away from `t=1`, the genuine posterior
conditional source first moment has one linear bound, uniform in `c,t,z`.
The theorem deliberately makes no terminal endpoint claim. -/
theorem exists_compact_preterminal_linear_posteriorConditionalFirstMoment_bound
    {kappa cMin cMax T : ℝ}
    (hkappa : 0 < kappa) (hcMin : 0 < cMin)
    (hcMinMax : cMin ≤ cMax) (hcMax1 : cMax < 1)
    (hT0 : 0 ≤ T) (hT : T < 1) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ (c t : ℝ) (z : ℝ × ℝ), cMin ≤ c → c ≤ cMax →
        0 ≤ t → t ≤ T →
        posteriorConditionalFirstMoment kappa c t z ≤ A + B * ‖z‖ := by
  let theta := relativeTransitionThreshold kappa
  let phaseLower := Real.sqrt (1 - cMax)
  let delta := theta * phaseLower
  let slope := cm4OffBalanceSlope cMax delta
  have hcMax : 0 < cMax := hcMin.trans_le hcMinMax
  have htheta : 0 < theta := by
    simpa [theta] using relativeTransitionThreshold_pos hkappa
  have hthetaHalf : theta ≤ 1 / 2 := by
    simpa [theta] using relativeTransitionThreshold_le_half hkappa
  have hthetaQuad : theta ^ 2 *
      (1 + (4 + 3 * Real.pi / kappa) / 4) ≤ 1 := by
    simpa [theta] using relativeTransitionThreshold_quadratic hkappa
  have hphaseLower : 0 < phaseLower := by
    dsimp [phaseLower]
    exact Real.sqrt_pos.2 (sub_pos.mpr hcMax1)
  have hdelta : 0 < delta := by dsimp [delta]; positivity
  have hslope : 4 ≤ slope := by
    simpa [slope] using cm4OffBalanceSlope_ge_four hcMax.le
  have hslack : 2 / delta ^ 2 < slope ^ 2 / (32 * cMax) := by
    simpa [slope] using cm4OffBalanceSlope_slack hcMax hdelta
  obtain ⟨Afar, Bfar, hAfar, hBfar, hfar⟩ :=
    exists_compact_linear_posteriorConditionalFirstMoment_bound
      hcMin hcMax1.le hT (abs_nonneg kappa) hdelta hslope hslack
  obtain ⟨S, Anear, Bnear, hS, hAnear, hBnear, hnear⟩ :=
    exists_nearBalance_linear_posteriorConditionalFirstMoment_bound
      hkappa hphaseLower hcMin hcMinMax hcMax1.le hT0 hT htheta.le
      hthetaHalf hthetaQuad
  let A := max Afar Anear
  let B := max Bfar Bnear
  refine ⟨A, B, ?_, ?_, ?_⟩
  · exact hAfar.trans (le_max_left _ _)
  · exact hBfar.trans (le_max_left _ _)
  · intro c t z hcMinC hcCMax ht0 htT
    have hc0 : 0 ≤ c := (hcMin.trans_le hcMinC).le
    have hphase : phaseLower ≤ contractedIdentityCoefficient c t + t := by
      calc
        phaseLower ≤ ouRetainedScale c := by
          dsimp [phaseLower]
          exact retainedScale_cMax_le hcCMax
        _ ≤ contractedIdentityCoefficient c t + t :=
          retainedScale_le_phaseCoefficient hc0 ht0
    rcases le_total delta |contractedIdentityCoefficient c t - t| with hgap | hgap
    · have hbound := hfar kappa c t z le_rfl hcMinC hcCMax
        ht0 htT hgap
      calc
        posteriorConditionalFirstMoment kappa c t z ≤
            Afar + Bfar * ‖z‖ := hbound
        _ ≤ A + B * ‖z‖ := by
          exact add_le_add (le_max_left _ _)
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg z))
    · have hrelative : |contractedIdentityCoefficient c t - t| ≤
          theta * (contractedIdentityCoefficient c t + t) := by
        calc
          |contractedIdentityCoefficient c t - t| ≤ delta := hgap
          _ = theta * phaseLower := by rfl
          _ ≤ theta * (contractedIdentityCoefficient c t + t) :=
            mul_le_mul_of_nonneg_left hphase htheta.le
      have hbound := hnear c t z hcMinC hcCMax ht0 htT hphase hrelative
      calc
        posteriorConditionalFirstMoment kappa c t z ≤
            Anear + Bnear * ‖z‖ := hbound
        _ ≤ A + B * ‖z‖ := by
          exact add_le_add (le_max_right _ _)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg z))

end

end VPSP.RadialTwistCM4UniformConditionalMoment

#print axioms VPSP.RadialTwistCM4UniformConditionalMoment.exists_compact_preterminal_linear_posteriorConditionalFirstMoment_bound
