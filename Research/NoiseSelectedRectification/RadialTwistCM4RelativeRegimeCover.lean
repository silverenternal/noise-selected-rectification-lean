import Research.NoiseSelectedRectification.RadialTwistNearBalanceDenominator
import Research.NoiseSelectedRectification.RadialTwistOUOffBalanceConditionalMoment

/-!
# A uniform relative-gap cover for CM4

The first CM4 patch attempted to cover the balance surface by a fixed
off-balance gap and a target-dependent time strip.  The formal obstruction
shows that this union is not uniform in the observation.  The correct split
is dimensionless: compare the coercivity gap with the *sum* phase coefficient.

For fixed positive refresh `c`, the sum phase is bounded below by the retained
OU scale.  Consequently a fixed positive gap and a relative near-balance
region cover every physical time, uniformly in the observation.  This is a
geometric cover theorem only; the transition numerator estimate remains a
separate analytic obligation.
-/

namespace VPSP.RadialTwistCM4RelativeRegimeCover

open Set
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedCoercivity

noncomputable section

/-- A canonical dimensionless threshold for the near-balance phase-root
construction.  Its deliberately non-sharp form makes the quadratic valley
criterion immediate and leaves room for later optimization. -/
def relativeTransitionThreshold (kappa : ℝ) : ℝ :=
  (1 + (4 + 3 * Real.pi / kappa) / 4)⁻¹

theorem relativeTransitionThreshold_pos
    {kappa : ℝ} (hkappa : 0 < kappa) :
    0 < relativeTransitionThreshold kappa := by
  unfold relativeTransitionThreshold
  positivity

/-- The canonical threshold satisfies the exact dimensionless condition used
by the fresh actual-time preimage and denominator theorems. -/
theorem relativeTransitionThreshold_quadratic
    {kappa : ℝ} (hkappa : 0 < kappa) :
    relativeTransitionThreshold kappa ^ 2 *
        (1 + (4 + 3 * Real.pi / kappa) / 4) ≤ 1 := by
  let C := 1 + (4 + 3 * Real.pi / kappa) / 4
  have hC1 : 1 ≤ C := by
    dsimp [C]
    have hnonneg : 0 ≤ (4 + 3 * Real.pi / kappa) / 4 := by positivity
    linarith
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) hC1
  have hInv : C⁻¹ ≤ 1 := by
    rw [inv_le_one₀ hC]
    exact hC1
  change C⁻¹ ^ 2 * C ≤ 1
  calc
    C⁻¹ ^ 2 * C = C⁻¹ := by field_simp
    _ ≤ 1 := hInv

/-- On the physical time interval, the sum phase coefficient is uniformly
bounded below by the retained OU scale.  This is the algebraic fact that turns
the relative transition criterion into a fixed-gap cover. -/
theorem retainedScale_le_phaseCoefficient
    {c t : ℝ} (hc0 : 0 ≤ c) (ht0 : 0 ≤ t) :
    ouRetainedScale c ≤ contractedIdentityCoefficient c t + t := by
  have ha0 : 0 ≤ ouRetainedScale c := by
    unfold ouRetainedScale
    positivity
  have ha1 : ouRetainedScale c ≤ 1 := by
    unfold ouRetainedScale
    rw [Real.sqrt_le_one]
    linarith
  unfold contractedIdentityCoefficient
  nlinarith

/-- For any positive relative threshold, the fixed off-balance region with
gap `theta * sqrt(1-c)` and the relative near-balance region cover every
physical time.  No target-dependent radius occurs. -/
theorem fixedGap_or_relativeNearBalance
    {c t theta : ℝ} (hc0 : 0 ≤ c)
    (ht0 : 0 ≤ t) (htheta : 0 < theta) :
    theta * ouRetainedScale c ≤
        |contractedIdentityCoefficient c t - t| ∨
      |contractedIdentityCoefficient c t - t| ≤
        theta * (contractedIdentityCoefficient c t + t) := by
  have hphase := retainedScale_le_phaseCoefficient hc0 ht0
  rcases le_total (theta * ouRetainedScale c)
      |contractedIdentityCoefficient c t - t| with hfar | hnear
  · exact Or.inl hfar
  · exact Or.inr (hnear.trans
      (mul_le_mul_of_nonneg_left hphase htheta.le))

/-- Canonical uniform CM4 parameter selection.  The witnesses are chosen
before time and observation.  The first branch is exactly the fixed positive
gap expected by CM2; the second is exactly the relative-gap hypothesis of the
fresh phase-selected transition denominator. -/
theorem exists_uniform_CM4_relative_regime_cover
    {kappa c : ℝ} (hkappa : 0 < kappa) (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∃ theta delta : ℝ,
      0 < theta ∧ 0 < delta ∧
      theta ^ 2 * (1 + (4 + 3 * Real.pi / kappa) / 4) ≤ 1 ∧
      ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
        delta ≤ |contractedIdentityCoefficient c t - t| ∨
        |contractedIdentityCoefficient c t - t| ≤
          theta * (contractedIdentityCoefficient c t + t) := by
  let theta := relativeTransitionThreshold kappa
  let delta := theta * ouRetainedScale c
  have htheta : 0 < theta := by
    simpa [theta] using relativeTransitionThreshold_pos hkappa
  have hscale : 0 < ouRetainedScale c := by
    unfold ouRetainedScale
    exact Real.sqrt_pos.2 (sub_pos.mpr hc1)
  refine ⟨theta, delta, htheta, mul_pos htheta hscale, ?_, ?_⟩
  · simpa [theta] using relativeTransitionThreshold_quadratic hkappa
  · intro t ht
    simpa [delta] using
      fixedGap_or_relativeNearBalance hc0 ht.1 htheta

end

end VPSP.RadialTwistCM4RelativeRegimeCover

#print axioms VPSP.RadialTwistCM4RelativeRegimeCover.relativeTransitionThreshold_quadratic
#print axioms VPSP.RadialTwistCM4RelativeRegimeCover.fixedGap_or_relativeNearBalance
#print axioms VPSP.RadialTwistCM4RelativeRegimeCover.exists_uniform_CM4_relative_regime_cover
