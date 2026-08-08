import Research.NoiseSelectedRectification.RadialTwistBalancedAllIntegerBadTail
import Research.NoiseSelectedRectification.RadialTwistBalancedStripDenominator

/-!
# Genuine conditional-moment quotient on the balance strip

This module combines the time-uniform denominator with the same exhaustive
core/good/all-integer-bad split at every physical time in the strip.  The bad
outer integral is reduced to the shifted positive Gaussian tube tail; all
earlier and negative phases are absorbed by the explicit core.
-/

namespace VPSP.RadialTwistBalancedStripQuotient

open Set MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistCausticRadiusSummability
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedCoercivity
open VPSP.RadialTwistOUContractedBalanceTime
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus
open VPSP.RadialTwistPosteriorVelocityGrowth
open VPSP.RadialTwistBalancedGoodPhaseNumerator
open VPSP.RadialTwistBalancedFinalQuotient
open VPSP.RadialTwistBalancedBadTubeMass
open VPSP.RadialTwistBalancedRemoteTubeCutoff
open VPSP.RadialTwistBalancedAllIntegerBadTail
open VPSP.RadialTwistBalancedStripDenominator
open VPSP.OUPosteriorBoundaryLayer

noncomputable section

def stripAllIntegerBadSourceFirstMoment
    (kappa c t w R : ℝ) (z : ℝ × ℝ) : ℝ :=
  ∫ x in allIntegerCausticOuterSourceTubes kappa w R,
    ‖x‖ * additiveGaussianKernelReal (ouPosteriorVariance c t)
      (ouContractedInterpolation kappa c t x) z
      ∂standardGaussianMeasure

theorem stripSourceIntegrand_le_core_good_bad
    {kappa c t w R : ℝ} (hkappa : 0 < kappa) (hc : 0 < c)
    (ht : t < 1) (hw : 0 ≤ w) (hwidth : kappa * w ≤ Real.pi)
    (hR : 0 ≤ R) (z x : ℝ × ℝ) :
    let sigma := Real.sin (kappa * w / 2)
    let f := fun y : ℝ × ℝ =>
      ‖y‖ * additiveGaussianKernelReal (ouPosteriorVariance c t)
        (ouContractedInterpolation kappa c t y) z
    f x ≤ R * additiveGaussianKernelReal (ouPosteriorVariance c t)
        (ouContractedInterpolation kappa c t x) z +
      (goodPhaseOuterSourceSet kappa sigma R).indicator f x +
      (allIntegerCausticOuterSourceTubes kappa w R).indicator f x := by
  dsimp
  let K := additiveGaussianKernelReal (ouPosteriorVariance c t)
    (ouContractedInterpolation kappa c t x) z
  have hK : 0 ≤ K := additiveGaussianKernelReal_nonneg
    (ouPosteriorVariance_pos hc ht) _ _
  have hgoodInd : 0 ≤
      (goodPhaseOuterSourceSet kappa (Real.sin (kappa * w / 2)) R).indicator
        (fun y => ‖y‖ * additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation kappa c t y) z) x :=
    (Set.indicator_nonneg
      (fun y _ => mul_nonneg (norm_nonneg y)
        (additiveGaussianKernelReal_nonneg (ouPosteriorVariance_pos hc ht) _ _))) x
  have hbadInd : 0 ≤
      (allIntegerCausticOuterSourceTubes kappa w R).indicator
        (fun y => ‖y‖ * additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation kappa c t y) z) x :=
    (Set.indicator_nonneg
      (fun y _ => mul_nonneg (norm_nonneg y)
        (additiveGaussianKernelReal_nonneg (ouPosteriorVariance_pos hc ht) _ _))) x
  by_cases hinner : ‖x‖ ≤ R
  · have hcore : ‖x‖ * K ≤ R * K :=
      mul_le_mul_of_nonneg_right hinner hK
    linarith
  · have houter : R < ‖x‖ := lt_of_not_ge hinner
    by_cases hbad : x ∈ allIntegerCausticSourceTubes kappa w
    · have hbadOuter : x ∈ allIntegerCausticOuterSourceTubes kappa w R :=
        ⟨hbad, houter⟩
      rw [Set.indicator_of_mem hbadOuter]
      linarith [mul_nonneg hR hK, hgoodInd]
    · have hgood := mem_goodPhaseSourceSet_of_not_mem_allIntegerCausticSourceTubes
        hkappa hw hwidth hbad
      have hgoodOuter : x ∈ goodPhaseOuterSourceSet kappa
          (Real.sin (kappa * w / 2)) R := ⟨hgood, houter⟩
      rw [Set.indicator_of_mem hgoodOuter]
      linarith [mul_nonneg hR hK, hbadInd]

theorem stripPosteriorSourceFirstMoment_le_core_good_bad
    {kappa c t w R : ℝ} (hkappa : 0 < kappa) (hc : 0 < c)
    (ht : t < 1) (hw : 0 ≤ w) (hwidth : kappa * w ≤ Real.pi)
    (hR : 0 ≤ R) (z : ℝ × ℝ) :
    posteriorSourceFirstMoment kappa c t z ≤
      R * posteriorDenominatorReal kappa c t z +
      (∫ x in goodPhaseOuterSourceSet kappa
          (Real.sin (kappa * w / 2)) R,
        ‖x‖ * additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation kappa c t x) z
          ∂standardGaussianMeasure) +
      stripAllIntegerBadSourceFirstMoment kappa c t w R z := by
  let f : (ℝ × ℝ) → ℝ := fun x =>
    ‖x‖ * additiveGaussianKernelReal (ouPosteriorVariance c t)
      (ouContractedInterpolation kappa c t x) z
  let K : (ℝ × ℝ) → ℝ := fun x =>
    additiveGaussianKernelReal (ouPosteriorVariance c t)
      (ouContractedInterpolation kappa c t x) z
  let g := (goodPhaseOuterSourceSet kappa (Real.sin (kappa * w / 2)) R).indicator f
  let b := (allIntegerCausticOuterSourceTubes kappa w R).indicator f
  have hf : Integrable f standardGaussianMeasure := by
    simpa [f] using posteriorSourceFirstMoment_integrable (κ := kappa) hc ht z
  have hK : Integrable K standardGaussianMeasure := by
    exact additiveGaussianKernelReal_integrable_source
      (ouPosteriorVariance_pos hc ht) kappa c t z
  have hg : Integrable g standardGaussianMeasure :=
    hf.indicator (measurableSet_goodPhaseOuterSourceSet _ _ _)
  have hb : Integrable b standardGaussianMeasure :=
    hf.indicator (measurableSet_allIntegerCausticOuterSourceTubes _ _ _)
  have hmajor : Integrable (fun x => R * K x + g x + b x)
      standardGaussianMeasure := (hK.const_mul R).add hg |>.add hb
  have hpoint : ∀ x, f x ≤ R * K x + g x + b x := by
    intro x
    simpa [f, K, g, b] using stripSourceIntegrand_le_core_good_bad
      hkappa hc ht hw hwidth hR z x
  have hD : (∫ x, K x ∂standardGaussianMeasure) =
      posteriorDenominatorReal kappa c t z :=
    (posteriorDenominatorReal_eq_source_integral hc ht z).symm
  unfold posteriorSourceFirstMoment
  change (∫ x, f x ∂standardGaussianMeasure) ≤ _
  calc
    _ ≤ ∫ x, R * K x + g x + b x ∂standardGaussianMeasure :=
      integral_mono_ae hf hmajor (Filter.Eventually.of_forall hpoint)
    _ = ∫ x, (R * K x + g x) + b x ∂standardGaussianMeasure := by rfl
    _ = R * (∫ x, K x ∂standardGaussianMeasure) +
        (∫ x, g x ∂standardGaussianMeasure) +
        ∫ x, b x ∂standardGaussianMeasure := by
      calc
        _ = (∫ x, R * K x + g x ∂standardGaussianMeasure) +
            ∫ x, b x ∂standardGaussianMeasure :=
          integral_add ((hK.const_mul R).add hg) hb
        _ = _ := by rw [integral_add (hK.const_mul R) hg, integral_const_mul]
    _ = _ := by
      rw [hD]
      dsimp [g, b, f, stripAllIntegerBadSourceFirstMoment]
      rw [integral_indicator (measurableSet_goodPhaseOuterSourceSet _ _ _),
        integral_indicator (measurableSet_allIntegerCausticOuterSourceTubes _ _ _)]

theorem stripAllIntegerBadSourceFirstMoment_le_factored
    {kappa c t S rho w : ℝ}
    (hkappa : 0 < kappa) (hc : 0 < c) (ht : t < 1)
    (hS : 0 < S) (hrho : 0 ≤ rho) (hw0 : 0 ≤ w) (hw4 : w ≤ 4)
    (hwidth : 2 * w < 2 * Real.pi / kappa) (z : ℝ × ℝ) :
    stripAllIntegerBadSourceFirstMoment kappa c t w
        (balancedBadCoreRadius kappa S rho w) z ≤
      (2 * Real.pi * ouPosteriorVariance c t)⁻¹ *
        (Real.exp (-(positiveCausticRadiusSq kappa
          (balancedRemoteCausticIndex kappa S rho) - w) / 2) *
          ∑' n : ℕ, remoteTubeFirstMomentProfile kappa
            (positiveCausticRadiusSq kappa
              (balancedRemoteCausticIndex kappa S rho)) w n) := by
  let f : (ℝ × ℝ) → ℝ := fun x =>
    ‖x‖ * additiveGaussianKernelReal (ouPosteriorVariance c t)
      (ouContractedInterpolation kappa c t x) z
  let remote := ⋃ n : ℕ, positiveCausticSourceTube kappa w
    (n + balancedRemoteCausticIndex kappa S rho)
  have hmono :
      (∫ x in allIntegerCausticOuterSourceTubes kappa w
          (balancedBadCoreRadius kappa S rho w), f x ∂standardGaussianMeasure) ≤
        ∫ x in remote, f x ∂standardGaussianMeasure :=
    setIntegral_mono_set
      ((posteriorSourceFirstMoment_integrable (κ := kappa) hc ht z).integrableOn)
      (Filter.Eventually.of_forall fun x => mul_nonneg (norm_nonneg x)
        (additiveGaussianKernelReal_nonneg (ouPosteriorVariance_pos hc ht) _ _))
      (Filter.Eventually.of_forall fun x hx =>
        allIntegerCausticOuterSourceTubes_subset_remotePositive
          hkappa hS hrho hw0 hx)
  have hremote := setIntegral_weighted_norm_iUnion_positiveCausticSourceTube_natAdd_le
    hc ht hkappa hw0 hw4 hwidth z (balancedRemoteCausticIndex kappa S rho)
  have htail := tsum_actualBadTubeFirstMomentUpper_natAdd_le_factored
    hkappa hw0 (balancedRemoteCausticIndex kappa S rho)
  have hv := ouPosteriorVariance_pos hc ht
  have hP : 0 ≤ (2 * Real.pi * ouPosteriorVariance c t)⁻¹ := by positivity
  have hremote' :
      (∫ x in remote, f x ∂standardGaussianMeasure) ≤
        (2 * Real.pi * ouPosteriorVariance c t)⁻¹ *
          ∑' n : ℕ, actualBadTubeFirstMomentUpper kappa w
            (n + balancedRemoteCausticIndex kappa S rho) := by
    simpa [f, remote] using hremote
  unfold stripAllIntegerBadSourceFirstMoment
  exact hmono.trans (hremote'.trans (mul_le_mul_of_nonneg_left htail hP))

/-- Full genuine quotient on the quantitative balance strip. -/
theorem stripPosteriorConditionalFirstMoment_le_remoteFactored
    {kappa c eta t S w : ℝ}
    (hkappa : 0 < kappa) (hc : 0 < c) (hc1 : c < 1)
    (heta : 0 < eta) (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (z : ℝ × ℝ)
    (htime : |t - contractedBalanceTime c| ≤
      balancedStripTimeRadius kappa c eta z)
    (hS : 0 < S) (hw0 : 0 ≤ w) (hw4 : w ≤ 4)
    (hcover : kappa * w ≤ Real.pi)
    (hdisjoint : 2 * w < 2 * Real.pi / kappa)
    (hstrength : 2 ≤
      Real.sqrt (2 * contractedIdentityCoefficient c t * t) *
        Real.sin (kappa * w / 2) * S) :
    posteriorConditionalFirstMoment kappa c t z ≤
      balancedBadCoreRadius kappa S ‖z‖ w +
      (posteriorKernelReal c t
          ((Real.sqrt (2 * contractedIdentityCoefficient c t * t) *
            Real.sin (kappa * w / 2) * balancedBadCoreRadius kappa S ‖z‖ w / 2) ^ 2) *
          standardGaussianProductNormFirstMoment +
        (2 * Real.pi * ouPosteriorVariance c t)⁻¹ *
          (Real.exp (-(positiveCausticRadiusSq kappa
            (balancedRemoteCausticIndex kappa S ‖z‖) - w) / 2) *
            ∑' n : ℕ, remoteTubeFirstMomentProfile kappa
              (positiveCausticRadiusSq kappa
                (balancedRemoteCausticIndex kappa S ‖z‖)) w n)) /
      (balancedStripUniformDenominatorLower kappa c eta z).toReal := by
  let R := balancedBadCoreRadius kappa S ‖z‖ w
  let L := (balancedStripUniformDenominatorLower kappa c eta z).toReal
  let G := posteriorKernelReal c t
      ((Real.sqrt (2 * contractedIdentityCoefficient c t * t) *
        Real.sin (kappa * w / 2) * R / 2) ^ 2) * standardGaussianProductNormFirstMoment
  let B := stripAllIntegerBadSourceFirstMoment kappa c t w R z
  let U := (2 * Real.pi * ouPosteriorVariance c t)⁻¹ *
      (Real.exp (-(positiveCausticRadiusSq kappa
        (balancedRemoteCausticIndex kappa S ‖z‖) - w) / 2) *
        ∑' n : ℕ, remoteTubeFirstMomentProfile kappa
          (positiveCausticRadiusSq kappa
            (balancedRemoteCausticIndex kappa S ‖z‖)) w n)
  have hsigma : 0 ≤ Real.sin (kappa * w / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hlambda : 0 ≤ Real.sqrt (2 * contractedIdentityCoefficient c t * t) *
      Real.sin (kappa * w / 2) := mul_nonneg (Real.sqrt_nonneg _) hsigma
  have hcore := scale_le_balancedBadCoreRadius
    hkappa hS.le (norm_nonneg z) hw0
  have htarget : 2 * ‖z‖ ≤
      Real.sqrt (2 * contractedIdentityCoefficient c t * t) *
        Real.sin (kappa * w / 2) * balancedBadCoreRadius kappa S ‖z‖ w := by
    let lambda := Real.sqrt (2 * contractedIdentityCoefficient c t * t) *
      Real.sin (kappa * w / 2)
    have hstrength' : 2 ≤ lambda * S := by simpa [lambda] using hstrength
    have hlambda' : 0 ≤ lambda := by simpa [lambda] using hlambda
    calc
      2 * ‖z‖ ≤ 2 * (1 + ‖z‖) := by linarith
      _ ≤ (lambda * S) * (1 + ‖z‖) := by gcongr
      _ = lambda * (S * (1 + ‖z‖)) := by ring
      _ ≤ lambda * balancedBadCoreRadius kappa S ‖z‖ w :=
        mul_le_mul_of_nonneg_left hcore hlambda'
      _ = _ := by rfl
  have hM := stripPosteriorSourceFirstMoment_le_core_good_bad
    hkappa hc ht.2 hw0 hcover
      (balancedBadCoreRadius_nonneg kappa S ‖z‖ w) z
  have hGood :
      (∫ x in goodPhaseOuterSourceSet kappa (Real.sin (kappa * w / 2)) R,
        ‖x‖ * additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation kappa c t x) z ∂standardGaussianMeasure) ≤ G := by
    dsimp [G, R]
    exact setIntegral_goodPhaseOuter_weighted_norm_le
      hc hc1.le ht.1 ht.2 hsigma
        (balancedBadCoreRadius_nonneg kappa S ‖z‖ w) z htarget
  have hBad : B ≤ U := by
    dsimp [B, U, R]
    exact stripAllIntegerBadSourceFirstMoment_le_factored
      hkappa hc ht.2 hS (norm_nonneg z) hw0 hw4 hdisjoint z
  have hD := posteriorDenominatorReal_pos (κ := kappa) hc ht.2 z
  have hL := balancedStripUniformDenominatorLower_toReal_pos
    hkappa hc hc1 heta z
  have hLD := balancedStripUniformDenominatorLower_toReal_le
    hkappa hc hc1 heta ht z htime
  have hG : 0 ≤ G := by
    dsimp [G]
    exact mul_nonneg (posteriorKernelReal_pos hc ht.2).le
      standardGaussianProductNormFirstMoment_nonneg
  have hU : 0 ≤ U := by
    dsimp [U]
    apply mul_nonneg
    · exact (inv_pos.mpr (by
        have hv := ouPosteriorVariance_pos hc ht.2
        positivity)).le
    · apply mul_nonneg (Real.exp_pos _).le
      exact tsum_nonneg fun n => by
        unfold remoteTubeFirstMomentProfile
        positivity
  have hM' : posteriorSourceFirstMoment kappa c t z ≤ R *
      posteriorDenominatorReal kappa c t z + (G + U) := by
    dsimp [R, G, B, U] at *
    linarith
  unfold posteriorConditionalFirstMoment
  change posteriorSourceFirstMoment kappa c t z /
      posteriorDenominatorReal kappa c t z ≤ R + (G + U) / L
  calc
    _ ≤ (R * posteriorDenominatorReal kappa c t z + (G + U)) /
        posteriorDenominatorReal kappa c t z :=
      div_le_div_of_nonneg_right hM' hD.le
    _ = R + (G + U) / posteriorDenominatorReal kappa c t z := by
      rw [add_div, mul_div_cancel_right₀ R (ne_of_gt hD)]
    _ ≤ R + (G + U) / L := by
      exact add_le_add_right
        (div_le_div_of_nonneg_left (add_nonneg hG hU) hL hLD) R
    _ = _ := by rfl

end

end VPSP.RadialTwistBalancedStripQuotient

#print axioms VPSP.RadialTwistBalancedStripQuotient.stripPosteriorConditionalFirstMoment_le_remoteFactored
