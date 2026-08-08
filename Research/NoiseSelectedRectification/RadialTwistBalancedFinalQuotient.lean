import Research.NoiseSelectedRectification.RadialTwistBalancedPhaseCovering
import Research.NoiseSelectedRectification.RadialTwistBalancedGoodPhaseNumerator
import Research.NoiseSelectedRectification.RadialTwistBalancedBadTubeQuotient

/-!
# Exact-balance conditional-moment quotient with complete caustic covering

The source space is split into a bounded core, the good-phase outer region,
and the union of every integer caustic tube.  This is the first quotient in
the balance proof whose covering is genuinely exhaustive: negative and
positive phases use the same `ℤ`-indexed set, and closed tube endpoints are
assigned to the bad part.

The theorem is deliberately exact-balance.  The surrounding balance strip
already has the numerator geometry, but promoting this statement to the
whole strip requires a fresh strip-uniform denominator lower bound.
-/

namespace VPSP.RadialTwistBalancedFinalQuotient

open Set MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedCoercivity
open VPSP.RadialTwistOUContractedBalanceTime
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus
open VPSP.RadialTwistPosteriorVelocityGrowth
open VPSP.OUPosteriorBoundaryLayer
open VPSP.RadialTwistBalancedPhaseGeometry
open VPSP.RadialTwistBalancedPhaseCovering
open VPSP.RadialTwistBalancedGoodPhaseNumerator
open VPSP.RadialTwistBalancedLocalDenominator

noncomputable section

/-- Actual planar source tube for an arbitrary integer caustic phase. -/
def integerCausticSourceTube (kappa w : ℝ) (n : ℤ) : Set (ℝ × ℝ) :=
  {x | radiusSquared x ∈ integerCausticRadiusTube kappa w n}

/-- The complete bad-phase source set.  Nonphysical negative-radius tubes
are automatically empty after pullback by the nonnegative radial energy. -/
def allIntegerCausticSourceTubes (kappa w : ℝ) : Set (ℝ × ℝ) :=
  ⋃ n : ℤ, integerCausticSourceTube kappa w n

/-- The part of the complete bad set beyond the source cutoff.  Keeping the
cutoff here is essential: the finite negative-phase prefix is then absorbed
by the core instead of being divided by a small target denominator. -/
def allIntegerCausticOuterSourceTubes (kappa w R : ℝ) : Set (ℝ × ℝ) :=
  allIntegerCausticSourceTubes kappa w ∩ {x | R < ‖x‖}

theorem measurableSet_integerCausticSourceTube
    (kappa w : ℝ) (n : ℤ) :
    MeasurableSet (integerCausticSourceTube kappa w n) := by
  unfold integerCausticSourceTube integerCausticRadiusTube
  exact measurableSet_Icc.preimage (by
    unfold radiusSquared
    fun_prop)

theorem measurableSet_allIntegerCausticSourceTubes (kappa w : ℝ) :
    MeasurableSet (allIntegerCausticSourceTubes kappa w) := by
  exact MeasurableSet.iUnion (fun n =>
    measurableSet_integerCausticSourceTube kappa w n)

theorem measurableSet_allIntegerCausticOuterSourceTubes (kappa w R : ℝ) :
    MeasurableSet (allIntegerCausticOuterSourceTubes kappa w R) := by
  exact (measurableSet_allIntegerCausticSourceTubes kappa w).inter
    (isOpen_lt continuous_const continuous_norm).measurableSet

/-- Outside the complete closed-tube union, the actual source lies in the
good phase selected by the global covering lemma. -/
theorem mem_goodPhaseSourceSet_of_not_mem_allIntegerCausticSourceTubes
    {kappa w : ℝ} (hkappa : 0 < kappa) (hw : 0 ≤ w)
    (hwidth : kappa * w ≤ Real.pi) {x : ℝ × ℝ}
    (hout : x ∉ allIntegerCausticSourceTubes kappa w) :
    x ∈ goodPhaseSourceSet kappa (Real.sin (kappa * w / 2)) := by
  apply goodHalfAnglePhase_of_not_mem_integerCausticRadiusTube
    hkappa hw hwidth
  intro n hn
  apply hout
  exact Set.mem_iUnion.2 ⟨n, hn⟩

/-- Genuine likelihood-weighted first moment over the complete bad set. -/
def balancedAllIntegerBadSourceFirstMoment
    (kappa c w R : ℝ) (z : ℝ × ℝ) : ℝ :=
  ∫ x in allIntegerCausticOuterSourceTubes kappa w R,
    ‖x‖ * additiveGaussianKernelReal
      (ouPosteriorVariance c (contractedBalanceTime c))
      (ouContractedInterpolation kappa c (contractedBalanceTime c) x) z
      ∂standardGaussianMeasure

/-- Exhaustive pointwise core/good/bad domination. -/
theorem balancedSourceIntegrand_le_core_add_good_add_bad
    {kappa c w R : ℝ} (hkappa : 0 < kappa) (hc : 0 < c) (hc1 : c < 1)
    (hw : 0 ≤ w)
    (hwidth : kappa * w ≤ Real.pi) (hR : 0 ≤ R)
    (z x : ℝ × ℝ) :
    let tstar := contractedBalanceTime c
    let sigma := Real.sin (kappa * w / 2)
    let K := additiveGaussianKernelReal (ouPosteriorVariance c tstar)
      (ouContractedInterpolation kappa c tstar x) z
    ‖x‖ * K ≤ R * K +
      (goodPhaseOuterSourceSet kappa sigma R).indicator
        (fun y => ‖y‖ * additiveGaussianKernelReal
          (ouPosteriorVariance c tstar)
          (ouContractedInterpolation kappa c tstar y) z) x +
      (allIntegerCausticOuterSourceTubes kappa w R).indicator
        (fun y => ‖y‖ * additiveGaussianKernelReal
          (ouPosteriorVariance c tstar)
          (ouContractedInterpolation kappa c tstar y) z) x := by
  dsimp
  let K := additiveGaussianKernelReal
    (ouPosteriorVariance c (contractedBalanceTime c))
    (ouContractedInterpolation kappa c (contractedBalanceTime c) x) z
  have ht : contractedBalanceTime c < 1 :=
    contractedBalanceTime_lt_one hc.le hc1
  have hK : 0 ≤ K := additiveGaussianKernelReal_nonneg
    (ouPosteriorVariance_pos hc ht) _ _
  have hgoodInd : 0 ≤
      (goodPhaseOuterSourceSet kappa (Real.sin (kappa * w / 2)) R).indicator
        (fun y => ‖y‖ * additiveGaussianKernelReal
          (ouPosteriorVariance c (contractedBalanceTime c))
          (ouContractedInterpolation kappa c (contractedBalanceTime c) y) z) x :=
    (Set.indicator_nonneg (s := goodPhaseOuterSourceSet kappa
      (Real.sin (kappa * w / 2)) R) (f := fun y =>
        ‖y‖ * additiveGaussianKernelReal
          (ouPosteriorVariance c (contractedBalanceTime c))
          (ouContractedInterpolation kappa c (contractedBalanceTime c) y) z)
      (fun y _ => mul_nonneg (norm_nonneg y)
        (additiveGaussianKernelReal_nonneg
          (ouPosteriorVariance_pos hc ht) _ _))) x
  have hbadInd : 0 ≤
      (allIntegerCausticOuterSourceTubes kappa w R).indicator
        (fun y => ‖y‖ * additiveGaussianKernelReal
          (ouPosteriorVariance c (contractedBalanceTime c))
          (ouContractedInterpolation kappa c (contractedBalanceTime c) y) z) x :=
    (Set.indicator_nonneg (s := allIntegerCausticOuterSourceTubes kappa w R)
      (f := fun y => ‖y‖ * additiveGaussianKernelReal
        (ouPosteriorVariance c (contractedBalanceTime c))
        (ouContractedInterpolation kappa c (contractedBalanceTime c) y) z)
      (fun y _ => mul_nonneg (norm_nonneg y)
        (additiveGaussianKernelReal_nonneg
          (ouPosteriorVariance_pos hc ht) _ _))) x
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
      have hmem : x ∈ goodPhaseOuterSourceSet kappa
          (Real.sin (kappa * w / 2)) R := ⟨hgood, houter⟩
      rw [Set.indicator_of_mem hmem]
      linarith [mul_nonneg hR hK, hbadInd]

/-- The full actual source first moment is reduced to a bounded denominator
term, an explicitly separated good numerator, and the complete all-integer
bad numerator. -/
theorem balancedPosteriorSourceFirstMoment_le_core_good_bad
    {kappa c w R : ℝ} (hkappa : 0 < kappa) (hc : 0 < c) (hc1 : c < 1)
    (hw : 0 ≤ w) (hwidth : kappa * w ≤ Real.pi) (hR : 0 ≤ R)
    (z : ℝ × ℝ) :
    posteriorSourceFirstMoment kappa c (contractedBalanceTime c) z ≤
      R * posteriorDenominatorReal kappa c (contractedBalanceTime c) z +
      (∫ x in goodPhaseOuterSourceSet kappa
          (Real.sin (kappa * w / 2)) R,
        ‖x‖ * additiveGaussianKernelReal
          (ouPosteriorVariance c (contractedBalanceTime c))
          (ouContractedInterpolation kappa c (contractedBalanceTime c) x) z
          ∂standardGaussianMeasure) +
      balancedAllIntegerBadSourceFirstMoment kappa c w R z := by
  let tstar := contractedBalanceTime c
  let sigma := Real.sin (kappa * w / 2)
  let f : (ℝ × ℝ) → ℝ := fun x =>
    ‖x‖ * additiveGaussianKernelReal (ouPosteriorVariance c tstar)
      (ouContractedInterpolation kappa c tstar x) z
  let K : (ℝ × ℝ) → ℝ := fun x =>
    additiveGaussianKernelReal (ouPosteriorVariance c tstar)
      (ouContractedInterpolation kappa c tstar x) z
  have ht : tstar < 1 := contractedBalanceTime_lt_one hc.le hc1
  have hf : Integrable f standardGaussianMeasure := by
    simpa [f, tstar] using
      posteriorSourceFirstMoment_integrable (κ := kappa) hc ht z
  have hK : Integrable K standardGaussianMeasure := by
    dsimp [K, tstar]
    exact additiveGaussianKernelReal_integrable_source
      (ouPosteriorVariance_pos hc ht) kappa c (contractedBalanceTime c) z
  let g := (goodPhaseOuterSourceSet kappa sigma R).indicator f
  let b := (allIntegerCausticOuterSourceTubes kappa w R).indicator f
  have hg : Integrable g standardGaussianMeasure := by
    exact hf.indicator
      (measurableSet_goodPhaseOuterSourceSet kappa sigma R)
  have hb : Integrable b standardGaussianMeasure := by
    exact hf.indicator
      (measurableSet_allIntegerCausticOuterSourceTubes kappa w R)
  have hmajor : Integrable (fun x => R * K x + g x + b x)
      standardGaussianMeasure := (hK.const_mul R).add hg |>.add hb
  have hpoint : ∀ x, f x ≤ R * K x + g x + b x := by
    intro x
    simpa [f, K, g, b, sigma, tstar] using
      balancedSourceIntegrand_le_core_add_good_add_bad
        hkappa hc hc1 hw hwidth hR z x
  have hD : (∫ x, K x ∂standardGaussianMeasure) =
      posteriorDenominatorReal kappa c tstar z := by
    dsimp [K, tstar]
    exact (posteriorDenominatorReal_eq_source_integral hc ht z).symm
  unfold posteriorSourceFirstMoment
  change (∫ x, f x ∂standardGaussianMeasure) ≤ _
  calc
    (∫ x, f x ∂standardGaussianMeasure) ≤
        ∫ x, R * K x + g x + b x ∂standardGaussianMeasure :=
      integral_mono_ae hf hmajor (Filter.Eventually.of_forall hpoint)
    _ = ∫ x, (R * K x + g x) + b x ∂standardGaussianMeasure := by rfl
    _ = R * (∫ x, K x ∂standardGaussianMeasure) +
        (∫ x, g x ∂standardGaussianMeasure) +
        ∫ x, b x ∂standardGaussianMeasure := by
      calc
        (∫ x, (R * K x + g x) + b x ∂standardGaussianMeasure) =
            (∫ x, R * K x + g x ∂standardGaussianMeasure) +
              ∫ x, b x ∂standardGaussianMeasure :=
          integral_add ((hK.const_mul R).add hg) hb
        _ = _ := by
          rw [integral_add (hK.const_mul R) hg, integral_const_mul]
    _ = _ := by
      rw [hD]
      dsimp [g, b, f, sigma, tstar,
        balancedAllIntegerBadSourceFirstMoment]
      rw [integral_indicator
          (measurableSet_goodPhaseOuterSourceSet kappa
            (Real.sin (kappa * w / 2)) R),
        integral_indicator
          (measurableSet_allIntegerCausticOuterSourceTubes kappa w R)]

/-- Final exact-balance quotient after inserting the real good-phase bound
and the independently constructed positive denominator.  The only remaining
analytic term is the complete all-integer bad numerator; unlike the older
positive-tail quotient, no caustic phase is silently omitted. -/
theorem balancedPosteriorConditionalFirstMoment_le_finalQuotient
    {kappa c eta w R : ℝ}
    (hkappa : 0 < kappa) (hc : 0 < c) (hc1 : c < 1)
    (heta : 0 < eta) (hw : 0 ≤ w) (hwidth : kappa * w ≤ Real.pi)
    (hR : 0 ≤ R) (z : ℝ × ℝ)
    (htarget : 2 * ‖z‖ ≤
      Real.sqrt (2 * contractedIdentityCoefficient c (contractedBalanceTime c) *
        contractedBalanceTime c) * Real.sin (kappa * w / 2) * R) :
    posteriorConditionalFirstMoment kappa c (contractedBalanceTime c) z ≤
      R +
      (posteriorKernelReal c (contractedBalanceTime c)
          ((Real.sqrt (2 * contractedIdentityCoefficient c (contractedBalanceTime c) *
            contractedBalanceTime c) * Real.sin (kappa * w / 2) * R / 2) ^ 2) *
          standardGaussianProductNormFirstMoment +
        balancedAllIntegerBadSourceFirstMoment kappa c w R z) /
      (balancedTargetDenominatorLower kappa c eta z).toReal := by
  let tstar := contractedBalanceTime c
  let sigma := Real.sin (kappa * w / 2)
  let D := posteriorDenominatorReal kappa c tstar z
  let L := (balancedTargetDenominatorLower kappa c eta z).toReal
  let G := posteriorKernelReal c tstar
      ((Real.sqrt (2 * contractedIdentityCoefficient c tstar * tstar) * sigma * R / 2) ^ 2) *
      standardGaussianProductNormFirstMoment
  let B := balancedAllIntegerBadSourceFirstMoment kappa c w R z
  have ht0 : 0 ≤ tstar := (contractedBalanceTime_pos hc.le hc1).le
  have ht1 : tstar < 1 := contractedBalanceTime_lt_one hc.le hc1
  have hsigma : 0 ≤ sigma := by
    dsimp [sigma]
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · exact div_nonneg (mul_nonneg hkappa.le hw) (by norm_num)
    · linarith [Real.pi_pos]
  have hM := balancedPosteriorSourceFirstMoment_le_core_good_bad
    hkappa hc hc1 hw hwidth hR z
  have hGood :
      (∫ x in goodPhaseOuterSourceSet kappa sigma R,
        ‖x‖ * additiveGaussianKernelReal (ouPosteriorVariance c tstar)
          (ouContractedInterpolation kappa c tstar x) z
          ∂standardGaussianMeasure) ≤ G := by
    dsimp [G, sigma, tstar]
    exact setIntegral_goodPhaseOuter_weighted_norm_le
      hc hc1.le ht0 ht1 hsigma hR z htarget
  have hD : 0 < D := by
    dsimp [D, tstar]
    exact posteriorDenominatorReal_pos hc ht1 z
  have hL : 0 < L := by
    dsimp [L]
    exact balancedTargetDenominatorLower_toReal_pos hkappa hc hc1 heta z
  have hLD : L ≤ D := by
    dsimp [L, D, tstar]
    exact balancedTargetDenominatorLower_toReal_le hkappa hc hc1 heta z
  have hB : 0 ≤ B := by
    dsimp [B, balancedAllIntegerBadSourceFirstMoment]
    exact integral_nonneg fun x => mul_nonneg (norm_nonneg x)
      (additiveGaussianKernelReal_nonneg
        (ouPosteriorVariance_pos hc ht1) _ _)
  have hG : 0 ≤ G := by
    dsimp [G]
    exact mul_nonneg (posteriorKernelReal_pos hc ht1).le
      standardGaussianProductNormFirstMoment_nonneg
  have hM' : posteriorSourceFirstMoment kappa c tstar z ≤ R * D + (G + B) := by
    dsimp [tstar, D, G, B, sigma] at *
    linarith
  unfold posteriorConditionalFirstMoment
  change posteriorSourceFirstMoment kappa c tstar z / D ≤ R + (G + B) / L
  calc
    posteriorSourceFirstMoment kappa c tstar z / D ≤ (R * D + (G + B)) / D :=
      div_le_div_of_nonneg_right hM' hD.le
    _ = R + (G + B) / D := by
      rw [add_div, mul_div_cancel_right₀ R (ne_of_gt hD)]
    _ ≤ R + (G + B) / L := by
      exact add_le_add_right (div_le_div_of_nonneg_left
        (add_nonneg hG hB) hL hLD) R
    _ = _ := by rfl

end

end VPSP.RadialTwistBalancedFinalQuotient

#print axioms VPSP.RadialTwistBalancedFinalQuotient.mem_goodPhaseSourceSet_of_not_mem_allIntegerCausticSourceTubes
#print axioms VPSP.RadialTwistBalancedFinalQuotient.balancedPosteriorConditionalFirstMoment_le_finalQuotient
