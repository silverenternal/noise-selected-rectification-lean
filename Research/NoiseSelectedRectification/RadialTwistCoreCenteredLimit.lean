import Research.NoiseSelectedRectification.EpsilonRadiusGluing
import Research.NoiseSelectedRectification.RadialTwistCoreCenteredDecomposition
import Research.NoiseSelectedRectification.RadialTwistFixedWindowNormalizedCenteredLimit

/-!
# Full fixed-centre core quotient limit

The local dominated-convergence theorem is valid only on a fixed source
window.  This file therefore uses the correct epsilon--radius order:

1. choose a large fixed radius using Gaussian zero/first-moment tails;
2. hold that radius fixed while the OU noise scale tends to zero;
3. combine the local centred limit with the two annular bounds.

In particular, no fixed-window DCT theorem is applied to the growing
`epsilon⁻¹/²` schedule.
-/

namespace VPSP.RadialTwistCoreCenteredLimit

open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
open VPSP.GaussianRadialTwist
open VPSP.RadialTwistCoreInjectivity
open VPSP.RadialTwistCoreInteriorMargin
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPositiveNoiseNumerator
open VPSP.RadialTwistLocalCorePosterior
open VPSP.RadialTwistLocalCoreNumerator
open VPSP.RadialTwistLocalPosteriorRescaling
open VPSP.RadialTwistCoreAnnulusNumerator
open VPSP.RadialTwistCoreAnnulusDenominator
open VPSP.RadialTwistCoreAnnulusSchedule
open VPSP.RadialTwistCoreCenteredDecomposition
open VPSP.RadialTwistFixedWindowNormalizedCenteredLimit
open VPSP.GaussianFirstMomentAnnulus
open VPSP.VariableGaussianAnnulusSchedule
open VPSP.TranslatedDilatedGaussianMass
open VPSP.EpsilonRadiusGluing

noncomputable section

/-- The complete centred core branch, normalized by its actual posterior
mass. -/
def normalizedCoreCenteredDefect
    (kappa alpha c : ℝ) (x0 : ℝ × ℝ) (epsilon : ℝ) : ℝ × ℝ :=
  (corePosteriorDenominator kappa alpha c (1 - epsilon)
    (ouContractedInterpolation kappa c (1 - epsilon) x0)).toReal⁻¹ •
    (corePosteriorNumerator kappa alpha c (1 - epsilon)
        (ouContractedInterpolation kappa c (1 - epsilon) x0) -
      (corePosteriorDenominator kappa alpha c (1 - epsilon)
        (ouContractedInterpolation kappa c (1 - epsilon) x0)).toReal •
          terminalBaseDrift kappa c x0)

/-- The fixed-window part of the normalized centred core branch. -/
def normalizedLocalCenteredDefect
    (kappa alpha c : ℝ) (x0 : ℝ × ℝ) (epsilon R : ℝ) : ℝ × ℝ :=
  (corePosteriorDenominator kappa alpha c (1 - epsilon)
    (ouContractedInterpolation kappa c (1 - epsilon) x0)).toReal⁻¹ •
    (localCorePosteriorNumerator kappa c (1 - epsilon) x0 R -
      localCorePosteriorDenominatorReal kappa c epsilon x0 R •
        terminalBaseDrift kappa c x0)

/-- The full actual core quotient selects the direction-independent terminal
base drift at every strictly interior core source point. -/
theorem normalizedCoreCenteredDefect_tendsto_zero
    {kappa alpha c delta r0 B0 : ℝ} {x0 : ℝ × ℝ}
    (hkappa : kappa ≠ 0) (hkappaSmall : 4 * |kappa| ≤ alpha)
    (hc : 0 < c) (hc1 : c ≤ 1) (halpha : 18 * alpha < 1)
    (hdelta : 0 < delta)
    (hmargin : radiusSquared x0 ≤ coreThreshold kappa alpha - delta)
    (hr0 : 0 < r0) (hx0B : radiusSquared x0 ≤ B0) :
    Tendsto (normalizedCoreCenteredDefect kappa alpha c x0)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 0) := by
  let l : Filter ℝ := nhdsWithin (0 : ℝ) (Ioi 0)
  let a0 : ℝ := terminalCoreAnnulusExponentLower alpha c
  let A : ℝ := coreAnnulusSlope alpha
  let B : ℝ := coreAnnulusOffset kappa c x0
  let K : ℝ := (2 * Real.pi)⁻¹ * (2 * Real.pi * c)⁻¹
  let limitInv : ℝ := ((localMassLowerConstant B0 r0).toReal *
    terminalLocalKernelMassScaleReal alpha c r0)⁻¹
  let C : ℝ := |limitInv| + 1
  let tail : ℝ → ℝ := fun R =>
    C * K * (planarGaussianFirstMomentTail a0 A B R +
      planarGaussianFirstMomentTail a0 0 1 R *
        ‖terminalBaseDrift kappa c x0‖)
  have ha0 : 0 < a0 := terminalCoreAnnulusExponentLower_pos hc halpha
  have halpha0 : 0 ≤ alpha := by
    have := mul_nonneg (show (0 : ℝ) ≤ 4 by norm_num) (abs_nonneg kappa)
    linarith
  have hA : 0 ≤ A := by
    unfold A coreAnnulusSlope
    linarith
  have hB : 0 ≤ B := by
    unfold B coreAnnulusOffset
    exact norm_nonneg _
  have hK : 0 ≤ K := by
    unfold K
    positivity
  have hC : 0 ≤ C := by
    unfold C
    positivity
  have htail_nonneg : ∀ R : ℝ, 0 ≤ tail R := by
    intro R
    unfold tail
    have hAB0 : 0 ≤ planarGaussianFirstMomentTail a0 A B R :=
      integral_nonneg fun xi =>
        planarGaussianFirstMomentWeight_nonneg hA hB xi
    have h010 : 0 ≤ planarGaussianFirstMomentTail a0 0 1 R :=
      integral_nonneg fun xi =>
        planarGaussianFirstMomentWeight_nonneg (by norm_num) (by norm_num) xi
    exact mul_nonneg (mul_nonneg hC hK)
      (add_nonneg hAB0 (mul_nonneg h010 (norm_nonneg _)))
  have htail : Tendsto tail atTop (nhds 0) := by
    have hAB := planarGaussianFirstMomentTail_tendsto_zero ha0 hA hB
    have h01 := planarGaussianFirstMomentTail_tendsto_zero
      (a := a0) (A := 0) (B := 1) ha0 (by norm_num) (by norm_num)
    have hsum : Tendsto
        (fun R => planarGaussianFirstMomentTail a0 A B R +
          planarGaussianFirstMomentTail a0 0 1 R *
            ‖terminalBaseDrift kappa c x0‖)
        atTop (nhds 0) := by
      simpa using hAB.add (h01.mul tendsto_const_nhds)
    simpa [tail] using tendsto_const_nhds.mul hsum
  have hlocal : ∀ R : ℝ, 0 ≤ R →
      Tendsto
        (fun epsilon => normalizedLocalCenteredDefect
          kappa alpha c x0 epsilon R) l (nhds 0) := by
    intro R hR
    exact normalized_fixedWindowLocalCenteredDefect_tendsto_zero
      hkappa hkappaSmall hc hc1 hdelta hmargin hR hr0 hx0B
  have hdinv : Tendsto
      (fun epsilon : ℝ =>
        ((localMassLowerConstant B0 r0 *
          localKernelMassScale alpha c (1 - epsilon) r0).toReal)⁻¹)
      l (nhds limitInv) := by
    exact denominatorLowerInverse_twoScale_tendsto
      (α := alpha) (B0 := B0) hc hr0
  have hdinvBound : ∀ᶠ epsilon in l,
      ((localMassLowerConstant B0 r0 *
        localKernelMassScale alpha c (1 - epsilon) r0).toReal)⁻¹ ≤ C := by
    have hnear := (Metric.tendsto_nhds.mp hdinv) 1 zero_lt_one
    filter_upwards [hnear] with epsilon hepsilon
    rw [Real.dist_eq] at hepsilon
    have hdiff :
        ((localMassLowerConstant B0 r0 *
          localKernelMassScale alpha c (1 - epsilon) r0).toReal)⁻¹ -
            limitInv ≤
          |((localMassLowerConstant B0 r0 *
            localKernelMassScale alpha c (1 - epsilon) r0).toReal)⁻¹ -
              limitInv| := le_abs_self _
    have hlim : limitInv ≤ |limitInv| := le_abs_self _
    unfold C
    linarith
  have hhalf : ∀ᶠ epsilon in l, epsilon ≤ 1 / 2 :=
    (eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num)).filter_mono
      inf_le_left
  have hone : ∀ᶠ epsilon in l, epsilon ≤ 1 :=
    (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
      inf_le_left
  have hbound : ∀ R : ℝ, 0 ≤ R → ∀ᶠ epsilon in l,
      ‖normalizedCoreCenteredDefect kappa alpha c x0 epsilon‖ ≤
        ‖normalizedLocalCenteredDefect kappa alpha c x0 epsilon R‖ + tail R := by
    intro R hR
    have hsafeR := eventually_fixedRadius_safe (x0 := x0) (r0 := R) hdelta
    have hsafe0 := eventually_fixedRadius_safe (x0 := x0) (r0 := r0) hdelta
    filter_upwards [self_mem_nhdsWithin, hhalf, hone, hsafeR, hsafe0,
        hdinvBound]
      with epsilon hepsilon hepsilonHalf hepsilonOne hsR hs0 hdinvC
    have ht0 : 0 ≤ 1 - epsilon := by linarith
    have ht1 : 1 - epsilon < 1 := sub_lt_self 1 hepsilon
    have hlower : 0 < coreContractedLowerFactor alpha c (1 - epsilon) := by
      have hs : 0 ≤ ouRetainedScale c := by
        unfold ouRetainedScale
        positivity
      unfold coreContractedLowerFactor
      nlinarith
    have haeps : a0 ≤ coreAnnulusExponent alpha c (1 - epsilon) :=
      terminalCoreAnnulusExponentLower_le hc halpha hepsilon.le hepsilonHalf
    have hnum := norm_normalized_nonlocalCoreRemainder_le_firstMomentTail
      hkappa hkappaSmall hc hc1 ht0 ht1 hlower hdelta hmargin hr0 hs0 hR hsR hx0B
    have hden := normalized_coreAnnulusDenominatorRemainder_le_tail
      hkappa hkappaSmall hc hc1 ht0 ht1 hlower hdelta hmargin hr0 hs0 hR hsR hx0B
    have htailAB := planarGaussianFirstMomentTail_anti_exponent
      (R := R) ha0 haeps hA hB
    have htail01 := planarGaussianFirstMomentTail_anti_exponent
      (A := 0) (B := 1) (R := R) ha0 haeps (by norm_num) (by norm_num)
    have hnum' :
        ‖(corePosteriorDenominator kappa alpha c (1 - epsilon)
            (ouContractedInterpolation kappa c (1 - epsilon) x0)).toReal⁻¹ •
          nonlocalCoreNumeratorRemainder kappa alpha c (1 - epsilon) x0 R‖ ≤
          C * K * planarGaussianFirstMomentTail a0 A B R := by
      calc
        _ ≤ ((localMassLowerConstant B0 r0 *
              localKernelMassScale alpha c (1 - epsilon) r0).toReal)⁻¹ *
            (K * planarGaussianFirstMomentTail
              (coreAnnulusExponent alpha c (1 - epsilon)) A B R) := by
              simpa [K, A, B] using hnum
        _ ≤ C * (K * planarGaussianFirstMomentTail
              (coreAnnulusExponent alpha c (1 - epsilon)) A B R) := by
              exact mul_le_mul_of_nonneg_right hdinvC (mul_nonneg hK
                (integral_nonneg fun xi =>
                  planarGaussianFirstMomentWeight_nonneg hA hB xi))
        _ ≤ C * (K * planarGaussianFirstMomentTail a0 A B R) := by
              gcongr
        _ = C * K * planarGaussianFirstMomentTail a0 A B R := by ring
    have hden' :
        (corePosteriorDenominator kappa alpha c (1 - epsilon)
            (ouContractedInterpolation kappa c (1 - epsilon) x0)).toReal⁻¹ *
          (coreAnnulusDenominatorRemainder kappa alpha c (1 - epsilon) x0 R).toReal ≤
          C * K * planarGaussianFirstMomentTail a0 0 1 R := by
      calc
        _ ≤ ((localMassLowerConstant B0 r0 *
              localKernelMassScale alpha c (1 - epsilon) r0).toReal)⁻¹ *
            (K * planarGaussianFirstMomentTail
              (coreAnnulusExponent alpha c (1 - epsilon)) 0 1 R) := by
              simpa [K] using hden
        _ ≤ C * (K * planarGaussianFirstMomentTail
              (coreAnnulusExponent alpha c (1 - epsilon)) 0 1 R) := by
              exact mul_le_mul_of_nonneg_right hdinvC (mul_nonneg hK
                (integral_nonneg fun xi =>
                  planarGaussianFirstMomentWeight_nonneg (by norm_num) (by norm_num) xi))
        _ ≤ C * (K * planarGaussianFirstMomentTail a0 0 1 R) := by
              gcongr
        _ = C * K * planarGaussianFirstMomentTail a0 0 1 R := by ring
    have hsplit := normalized_coreCenteredDefect_eq_local_add_annulus
      hc ht1 hdelta hmargin hR hsR
    simp only [sub_sub_cancel] at hsplit
    have hcoef : 0 ≤
        (corePosteriorDenominator kappa alpha c (1 - epsilon)
          (ouContractedInterpolation kappa c (1 - epsilon) x0)).toReal⁻¹ *
        (coreAnnulusDenominatorRemainder kappa alpha c
          (1 - epsilon) x0 R).toReal :=
      mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
    have hdenNorm :
        ‖((corePosteriorDenominator kappa alpha c (1 - epsilon)
            (ouContractedInterpolation kappa c (1 - epsilon) x0)).toReal⁻¹ *
          (coreAnnulusDenominatorRemainder kappa alpha c
            (1 - epsilon) x0 R).toReal) • terminalBaseDrift kappa c x0‖ ≤
          (C * K * planarGaussianFirstMomentTail a0 0 1 R) *
            ‖terminalBaseDrift kappa c x0‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoef]
      exact mul_le_mul_of_nonneg_right hden' (norm_nonneg _)
    change ‖normalizedCoreCenteredDefect kappa alpha c x0 epsilon‖ ≤ _
    unfold normalizedCoreCenteredDefect normalizedLocalCenteredDefect
    rw [hsplit]
    calc
      _ ≤ ‖(corePosteriorDenominator kappa alpha c (1 - epsilon)
              (ouContractedInterpolation kappa c (1 - epsilon) x0)).toReal⁻¹ •
            (localCorePosteriorNumerator kappa c (1 - epsilon) x0 R -
              localCorePosteriorDenominatorReal kappa c epsilon x0 R •
                terminalBaseDrift kappa c x0)‖ +
          ‖(corePosteriorDenominator kappa alpha c (1 - epsilon)
              (ouContractedInterpolation kappa c (1 - epsilon) x0)).toReal⁻¹ •
            nonlocalCoreNumeratorRemainder kappa alpha c (1 - epsilon) x0 R‖ +
          ‖((corePosteriorDenominator kappa alpha c (1 - epsilon)
              (ouContractedInterpolation kappa c (1 - epsilon) x0)).toReal⁻¹ *
            (coreAnnulusDenominatorRemainder kappa alpha c
              (1 - epsilon) x0 R).toReal) •
                terminalBaseDrift kappa c x0‖ := by
          calc
            _ ≤ ‖(corePosteriorDenominator kappa alpha c (1 - epsilon)
                    (ouContractedInterpolation kappa c (1 - epsilon) x0)).toReal⁻¹ •
                  (localCorePosteriorNumerator kappa c (1 - epsilon) x0 R -
                    localCorePosteriorDenominatorReal kappa c epsilon x0 R •
                      terminalBaseDrift kappa c x0) +
                (corePosteriorDenominator kappa alpha c (1 - epsilon)
                    (ouContractedInterpolation kappa c (1 - epsilon) x0)).toReal⁻¹ •
                  nonlocalCoreNumeratorRemainder kappa alpha c
                    (1 - epsilon) x0 R‖ +
                ‖((corePosteriorDenominator kappa alpha c (1 - epsilon)
                    (ouContractedInterpolation kappa c (1 - epsilon) x0)).toReal⁻¹ *
                  (coreAnnulusDenominatorRemainder kappa alpha c
                    (1 - epsilon) x0 R).toReal) •
                      terminalBaseDrift kappa c x0‖ := norm_sub_le _ _
            _ ≤ _ := by
              gcongr
              exact norm_add_le _ _
      _ ≤ ‖(corePosteriorDenominator kappa alpha c (1 - epsilon)
              (ouContractedInterpolation kappa c (1 - epsilon) x0)).toReal⁻¹ •
            (localCorePosteriorNumerator kappa c (1 - epsilon) x0 R -
              localCorePosteriorDenominatorReal kappa c epsilon x0 R •
                terminalBaseDrift kappa c x0)‖ +
          C * K * planarGaussianFirstMomentTail a0 A B R +
            (C * K * planarGaussianFirstMomentTail a0 0 1 R) *
            ‖terminalBaseDrift kappa c x0‖ := by
          exact add_le_add (add_le_add le_rfl hnum') hdenNorm
      _ = ‖(corePosteriorDenominator kappa alpha c (1 - epsilon)
              (ouContractedInterpolation kappa c (1 - epsilon) x0)).toReal⁻¹ •
            (localCorePosteriorNumerator kappa c (1 - epsilon) x0 R -
              localCorePosteriorDenominatorReal kappa c epsilon x0 R •
                terminalBaseDrift kappa c x0)‖ + tail R := by
          unfold tail
          ring
  exact tendsto_zero_of_fixed_radius_local_and_tail
    hlocal htail htail_nonneg hbound

end

end VPSP.RadialTwistCoreCenteredLimit

#print axioms VPSP.RadialTwistCoreCenteredLimit.normalizedCoreCenteredDefect_tendsto_zero
