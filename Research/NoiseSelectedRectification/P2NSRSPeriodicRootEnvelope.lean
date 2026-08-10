import Research.NoiseSelectedRectification.P2NSRSPeriodicNormalGram
import Research.NoiseSelectedRectification.P2NSRSPeriodicTaylorCertificate
import Research.NoiseSelectedRectification.P2NSRSPeriodicBudgetGeometry
import Research.NoiseSelectedRectification.P2NSRSPeriodicGaussianPacking

/-!
# Literal periodic root envelope factors

This node assembles only the certified *pointwise* factors of the live
closed-grid `G_q` integrand at periodic isolated roots.  The later series
comparison is a separate declaration: no Gaussian packing conclusion is
claimed here until the exact product bound is proved.
-/

namespace VPSP.P2NSRSPeriodicRootEnvelope

open scoped BigOperators ENNReal
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSClosedGridTaylor
open VPSP.P2NSRSPivotNormalScale
open VPSP.P2NSRSPeriodicBudgetReduction
open VPSP.P2NSRSPeriodicBudgetGeometry
open VPSP.P2NSRSPeriodicGaussianPacking
open VPSP.P2NSRSPeriodicPivotCramer
open VPSP.P2NSRSPeriodicTaylorCertificate
open VPSP.P2NSRSPeriodicNormalGram

noncomputable section

/-- A convenient rational consequence of the actual selected-pivot Cramer
bound.  The deliberately looser constant makes subsequent radius algebra
transparent while remaining derived from the live selector. -/
theorem periodicIsolated_gluedCramerScale_ge_inv_seven (n : ℤ) :
    ((7 : ℝ)⁻¹) ≤ gluedPivotDerivativeCramerScale periodicPlaneForward
      (pairToPlane (periodicIsolatedPoint n)) := by
  have hsqrt : Real.sqrt 2 ≤ (3 : ℝ) / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hdenom : 1 + 4 * Real.sqrt 2 ≤ (7 : ℝ) := by linarith
  calc
    ((7 : ℝ)⁻¹) ≤ (1 + 4 * Real.sqrt 2)⁻¹ := by
      simpa [one_div] using one_div_le_one_div_of_le
        (show 0 < 1 + 4 * Real.sqrt 2 by positivity) hdenom
    _ ≤ gluedPivotDerivativeCramerScale periodicPlaneForward
        (pairToPlane (periodicIsolatedPoint n)) :=
      periodicIsolated_gluedCramerScale_lower n

/-- The literal canonical Taylor remainder gives a uniform numerator bound
for both Cramer-ratio terms in the live integrand. -/
theorem periodicIsolated_canonicalTaylorRemainder_add_one_le_sixty_six (n : ℤ) :
    canonicalClosedTaylorRemainder periodicNSRSSkeleton
      (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
        contDiff_periodicPlaneForward)
      (pairToPlane (periodicIsolatedPoint n)) + 1 ≤ 66 := by
  have h := periodicIsolated_canonicalTaylorRemainder_le_65 n
  linarith

/-- First live Cramer/Taylor ratio in `G_q`, with every factor coming from
the canonical selectors at the actual root. -/
theorem periodicIsolated_remainder_div_gluedCramerScale_le_four_sixty_two (n : ℤ) :
    (canonicalClosedTaylorRemainder periodicNSRSSkeleton
      (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
        contDiff_periodicPlaneForward)
      (pairToPlane (periodicIsolatedPoint n)) + 1) /
      gluedPivotDerivativeCramerScale periodicPlaneForward
        (pairToPlane (periodicIsolatedPoint n)) ≤ 462 := by
  have hs := periodicIsolated_gluedCramerScale_ge_inv_seven n
  have hspos : 0 < gluedPivotDerivativeCramerScale periodicPlaneForward
      (pairToPlane (periodicIsolatedPoint n)) :=
    lt_of_lt_of_le (by norm_num) hs
  rw [div_le_iff₀ hspos]
  calc
    canonicalClosedTaylorRemainder periodicNSRSSkeleton
        (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
          contDiff_periodicPlaneForward)
        (pairToPlane (periodicIsolatedPoint n)) + 1 ≤ 66 :=
      periodicIsolated_canonicalTaylorRemainder_add_one_le_sixty_six n
    _ ≤ 462 * gluedPivotDerivativeCramerScale periodicPlaneForward
        (pairToPlane (periodicIsolatedPoint n)) := by nlinarith

/-- Second live Cramer/Taylor ratio in `G_q`.  Squaring the actual positive
selector scale is handled explicitly rather than treating its reciprocal as
an externally supplied condition number. -/
theorem periodicIsolated_remainder_div_gluedCramerScale_sq_le_three_two_three_four (n : ℤ) :
    (canonicalClosedTaylorRemainder periodicNSRSSkeleton
      (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
        contDiff_periodicPlaneForward)
      (pairToPlane (periodicIsolatedPoint n)) + 1) /
      gluedPivotDerivativeCramerScale periodicPlaneForward
        (pairToPlane (periodicIsolatedPoint n)) ^ 2 ≤ 3234 := by
  have hs := periodicIsolated_gluedCramerScale_ge_inv_seven n
  have hspos : 0 < gluedPivotDerivativeCramerScale periodicPlaneForward
      (pairToPlane (periodicIsolatedPoint n)) :=
    lt_of_lt_of_le (by norm_num) hs
  have hsq : (1 / 49 : ℝ) ≤
      gluedPivotDerivativeCramerScale periodicPlaneForward
        (pairToPlane (periodicIsolatedPoint n)) ^ 2 := by
    nlinarith [sq_nonneg (gluedPivotDerivativeCramerScale periodicPlaneForward
      (pairToPlane (periodicIsolatedPoint n)) - (1 / 7 : ℝ))]
  rw [div_le_iff₀ (sq_pos_of_pos hspos)]
  calc
    canonicalClosedTaylorRemainder periodicNSRSSkeleton
        (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
          contDiff_periodicPlaneForward)
        (pairToPlane (periodicIsolatedPoint n)) + 1 ≤ 66 :=
      periodicIsolated_canonicalTaylorRemainder_add_one_le_sixty_six n
    _ ≤ 3234 * gluedPivotDerivativeCramerScale periodicPlaneForward
        (pairToPlane (periodicIsolatedPoint n)) ^ 2 := by nlinarith

/-- The live usable radius at a periodic isolated branch has a derived
uniform lower bound.  This is the minimum of the canonical Taylor window and
the literal Cramer-over-remainder radius, not a fresh radius chosen for the
summability argument. -/
theorem periodicIsolated_closedGridUsableRadius_ge_inv_nine_twenty_four (n : ℤ) :
    ((924 : ℝ)⁻¹) ≤ closedGridDerivedUsableRadius periodicNSRSSkeleton
      periodicNSRSSkeleton_contDiff (pairToPlane (periodicIsolatedPoint n)) := by
  unfold closedGridDerivedUsableRadius
  dsimp
  apply le_min
  · calc
      ((924 : ℝ)⁻¹) ≤ ((65 : ℝ)⁻¹) := by norm_num
      _ ≤ canonicalClosedTaylorWindow periodicNSRSSkeleton
          (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
            periodicNSRSSkeleton_contDiff)
          (pairToPlane (periodicIsolatedPoint n)) :=
        periodicIsolated_canonicalTaylorWindow_ge_inv_65 n
  · have hK := periodicIsolated_canonicalTaylorRemainder_add_one_le_sixty_six n
    have hKpos : 0 < canonicalClosedTaylorRemainder periodicNSRSSkeleton
        (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
          periodicNSRSSkeleton_contDiff)
        (pairToPlane (periodicIsolatedPoint n)) + 1 := by
      have hbase := one_le_canonicalClosedTaylorRemainder periodicNSRSSkeleton
        (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
          periodicNSRSSkeleton_contDiff)
        (pairToPlane (periodicIsolatedPoint n))
      linarith
    have hdenom_pos : 0 < 2 *
        (canonicalClosedTaylorRemainder periodicNSRSSkeleton
          (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
            periodicNSRSSkeleton_contDiff)
          (pairToPlane (periodicIsolatedPoint n)) + 1) := by positivity
    rw [le_div_iff₀ hdenom_pos]
    calc
      ((924 : ℝ)⁻¹) * (2 *
          (canonicalClosedTaylorRemainder periodicNSRSSkeleton
            (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
              periodicNSRSSkeleton_contDiff)
            (pairToPlane (periodicIsolatedPoint n)) + 1)) ≤
          ((924 : ℝ)⁻¹) * (2 * 66) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK (by norm_num)) (by positivity)
      _ = ((7 : ℝ)⁻¹) := by norm_num
      _ ≤ gluedPivotDerivativeCramerScale periodicPlaneForward
          (pairToPlane (periodicIsolatedPoint n)) :=
        periodicIsolated_gluedCramerScale_ge_inv_seven n

/-- Reciprocal form used directly by the `radius⁻¹ ^ q` summand of the
promoted integrand. -/
theorem periodicIsolated_closedGridUsableRadius_inv_le_nine_twenty_four (n : ℤ) :
    (closedGridDerivedUsableRadius periodicNSRSSkeleton
      periodicNSRSSkeleton_contDiff (pairToPlane (periodicIsolatedPoint n)))⁻¹ ≤ 924 := by
  have hr := periodicIsolated_closedGridUsableRadius_ge_inv_nine_twenty_four n
  have hrpos : 0 < closedGridDerivedUsableRadius periodicNSRSSkeleton
      periodicNSRSSkeleton_contDiff (pairToPlane (periodicIsolatedPoint n)) :=
    lt_of_lt_of_le (by norm_num) hr
  rw [inv_le_iff_one_le_mul₀ hrpos]
  nlinarith

/-- The non-Gaussian bracket of the actual periodic root `G_q` field is
bounded by an explicit constant depending only on `q`.  This is stated before
the Gaussian comparison so that the normal/taylor/scale algebra is reviewable
independently of the summability theorem. -/
theorem periodicIsolated_closedGridGqBracket_le (q : ℕ) (n : ℤ) :
    1 +
      (closedGridDerivedUsableRadius periodicNSRSSkeleton
        periodicNSRSSkeleton_contDiff (pairToPlane (periodicIsolatedPoint n)))⁻¹ ^ q +
      ((canonicalClosedTaylorRemainder periodicNSRSSkeleton
        (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
          periodicNSRSSkeleton_contDiff)
        (pairToPlane (periodicIsolatedPoint n)) + 1) /
        gluedPivotDerivativeCramerScale periodicPlaneForward
          (pairToPlane (periodicIsolatedPoint n))) ^ q +
      ((canonicalClosedTaylorRemainder periodicNSRSSkeleton
        (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
          periodicNSRSSkeleton_contDiff)
        (pairToPlane (periodicIsolatedPoint n)) + 1) /
        gluedPivotDerivativeCramerScale periodicPlaneForward
          (pairToPlane (periodicIsolatedPoint n)) ^ 2) ^ q ≤
      1 + (924 : ℝ) ^ q + (462 : ℝ) ^ q + (3234 : ℝ) ^ q := by
  have hr := periodicIsolated_closedGridUsableRadius_inv_le_nine_twenty_four n
  have hc := periodicIsolated_remainder_div_gluedCramerScale_le_four_sixty_two n
  have hc2 := periodicIsolated_remainder_div_gluedCramerScale_sq_le_three_two_three_four n
  have hsigma : 0 ≤ gluedPivotDerivativeCramerScale periodicPlaneForward
      (pairToPlane (periodicIsolatedPoint n)) :=
    (by norm_num : (0 : ℝ) ≤ (7 : ℝ)⁻¹).trans
      (periodicIsolated_gluedCramerScale_ge_inv_seven n)
  have hK : 0 ≤ canonicalClosedTaylorRemainder periodicNSRSSkeleton
      (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
        periodicNSRSSkeleton_contDiff)
      (pairToPlane (periodicIsolatedPoint n)) + 1 := by
    have hbase := one_le_canonicalClosedTaylorRemainder periodicNSRSSkeleton
      (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
        periodicNSRSSkeleton_contDiff)
      (pairToPlane (periodicIsolatedPoint n))
    linarith
  have hrad : 0 ≤ (closedGridDerivedUsableRadius periodicNSRSSkeleton
      periodicNSRSSkeleton_contDiff (pairToPlane (periodicIsolatedPoint n)))⁻¹ := by
    exact inv_nonneg.mpr (le_trans (by norm_num : (0 : ℝ) ≤ (924 : ℝ)⁻¹)
      (periodicIsolated_closedGridUsableRadius_ge_inv_nine_twenty_four n))
  have hc_nonneg : 0 ≤ (canonicalClosedTaylorRemainder periodicNSRSSkeleton
      (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
        periodicNSRSSkeleton_contDiff)
      (pairToPlane (periodicIsolatedPoint n)) + 1) /
      gluedPivotDerivativeCramerScale periodicPlaneForward
        (pairToPlane (periodicIsolatedPoint n)) := div_nonneg hK hsigma
  have hc2_nonneg : 0 ≤ (canonicalClosedTaylorRemainder periodicNSRSSkeleton
      (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
        periodicNSRSSkeleton_contDiff)
      (pairToPlane (periodicIsolatedPoint n)) + 1) /
      gluedPivotDerivativeCramerScale periodicPlaneForward
        (pairToPlane (periodicIsolatedPoint n)) ^ 2 :=
    div_nonneg hK (sq_nonneg _)
  have hrpow := pow_le_pow_left₀ hrad hr q
  have hcpow := pow_le_pow_left₀ hc_nonneg hc q
  have hc2pow := pow_le_pow_left₀ hc2_nonneg hc2 q
  linarith

/-- The same live `G_q` bracket is nonnegative at every periodic isolated
root.  It is named separately because multiplication by the Gaussian factor
must preserve order in the final root-series comparison. -/
theorem periodicIsolated_closedGridGqBracket_nonneg (q : ℕ) (n : ℤ) :
    0 ≤ 1 +
      (closedGridDerivedUsableRadius periodicNSRSSkeleton
        periodicNSRSSkeleton_contDiff (pairToPlane (periodicIsolatedPoint n)))⁻¹ ^ q +
      ((canonicalClosedTaylorRemainder periodicNSRSSkeleton
        (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
          periodicNSRSSkeleton_contDiff)
        (pairToPlane (periodicIsolatedPoint n)) + 1) /
        gluedPivotDerivativeCramerScale periodicPlaneForward
          (pairToPlane (periodicIsolatedPoint n))) ^ q +
      ((canonicalClosedTaylorRemainder periodicNSRSSkeleton
        (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
          periodicNSRSSkeleton_contDiff)
        (pairToPlane (periodicIsolatedPoint n)) + 1) /
        gluedPivotDerivativeCramerScale periodicPlaneForward
          (pairToPlane (periodicIsolatedPoint n)) ^ 2) ^ q := by
  have hsigma : 0 ≤ gluedPivotDerivativeCramerScale periodicPlaneForward
      (pairToPlane (periodicIsolatedPoint n)) :=
    (by norm_num : (0 : ℝ) ≤ (7 : ℝ)⁻¹).trans
      (periodicIsolated_gluedCramerScale_ge_inv_seven n)
  have hK : 0 ≤ canonicalClosedTaylorRemainder periodicNSRSSkeleton
      (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
        periodicNSRSSkeleton_contDiff)
      (pairToPlane (periodicIsolatedPoint n)) + 1 := by
    have hbase := one_le_canonicalClosedTaylorRemainder periodicNSRSSkeleton
      (hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
        periodicNSRSSkeleton_contDiff)
      (pairToPlane (periodicIsolatedPoint n))
    linarith
  have hrad : 0 ≤ (closedGridDerivedUsableRadius periodicNSRSSkeleton
      periodicNSRSSkeleton_contDiff (pairToPlane (periodicIsolatedPoint n)))⁻¹ := by
    exact inv_nonneg.mpr (le_trans (by norm_num : (0 : ℝ) ≤ (924 : ℝ)⁻¹)
      (periodicIsolated_closedGridUsableRadius_ge_inv_nine_twenty_four n))
  exact add_nonneg
    (add_nonneg
      (add_nonneg zero_le_one (pow_nonneg hrad _))
      (pow_nonneg (div_nonneg hK hsigma) _))
    (pow_nonneg (div_nonneg hK (sq_nonneg _)) _)

/-- Exact real-valued root envelope for the promoted `G_q` integrand.  Every
constant on the right has been derived in the preceding live-selector nodes;
the only decay factor is the already verified ambient Gaussian tail. -/
theorem periodicIsolated_closedGridIntrinsicGq_le_gaussianEnvelope (q : ℕ) (n : ℤ) :
    closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
      periodicNSRSSkeleton_contDiff (pairToPlane (periodicIsolatedPoint n)) ≤
      ((1 + (924 : ℝ) ^ q + (462 : ℝ) ^ q + (3234 : ℝ) ^ q) / Real.pi) *
        Real.exp (-((n : ℝ) ^ 2) / 2) := by
  let hgrid := hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
    periodicNSRSSkeleton_contDiff
  let B : ℝ := 1 +
      (closedGridDerivedUsableRadius periodicNSRSSkeleton
        periodicNSRSSkeleton_contDiff (pairToPlane (periodicIsolatedPoint n)))⁻¹ ^ q +
      ((canonicalClosedTaylorRemainder periodicNSRSSkeleton hgrid
        (pairToPlane (periodicIsolatedPoint n)) + 1) /
        gluedPivotDerivativeCramerScale periodicPlaneForward
          (pairToPlane (periodicIsolatedPoint n))) ^ q +
      ((canonicalClosedTaylorRemainder periodicNSRSSkeleton hgrid
        (pairToPlane (periodicIsolatedPoint n)) + 1) /
        gluedPivotDerivativeCramerScale periodicPlaneForward
          (pairToPlane (periodicIsolatedPoint n)) ^ 2) ^ q
  let C : ℝ := 1 + (924 : ℝ) ^ q + (462 : ℝ) ^ q + (3234 : ℝ) ^ q
  have hB : B ≤ C := by
    simpa [B, C, hgrid] using periodicIsolated_closedGridGqBracket_le q n
  have hBnonneg : 0 ≤ B := by
    simpa [B, hgrid] using periodicIsolated_closedGridGqBracket_nonneg q n
  have hgauss := periodicIsolated_gaussianWeight_le_integerGaussian n
  have hpi : 0 < Real.pi := Real.pi_pos
  change periodicNSRSSkeleton.gaussianWeight (pairToPlane (periodicIsolatedPoint n)) /
      periodicNSRSSkeleton.normalGram (pairToPlane (periodicIsolatedPoint n)) * B ≤ _
  rw [periodicNSRSSkeleton_normalGram_at_isolatedPoint]
  calc
    periodicNSRSSkeleton.gaussianWeight (pairToPlane (periodicIsolatedPoint n)) / Real.pi * B ≤
        (Real.exp (-((n : ℝ) ^ 2) / 2) / Real.pi) * B :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hgauss hpi.le) hBnonneg
    _ ≤ (Real.exp (-((n : ℝ) ^ 2) / 2) / Real.pi) * C :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    _ = C / Real.pi * Real.exp (-((n : ℝ) ^ 2) / 2) := by ring

/-- The exact isolated-root part of the periodic NSR-S intrinsic budget is
finite for every fixed exponent `q`.  This closes the root gate through the
live Cramer, Taylor, radius, and normal-Gram fields; it does not make any
claim about the separate noncompact sheet integral. -/
theorem periodic_liveRootSeries_ne_top (q : ℕ) :
    (∑' n : ℤ, periodicIsolatedIntrinsicGqValue q n) ≠ ∞ := by
  let C : ℝ := (1 + (924 : ℝ) ^ q + (462 : ℝ) ^ q + (3234 : ℝ) ^ q) / Real.pi
  apply periodic_liveRootSeries_ne_top_of_uniform_prefactor q C
  intro n
  change ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
    periodicNSRSSkeleton_contDiff (pairToPlane (periodicIsolatedPoint n))) ≤ _
  calc
    ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
        periodicNSRSSkeleton_contDiff (pairToPlane (periodicIsolatedPoint n))) ≤
        ENNReal.ofReal (C * Real.exp (-((n : ℝ) ^ 2) / 2)) := by
      apply ENNReal.ofReal_le_ofReal
      simpa [C] using periodicIsolated_closedGridIntrinsicGq_le_gaussianEnvelope q n
    _ = ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-((n : ℝ) ^ 2) / 2)) := by
      rw [ENNReal.ofReal_mul (by positivity)]

end

end VPSP.P2NSRSPeriodicRootEnvelope

#print axioms VPSP.P2NSRSPeriodicRootEnvelope.periodicIsolated_gluedCramerScale_ge_inv_seven
#print axioms VPSP.P2NSRSPeriodicRootEnvelope.periodicIsolated_canonicalTaylorRemainder_add_one_le_sixty_six
#print axioms VPSP.P2NSRSPeriodicRootEnvelope.periodicIsolated_remainder_div_gluedCramerScale_le_four_sixty_two
#print axioms VPSP.P2NSRSPeriodicRootEnvelope.periodicIsolated_remainder_div_gluedCramerScale_sq_le_three_two_three_four
#print axioms VPSP.P2NSRSPeriodicRootEnvelope.periodicIsolated_closedGridUsableRadius_ge_inv_nine_twenty_four
#print axioms VPSP.P2NSRSPeriodicRootEnvelope.periodicIsolated_closedGridUsableRadius_inv_le_nine_twenty_four
#print axioms VPSP.P2NSRSPeriodicRootEnvelope.periodicIsolated_closedGridGqBracket_le
#print axioms VPSP.P2NSRSPeriodicRootEnvelope.periodicIsolated_closedGridGqBracket_nonneg
#print axioms VPSP.P2NSRSPeriodicRootEnvelope.periodicIsolated_closedGridIntrinsicGq_le_gaussianEnvelope
#print axioms VPSP.P2NSRSPeriodicRootEnvelope.periodic_liveRootSeries_ne_top
