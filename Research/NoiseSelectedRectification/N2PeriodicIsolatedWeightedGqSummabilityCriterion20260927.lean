import Research.NoiseSelectedRectification.N2PeriodicSelectedIsolatedGlobalGqCoefficientObstruction20260927
import Research.NoiseSelectedRectification.P2NSRSPeriodicGaussianPacking

/-! A quantitative target for a sharper same-owner isolated likelihood
certificate: any root coefficient dominated by a fixed multiple of a
quarter-Gaussian reciprocal remains summable against the live intrinsic Gq. -/

namespace VPSP.N2PeriodicIsolatedWeightedGqSummabilityCriterion20260927

open scoped ENNReal
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicBudgetReduction
open VPSP.P2NSRSPeriodicRootEnvelope
open VPSP.P2NSRSClosedGridTaylor

noncomputable section

theorem summable_periodic_quarterGaussian :
    Summable (fun k : ℤ => Real.exp (-((k : ℝ) ^ 2) / 4)) := by
  have ht : 0 < (1 / (4 * Real.pi) : ℝ) := by positivity
  have htheta := summable_pow_mul_jacobiTheta₂_term_bound 0 ht 0
  convert htheta using 1
  ext k
  simp only [pow_zero, one_mul]
  congr 1
  field_simp [Real.pi_ne_zero]
  ring

theorem periodic_quarterGaussian_tsum_ne_top :
    (∑' k : ℤ, ENNReal.ofReal (Real.exp (-((k : ℝ) ^ 2) / 4))) ≠ ∞ :=
  summable_periodic_quarterGaussian.tsum_ofReal_ne_top

/-- This weights the *live* intrinsic `G_q` value at each literal isolated
root, not a profile proxy. The quarter-exponential factor still leaves a
summable Gaussian tail. -/
theorem periodic_liveRootGq_quarterWeighted_tsum_ne_top (q : ℕ) :
    (∑' k : ℤ,
      ENNReal.ofReal (Real.exp (((k : ℝ) ^ 2) / 4)) *
        periodicIsolatedIntrinsicGqValue q k) ≠ ∞ := by
  let C : ℝ := (1 + (924 : ℝ) ^ q + (462 : ℝ) ^ q + (3234 : ℝ) ^ q) / Real.pi
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hterm : ∀ k : ℤ,
      ENNReal.ofReal (Real.exp (((k : ℝ) ^ 2) / 4)) *
        periodicIsolatedIntrinsicGqValue q k ≤
      ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-((k : ℝ) ^ 2) / 4)) := by
    intro k
    have hG := periodicIsolated_closedGridIntrinsicGq_le_gaussianEnvelope q k
    have hprod : Real.exp (((k : ℝ) ^ 2) / 4) *
        closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
          periodicNSRSSkeleton_contDiff (pairToPlane (periodicIsolatedPoint k)) ≤
        C * Real.exp (-((k : ℝ) ^ 2) / 4) := by
      calc
        _ ≤ Real.exp (((k : ℝ) ^ 2) / 4) *
            (C * Real.exp (-((k : ℝ) ^ 2) / 2)) :=
              mul_le_mul_of_nonneg_left (by simpa [C] using hG) (Real.exp_pos _).le
        _ = C * (Real.exp (((k : ℝ) ^ 2) / 4) *
            Real.exp (-((k : ℝ) ^ 2) / 2)) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    simpa only [periodicIsolatedIntrinsicGqValue,
      ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_mul hC] using ENNReal.ofReal_le_ofReal hprod
  apply ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top periodic_quarterGaussian_tsum_ne_top)
  calc
    _ ≤ ∑' k : ℤ,
        ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-((k : ℝ) ^ 2) / 4)) :=
          ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal C *
        (∑' k : ℤ, ENNReal.ofReal (Real.exp (-((k : ℝ) ^ 2) / 4))) :=
          ENNReal.tsum_mul_left

/-- Minimal usable per-root interface for replacing the coarse global
Gaussian cancellation: a coefficient with at most quarter-quadratic growth
can be summed against the actual intrinsic root `G_q` budget. -/
theorem periodic_liveRootGq_tsum_ne_top_of_quarterCoefficient
    (q : ℕ) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (a : ℤ → ℝ≥0∞)
    (ha : ∀ k : ℤ,
      a k ≤ C * ENNReal.ofReal (Real.exp (((k : ℝ) ^ 2) / 4))) :
    (∑' k : ℤ, a k * periodicIsolatedIntrinsicGqValue q k) ≠ ∞ := by
  apply ne_top_of_le_ne_top
    (ENNReal.mul_ne_top hC (periodic_liveRootGq_quarterWeighted_tsum_ne_top q))
  calc
    _ ≤ ∑' k : ℤ,
        C * (ENNReal.ofReal (Real.exp (((k : ℝ) ^ 2) / 4)) *
          periodicIsolatedIntrinsicGqValue q k) := by
      apply ENNReal.tsum_le_tsum
      intro k
      calc
        a k * periodicIsolatedIntrinsicGqValue q k ≤
          (C * ENNReal.ofReal (Real.exp (((k : ℝ) ^ 2) / 4))) *
            periodicIsolatedIntrinsicGqValue q k :=
              by simpa only [mul_comm] using
                (mul_le_mul_right (ha k) (periodicIsolatedIntrinsicGqValue q k))
        _ = _ := by ring
    _ = C * (∑' k : ℤ,
        ENNReal.ofReal (Real.exp (((k : ℝ) ^ 2) / 4)) *
          periodicIsolatedIntrinsicGqValue q k) := ENNReal.tsum_mul_left

/-- Caller-facing global budget gate. A later sharper actual-owner theorem
must supply `hcell` with the source likelihood at each root and `ha` for its
coefficient. The countable step then requires no further geometry. -/
theorem rootLikelihood_tsum_ne_top_of_quarterWeighted_sameOwnerGq
    (q : ℕ) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (a mass : ℤ → ℝ≥0∞)
    (ha : ∀ k : ℤ,
      a k ≤ C * ENNReal.ofReal (Real.exp (((k : ℝ) ^ 2) / 4)))
    (hcell : ∀ k : ℤ,
      mass k ≤ a k * periodicIsolatedIntrinsicGqValue q k) :
    (∑' k : ℤ, mass k) ≠ ∞ := by
  apply ne_top_of_le_ne_top
    (periodic_liveRootGq_tsum_ne_top_of_quarterCoefficient q C hC a ha)
  exact ENNReal.tsum_le_tsum hcell

end
end VPSP.N2PeriodicIsolatedWeightedGqSummabilityCriterion20260927

#print axioms VPSP.N2PeriodicIsolatedWeightedGqSummabilityCriterion20260927.summable_periodic_quarterGaussian
#print axioms VPSP.N2PeriodicIsolatedWeightedGqSummabilityCriterion20260927.periodic_liveRootGq_quarterWeighted_tsum_ne_top
#print axioms VPSP.N2PeriodicIsolatedWeightedGqSummabilityCriterion20260927.periodic_liveRootGq_tsum_ne_top_of_quarterCoefficient
#print axioms VPSP.N2PeriodicIsolatedWeightedGqSummabilityCriterion20260927.rootLikelihood_tsum_ne_top_of_quarterWeighted_sameOwnerGq
