import Research.NoiseSelectedRectification.P2NSRSPeriodicBudgetGeometry
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# Integer-Gaussian packing for the periodic NSR-S witness

This is the tail atom needed by the literal isolated-root calculation.  It
proves summability of the actual integer Gaussian appearing in
`P2NSRSPeriodicBudgetGeometry`; it does not identify that Gaussian with the
full live `G_q` value.  The latter still requires uniform bounds for the
derived Cramer and closed-grid Taylor fields.

The proof specializes Mathlib's theta-series summability lemma at zero shift
and positive quadratic temperature `1 / (2*pi)`.  Thus the imported analytic
fact is exactly a Gaussian packing estimate, not an assumed atlas envelope.
-/

namespace VPSP.P2NSRSPeriodicGaussianPacking

open MeasureTheory
open scoped BigOperators ENNReal
open VPSP.P2NSRSPeriodicBudgetReduction

noncomputable section

/-- The actual integer Gaussian used by the periodic isolated-root tail is
summable.  This is the analytic packing input which will later be combined
with a separately proved *live* `G_q` prefactor bound. -/
theorem summable_periodic_integerGaussian :
    Summable (fun n : ℤ => Real.exp (-((n : ℝ) ^ 2) / 2)) := by
  have htemperature : 0 < (1 / (2 * Real.pi) : ℝ) := by positivity
  have htheta := summable_pow_mul_jacobiTheta₂_term_bound 0 htemperature 0
  convert htheta using 1
  ext n
  simp only [pow_zero, one_mul]
  congr 1
  field_simp [Real.pi_ne_zero]
  ring

/-- The corresponding extended-nonnegative root mass is finite.  Keeping
this separate from the real-series statement makes the next domination node
match the literal Hausdorff masses used by `HasClosedGridIntrinsicGqBudget`. -/
theorem periodic_integerGaussian_tsum_ne_top :
    (∑' n : ℤ, ENNReal.ofReal (Real.exp (-((n : ℝ) ^ 2) / 2))) ≠ ∞ :=
  summable_periodic_integerGaussian.tsum_ofReal_ne_top

/-- The exact bridge from a future uniform **live** prefactor bound to the
root-series gate in `P2NSRSPeriodicBudgetReduction`.  The premise concerns
`periodicIsolatedIntrinsicGqValue` itself, so this theorem cannot accidentally
revive a profile proxy or a hand-written atlas weight. -/
theorem periodic_liveRootSeries_ne_top_of_uniform_prefactor
    (q : ℕ) (C : ℝ)
    (hdom : ∀ n : ℤ,
      periodicIsolatedIntrinsicGqValue q n ≤
        ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-((n : ℝ) ^ 2) / 2))) :
    (∑' n : ℤ, periodicIsolatedIntrinsicGqValue q n) ≠ ∞ := by
  apply ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top periodic_integerGaussian_tsum_ne_top)
  calc
    (∑' n : ℤ, periodicIsolatedIntrinsicGqValue q n) ≤
        ∑' n : ℤ, ENNReal.ofReal C *
          ENNReal.ofReal (Real.exp (-((n : ℝ) ^ 2) / 2)) :=
      ENNReal.tsum_le_tsum hdom
    _ = ENNReal.ofReal C *
        (∑' n : ℤ, ENNReal.ofReal (Real.exp (-((n : ℝ) ^ 2) / 2))) :=
      ENNReal.tsum_mul_left

end

end VPSP.P2NSRSPeriodicGaussianPacking

#print axioms VPSP.P2NSRSPeriodicGaussianPacking.summable_periodic_integerGaussian
#print axioms VPSP.P2NSRSPeriodicGaussianPacking.periodic_liveRootSeries_ne_top_of_uniform_prefactor
