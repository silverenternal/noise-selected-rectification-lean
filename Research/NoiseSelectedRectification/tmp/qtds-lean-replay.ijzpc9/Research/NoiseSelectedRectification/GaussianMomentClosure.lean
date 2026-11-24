import Research.NoiseSelectedRectification.GaussianRadialTwistProbability
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Exact Gaussian moment closure for radial-twist estimates

This file replaces the finite arithmetic placeholders used by the radial-twist
energy estimates with genuine integrals under the project's normalized planar
Gaussian law.  The proof has three layers:

1. `iteratedDeriv_mgf_zero` identifies moments with derivatives of the exact
   standard-Gaussian MGF `exp (t²/2)`.
2. A polynomial recurrence certifies those derivatives and yields the even
   moments through order ten.
3. The product-Gaussian identity and the binomial theorem give radial moments
   through order five, from which the constants `16` and `768` follow as
   actual integral equalities.

No numerical moment is introduced as an assumption.
-/

namespace VPSP.GaussianMomentClosure

open MeasureTheory ProbabilityTheory Real Polynomial
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.GaussianRadialTwistProbability

noncomputable section

/-- Polynomial factor in the `n`th derivative of `exp (t²/2)`. -/
def gaussianDerivativePolynomial : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => (gaussianDerivativePolynomial n).derivative +
      X * gaussianDerivativePolynomial n

private def standardGaussianMGF (t : ℝ) : ℝ :=
  Real.exp (t ^ 2 / 2)

private lemma hasDerivAt_standardGaussianMGF (t : ℝ) :
    HasDerivAt standardGaussianMGF (t * standardGaussianMGF t) t := by
  unfold standardGaussianMGF
  convert ((hasDerivAt_pow 2 t).div_const 2).exp using 1
  ring

/-- Every derivative of the standard-Gaussian MGF is its MGF times the
explicit recursively generated polynomial. -/
theorem iteratedDeriv_standardGaussianMGF (n : ℕ) :
    iteratedDeriv n standardGaussianMGF =
      fun t => (gaussianDerivativePolynomial n).eval t * standardGaussianMGF t := by
  induction n with
  | zero => simp [iteratedDeriv_zero, gaussianDerivativePolynomial]
  | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      funext t
      have hd := ((gaussianDerivativePolynomial n).hasDerivAt t).mul
        (hasDerivAt_standardGaussianMGF t)
      change deriv ((fun x => (gaussianDerivativePolynomial n).eval x) *
        standardGaussianMGF) t = _
      rw [hd.deriv]
      simp only [gaussianDerivativePolynomial, eval_add, eval_mul, eval_X]
      ring

/-- MGF derivatives give every one-dimensional standard-Gaussian moment.
The right side is a finite polynomial evaluation, not an assumed moment
table. -/
theorem standardGaussianMoment_eq_polynomial (n : ℕ) :
    ∫ x : ℝ, x ^ n ∂gaussianReal 0 1 =
      (gaussianDerivativePolynomial n).eval 0 := by
  change (gaussianReal 0 1)[id ^ n] = _
  rw [← iteratedDeriv_mgf_zero (by simp), mgf_id_gaussianReal]
  simp only [zero_mul, zero_add, NNReal.coe_one, one_mul]
  change iteratedDeriv n standardGaussianMGF 0 = _
  rw [iteratedDeriv_standardGaussianMGF]
  simp [standardGaussianMGF]

theorem standardGaussianMoment_two :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  rw [standardGaussianMoment_eq_polynomial]
  norm_num [gaussianDerivativePolynomial]

theorem standardGaussianMoment_four :
    ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1 = 3 := by
  rw [standardGaussianMoment_eq_polynomial]
  norm_num [gaussianDerivativePolynomial]

theorem standardGaussianMoment_six :
    ∫ x : ℝ, x ^ 6 ∂gaussianReal 0 1 = 15 := by
  rw [standardGaussianMoment_eq_polynomial]
  norm_num [gaussianDerivativePolynomial]

theorem standardGaussianMoment_eight :
    ∫ x : ℝ, x ^ 8 ∂gaussianReal 0 1 = 105 := by
  rw [standardGaussianMoment_eq_polynomial]
  norm_num [gaussianDerivativePolynomial]

theorem standardGaussianMoment_ten :
    ∫ x : ℝ, x ^ 10 ∂gaussianReal 0 1 = 945 := by
  rw [standardGaussianMoment_eq_polynomial]
  norm_num [gaussianDerivativePolynomial]

private lemma integrable_standardGaussian_pow (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 1) := by
  exact integrable_pow_of_mem_interior_integrableExpSet (by simp) n

private def radialMonomial (n k : ℕ) (z : ℝ × ℝ) : ℝ :=
  (n.choose k : ℝ) * (z.1 ^ (2 * k) * z.2 ^ (2 * (n - k)))

private lemma radiusSquared_pow_eq_sum (n : ℕ) (z : ℝ × ℝ) :
    radiusSquared z ^ n =
      ∑ k ∈ Finset.range (n + 1), radialMonomial n k z := by
  rw [radiusSquared, add_pow]
  apply Finset.sum_congr rfl
  intro k _hk
  unfold radialMonomial
  rw [← pow_mul, ← pow_mul]
  ring

private lemma integrable_radialMonomial (n k : ℕ) :
    Integrable (radialMonomial n k)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have h := (integrable_standardGaussian_pow (2 * k)).mul_prod
    (integrable_standardGaussian_pow (2 * (n - k)))
  exact h.const_mul (n.choose k : ℝ)

/-- Every natural power of the squared radius is integrable under the exact
planar Gaussian law used by the model. -/
theorem integrable_radiusSquared_pow (n : ℕ) :
    Integrable (fun z : ℝ × ℝ => radiusSquared z ^ n)
      standardGaussianMeasure := by
  rw [standardGaussianMeasure_eq_prod]
  have hs : Integrable
      (fun z : ℝ × ℝ => ∑ k ∈ Finset.range (n + 1), radialMonomial n k z)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    apply integrable_finsetSum
    intro k _hk
    exact integrable_radialMonomial n k
  apply hs.congr
  filter_upwards with z
  exact (radiusSquared_pow_eq_sum n z).symm

/-- Product integration plus the exact one-dimensional MGF moments gives a
finite formula for every radial moment. -/
theorem radialMoment_eq_sum (n : ℕ) :
    ∫ z : ℝ × ℝ, radiusSquared z ^ n ∂standardGaussianMeasure =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
        (gaussianDerivativePolynomial (2 * k)).eval 0 *
        (gaussianDerivativePolynomial (2 * (n - k))).eval 0 := by
  rw [standardGaussianMeasure_eq_prod]
  calc
    (∫ z : ℝ × ℝ, radiusSquared z ^ n
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) =
        ∫ z : ℝ × ℝ, ∑ k ∈ Finset.range (n + 1), radialMonomial n k z
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
      apply integral_congr_ae
      filter_upwards with z
      exact radiusSquared_pow_eq_sum n z
    _ = ∑ k ∈ Finset.range (n + 1), ∫ z : ℝ × ℝ, radialMonomial n k z
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
      apply integral_finsetSum
      intro k _hk
      exact integrable_radialMonomial n k
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _hk
      unfold radialMonomial
      rw [integral_const_mul]
      rw [integral_prod_mul (fun x : ℝ => x ^ (2 * k))
        (fun y : ℝ => y ^ (2 * (n - k)))]
      rw [standardGaussianMoment_eq_polynomial, standardGaussianMoment_eq_polynomial]
      ring

theorem radialMoment_one :
    ∫ z : ℝ × ℝ, radiusSquared z ∂standardGaussianMeasure = 2 := by
  convert radialMoment_eq_sum 1 using 1
  · simp
  · norm_num [Finset.sum_range_succ, gaussianDerivativePolynomial]

theorem radialMoment_two :
    ∫ z : ℝ × ℝ, radiusSquared z ^ 2 ∂standardGaussianMeasure = 8 := by
  rw [radialMoment_eq_sum]
  norm_num [Finset.sum_range_succ, gaussianDerivativePolynomial]

theorem radialMoment_three :
    ∫ z : ℝ × ℝ, radiusSquared z ^ 3 ∂standardGaussianMeasure = 48 := by
  rw [radialMoment_eq_sum]
  norm_num [Finset.sum_range_succ, gaussianDerivativePolynomial]

theorem radialMoment_four :
    ∫ z : ℝ × ℝ, radiusSquared z ^ 4 ∂standardGaussianMeasure = 384 := by
  rw [radialMoment_eq_sum]
  norm_num [Finset.sum_range_succ, Nat.choose, gaussianDerivativePolynomial]

theorem radialMoment_five :
    ∫ z : ℝ × ℝ, radiusSquared z ^ 5 ∂standardGaussianMeasure = 3840 := by
  rw [radialMoment_eq_sum]
  norm_num [Finset.sum_range_succ, Nat.choose, gaussianDerivativePolynomial]

/-- The former arithmetic constant `16` is the exact squared-tangent integral
under `standardGaussianMeasure`. -/
theorem twistTangent_radialMoment_integral :
    ∫ z : ℝ × ℝ, radiusSquared z * (radiusSquared z - 4) ^ 2
      ∂standardGaussianMeasure = 16 := by
  rw [show (fun z : ℝ × ℝ => radiusSquared z * (radiusSquared z - 4) ^ 2) =
    fun z => radiusSquared z ^ 3 - 8 * radiusSquared z ^ 2 + 16 * radiusSquared z by
      funext z
      ring]
  have h1 : Integrable (fun z : ℝ × ℝ => radiusSquared z) standardGaussianMeasure := by
    simpa using integrable_radiusSquared_pow 1
  have h2 := integrable_radiusSquared_pow 2
  have h3 := integrable_radiusSquared_pow 3
  calc
    (∫ z : ℝ × ℝ, radiusSquared z ^ 3 - 8 * radiusSquared z ^ 2 +
        16 * radiusSquared z ∂standardGaussianMeasure) =
        (∫ z : ℝ × ℝ, radiusSquared z ^ 3 - 8 * radiusSquared z ^ 2
          ∂standardGaussianMeasure) +
        ∫ z : ℝ × ℝ, 16 * radiusSquared z ∂standardGaussianMeasure := by
      exact integral_add (h3.sub (h2.const_mul 8)) (h1.const_mul 16)
    _ = ((∫ z : ℝ × ℝ, radiusSquared z ^ 3 ∂standardGaussianMeasure) -
        ∫ z : ℝ × ℝ, 8 * radiusSquared z ^ 2 ∂standardGaussianMeasure) +
        ∫ z : ℝ × ℝ, 16 * radiusSquared z ∂standardGaussianMeasure := by
      rw [integral_sub h3 (h2.const_mul 8)]
    _ = 16 := by
      simp only [integral_const_mul]
      rw [radialMoment_three, radialMoment_two, radialMoment_one]
      norm_num

/-- The former arithmetic remainder constant `768` is the exact fourth-order
radial-twist remainder integral under `standardGaussianMeasure`. -/
theorem twistMapRemainder_radialMoment_integral :
    ∫ z : ℝ × ℝ, radiusSquared z * (radiusSquared z - 4) ^ 4
      ∂standardGaussianMeasure = 768 := by
  rw [show (fun z : ℝ × ℝ => radiusSquared z * (radiusSquared z - 4) ^ 4) =
    fun z => (((radiusSquared z ^ 5 - 16 * radiusSquared z ^ 4) +
      96 * radiusSquared z ^ 3) - 256 * radiusSquared z ^ 2) +
      256 * radiusSquared z by
      funext z
      ring]
  have h1 : Integrable (fun z : ℝ × ℝ => radiusSquared z) standardGaussianMeasure := by
    simpa using integrable_radiusSquared_pow 1
  have h2 := integrable_radiusSquared_pow 2
  have h3 := integrable_radiusSquared_pow 3
  have h4 := integrable_radiusSquared_pow 4
  have h5 := integrable_radiusSquared_pow 5
  calc
    (∫ z : ℝ × ℝ, radiusSquared z ^ 5 - 16 * radiusSquared z ^ 4 +
        96 * radiusSquared z ^ 3 - 256 * radiusSquared z ^ 2 +
        256 * radiusSquared z ∂standardGaussianMeasure) =
        (∫ z : ℝ × ℝ, radiusSquared z ^ 5 - 16 * radiusSquared z ^ 4 +
          96 * radiusSquared z ^ 3 - 256 * radiusSquared z ^ 2
          ∂standardGaussianMeasure) +
        ∫ z : ℝ × ℝ, 256 * radiusSquared z ∂standardGaussianMeasure := by
      exact integral_add
        (((h5.sub (h4.const_mul 16)).add (h3.const_mul 96)).sub
          (h2.const_mul 256)) (h1.const_mul 256)
    _ = ((∫ z : ℝ × ℝ, radiusSquared z ^ 5 - 16 * radiusSquared z ^ 4 +
          96 * radiusSquared z ^ 3 ∂standardGaussianMeasure) -
        ∫ z : ℝ × ℝ, 256 * radiusSquared z ^ 2 ∂standardGaussianMeasure) +
        ∫ z : ℝ × ℝ, 256 * radiusSquared z ∂standardGaussianMeasure := by
      congr 1
      exact integral_sub ((h5.sub (h4.const_mul 16)).add (h3.const_mul 96))
        (h2.const_mul 256)
    _ = (((∫ z : ℝ × ℝ, radiusSquared z ^ 5 - 16 * radiusSquared z ^ 4
          ∂standardGaussianMeasure) +
        ∫ z : ℝ × ℝ, 96 * radiusSquared z ^ 3 ∂standardGaussianMeasure) -
        ∫ z : ℝ × ℝ, 256 * radiusSquared z ^ 2 ∂standardGaussianMeasure) +
        ∫ z : ℝ × ℝ, 256 * radiusSquared z ∂standardGaussianMeasure := by
      congr 2
      exact integral_add (h5.sub (h4.const_mul 16)) (h3.const_mul 96)
    _ = ((((∫ z : ℝ × ℝ, radiusSquared z ^ 5 ∂standardGaussianMeasure) -
        ∫ z : ℝ × ℝ, 16 * radiusSquared z ^ 4 ∂standardGaussianMeasure) +
        ∫ z : ℝ × ℝ, 96 * radiusSquared z ^ 3 ∂standardGaussianMeasure) -
        ∫ z : ℝ × ℝ, 256 * radiusSquared z ^ 2 ∂standardGaussianMeasure) +
        ∫ z : ℝ × ℝ, 256 * radiusSquared z ∂standardGaussianMeasure := by
      rw [integral_sub h5 (h4.const_mul 16)]
    _ = 768 := by
      simp only [integral_const_mul]
      rw [radialMoment_five, radialMoment_four, radialMoment_three,
        radialMoment_two, radialMoment_one]
      norm_num

end

end VPSP.GaussianMomentClosure

#print axioms VPSP.GaussianMomentClosure.standardGaussianMoment_eq_polynomial
#print axioms VPSP.GaussianMomentClosure.standardGaussianMoment_six
#print axioms VPSP.GaussianMomentClosure.radialMoment_eq_sum
#print axioms VPSP.GaussianMomentClosure.radialMoment_five
#print axioms VPSP.GaussianMomentClosure.twistTangent_radialMoment_integral
#print axioms VPSP.GaussianMomentClosure.twistMapRemainder_radialMoment_integral
