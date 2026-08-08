import Mathlib

/-!
# Finite-noise ordering of odd Hermite--Hodge bands

For a source correlation `r` and interpolation time `t`, the candidate exact
rectification multiplier of odd Hermite degree `2k+1` has pointwise integrand

`(r / q) * (a^2 / q)^k`,

where `a = t + (1-t)r` and
`q = a^2 + (1-t)^2(1-r^2)`.  This file proves, without a Taylor expansion,
that the ratio lies strictly between zero and one for `0 < r < 1` and
`0 <= t < 1`.  Hence every successively higher odd band is damped more at
every interior interpolation time.

This is the scalar finite-noise part of the proposed rectification/Hodge
bridge.  It does *not* identify these integrands with the Fréchet derivative
of the nonlinear rectification operator; that analytic boundary is stated in
`LINEARIZED_RECTIFICATION_HODGE_THEOREM.md`.
-/

namespace VPSP.HermiteFiniteNoiseOrdering

/-- Correlated-source coefficient along the linear interpolation. -/
noncomputable def interpolationCoefficient (r t : ℝ) : ℝ :=
  t + (1 - t) * r

/-- Variance of the unperturbed interpolation. -/
noncomputable def interpolationVariance (r t : ℝ) : ℝ :=
  interpolationCoefficient r t ^ 2 + (1 - t) ^ 2 * (1 - r ^ 2)

/-- The band ratio whose powers distinguish odd Hermite degrees. -/
noncomputable def bandRatio (r t : ℝ) : ℝ :=
  interpolationCoefficient r t ^ 2 / interpolationVariance r t

/-- Pointwise candidate multiplier integrand for odd degree `2k+1`. -/
noncomputable def oddBandIntegrand (r t : ℝ) (k : ℕ) : ℝ :=
  (r / interpolationVariance r t) * bandRatio r t ^ k

/-- Candidate finite-noise endpoint multiplier of odd degree `2k+1`. -/
noncomputable def oddBandMultiplier (r : ℝ) (k : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, oddBandIntegrand r t k

theorem interpolationCoefficient_pos {r t : ℝ}
    (hr0 : 0 < r) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 < interpolationCoefficient r t := by
  unfold interpolationCoefficient
  have hrest : 0 < 1 - t := sub_pos.mpr ht1
  positivity

theorem interpolationCoefficient_pos_closed {r t : ℝ}
    (hr0 : 0 < r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < interpolationCoefficient r t := by
  rcases ht1.eq_or_lt with rfl | ht1
  · simp [interpolationCoefficient]
  · exact interpolationCoefficient_pos hr0 ht0 ht1

theorem interpolationVariance_gt_sq {r t : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (ht1 : t < 1) :
    interpolationCoefficient r t ^ 2 < interpolationVariance r t := by
  unfold interpolationVariance
  have ht : 0 < (1 - t) ^ 2 := sq_pos_of_pos (sub_pos.mpr ht1)
  have hr : 0 < 1 - r ^ 2 := by nlinarith
  nlinarith [mul_pos ht hr]

theorem interpolationVariance_pos {r t : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 < interpolationVariance r t := by
  have ha := interpolationCoefficient_pos hr0 ht0 ht1
  have hgt := interpolationVariance_gt_sq hr0 hr1 ht1
  nlinarith [sq_pos_of_pos ha]

theorem interpolationVariance_pos_closed {r t : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < interpolationVariance r t := by
  unfold interpolationVariance
  have ha := interpolationCoefficient_pos_closed hr0 ht0 ht1
  have hnoise : 0 ≤ (1 - t) ^ 2 * (1 - r ^ 2) :=
    mul_nonneg (sq_nonneg _) (by nlinarith)
  nlinarith [sq_pos_of_pos ha]

theorem source_sq_le_interpolationVariance {r t : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    r ^ 2 ≤ interpolationVariance r t := by
  have ha_ge : r ≤ interpolationCoefficient r t := by
    unfold interpolationCoefficient
    nlinarith
  have ha_nonneg : 0 ≤ interpolationCoefficient r t :=
    (interpolationCoefficient_pos_closed hr0 ht0 ht1).le
  have hnoise : 0 ≤ (1 - t) ^ 2 * (1 - r ^ 2) :=
    mul_nonneg (sq_nonneg _) (by nlinarith)
  unfold interpolationVariance
  nlinarith [sq_le_sq₀ hr0.le ha_nonneg |>.2 ha_ge]

theorem continuousOn_oddBandIntegrand {r : ℝ} (k : ℕ) (hr0 : 0 < r) (hr1 : r < 1) :
    ContinuousOn (fun t => oddBandIntegrand r t k) (Set.Icc (0 : ℝ) 1) := by
  have ha : Continuous (fun t : ℝ => interpolationCoefficient r t) := by
    unfold interpolationCoefficient
    fun_prop
  have hq : Continuous (fun t : ℝ => interpolationVariance r t) := by
    unfold interpolationVariance
    fun_prop
  have hq0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, interpolationVariance r t ≠ 0 := by
    intro t ht
    exact ne_of_gt (interpolationVariance_pos_closed hr0 hr1 ht.1 ht.2)
  unfold oddBandIntegrand bandRatio
  fun_prop

theorem bandRatio_pos {r t : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 < bandRatio r t := by
  unfold bandRatio
  exact div_pos (sq_pos_of_pos (interpolationCoefficient_pos hr0 ht0 ht1))
    (interpolationVariance_pos hr0 hr1 ht0 ht1)

theorem bandRatio_lt_one {r t : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    bandRatio r t < 1 := by
  unfold bandRatio
  exact (div_lt_one (interpolationVariance_pos hr0 hr1 ht0 ht1)).mpr
    (interpolationVariance_gt_sq hr0 hr1 ht1)

theorem bandRatio_nonneg_closed {r t : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ bandRatio r t := by
  unfold bandRatio
  exact div_nonneg (sq_nonneg _)
    (interpolationVariance_pos_closed hr0 hr1 ht0 ht1).le

theorem bandRatio_le_one_closed {r t : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    bandRatio r t ≤ 1 := by
  unfold bandRatio interpolationVariance
  have hnoise : 0 ≤ (1 - t) ^ 2 * (1 - r ^ 2) :=
    mul_nonneg (sq_nonneg _) (by nlinarith)
  have hq : 0 < interpolationCoefficient r t ^ 2 +
      (1 - t) ^ 2 * (1 - r ^ 2) := by
    simpa [interpolationVariance] using
      interpolationVariance_pos_closed hr0 hr1 ht0 ht1
  rw [div_le_one hq]
  linarith

theorem oddBandIntegrand_pos {r t : ℝ} (k : ℕ)
    (hr0 : 0 < r) (hr1 : r < 1) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 < oddBandIntegrand r t k := by
  unfold oddBandIntegrand
  exact mul_pos (div_pos hr0 (interpolationVariance_pos hr0 hr1 ht0 ht1))
    (pow_pos (bandRatio_pos hr0 hr1 ht0 ht1) k)

theorem oddBandIntegrand_nonneg_closed {r t : ℝ} (k : ℕ)
    (hr0 : 0 < r) (hr1 : r < 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ oddBandIntegrand r t k := by
  unfold oddBandIntegrand
  exact mul_nonneg
    (div_nonneg hr0.le (interpolationVariance_pos_closed hr0 hr1 ht0 ht1).le)
    (pow_nonneg (bandRatio_nonneg_closed hr0 hr1 ht0 ht1) k)

/-- Uniform endpoint bound after the apparent `(1-t)^{-1}` cancellation.
The bound is independent of the Hermite band. -/
theorem oddBandIntegrand_le_inv_source {r t : ℝ} (k : ℕ)
    (hr0 : 0 < r) (hr1 : r < 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    oddBandIntegrand r t k ≤ 1 / r := by
  have hq : 0 < interpolationVariance r t :=
    interpolationVariance_pos_closed hr0 hr1 ht0 ht1
  have hpref : r / interpolationVariance r t ≤ 1 / r := by
    rw [div_le_div_iff₀ hq hr0]
    simpa [one_mul, pow_two] using
      source_sq_le_interpolationVariance hr0 hr1 ht0 ht1
  have hratio_nonneg := bandRatio_nonneg_closed hr0 hr1 ht0 ht1
  have hratio_le := bandRatio_le_one_closed hr0 hr1 ht0 ht1
  unfold oddBandIntegrand
  calc
    r / interpolationVariance r t * bandRatio r t ^ k ≤
        r / interpolationVariance r t * 1 := by
      exact mul_le_mul_of_nonneg_left (pow_le_one₀ hratio_nonneg hratio_le)
        (div_nonneg hr0.le hq.le)
    _ ≤ 1 / r := by simpa using hpref

/-- The final interpolation interval has uniformly vanishing contribution.
This certifies endpoint integrability of the cancelled candidate derivative;
it does not assume or prove the nonlinear difference-quotient remainder. -/
theorem endpoint_tail_integral_le {r eta : ℝ} (k : ℕ)
    (hr0 : 0 < r) (hr1 : r < 1) (heta0 : 0 ≤ eta) (heta1 : eta ≤ 1) :
    (∫ t in (1 - eta)..1, oddBandIntegrand r t k) ≤ eta / r := by
  have hab : 1 - eta ≤ (1 : ℝ) := by linarith
  have hsubset : Set.Icc (1 - eta) (1 : ℝ) ⊆ Set.Icc (0 : ℝ) 1 := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  have hfint : IntervalIntegrable (fun t => oddBandIntegrand r t k)
      MeasureTheory.volume (1 - eta) 1 :=
    ((continuousOn_oddBandIntegrand k hr0 hr1).mono hsubset).intervalIntegrable_of_Icc hab
  have hgint : IntervalIntegrable (fun _ : ℝ => 1 / r)
      MeasureTheory.volume (1 - eta) 1 := intervalIntegrable_const
  calc
    (∫ t in (1 - eta)..1, oddBandIntegrand r t k) ≤
        ∫ _t in (1 - eta)..1, (1 / r : ℝ) := by
      exact intervalIntegral.integral_mono_on hab hfint hgint fun t ht =>
        oddBandIntegrand_le_inv_source k hr0 hr1 (by linarith [ht.1]) ht.2
    _ = eta / r := by
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      ring

/-- The pointwise finite-noise multiplier is strictly smaller in the next odd
Hermite band.  This is an exact inequality, not an infinitesimal expansion. -/
theorem oddBandIntegrand_succ_lt {r t : ℝ} (k : ℕ)
    (hr0 : 0 < r) (hr1 : r < 1) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    oddBandIntegrand r t (k + 1) < oddBandIntegrand r t k := by
  rw [oddBandIntegrand, oddBandIntegrand, pow_succ]
  have hpref : 0 < r / interpolationVariance r t :=
    div_pos hr0 (interpolationVariance_pos hr0 hr1 ht0 ht1)
  apply mul_lt_mul_of_pos_left _ hpref
  exact mul_lt_of_lt_one_right (pow_pos (bandRatio_pos hr0 hr1 ht0 ht1) k)
    (bandRatio_lt_one hr0 hr1 ht0 ht1)

/-- Exact finite-noise ordering after integration over interpolation time: a
higher odd Hermite band has a strictly smaller candidate endpoint multiplier.
-/
theorem oddBandMultiplier_succ_lt {r : ℝ} (k : ℕ)
    (hr0 : 0 < r) (hr1 : r < 1) :
    oddBandMultiplier r (k + 1) < oddBandMultiplier r k := by
  unfold oddBandMultiplier
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (0 : ℝ) < 1)
    (continuousOn_oddBandIntegrand (k + 1) hr0 hr1)
    (continuousOn_oddBandIntegrand k hr0 hr1)
  · intro t ht
    rcases ht.2.eq_or_lt with rfl | htlt
    · simp [oddBandIntegrand, bandRatio, interpolationVariance,
        interpolationCoefficient]
    · exact (oddBandIntegrand_succ_lt k hr0 hr1 (le_of_lt ht.1) htlt).le
  · refine ⟨1 / 2, by norm_num, ?_⟩
    exact oddBandIntegrand_succ_lt k hr0 hr1 (by norm_num) (by norm_num)

end VPSP.HermiteFiniteNoiseOrdering

#print axioms VPSP.HermiteFiniteNoiseOrdering.bandRatio_pos
#print axioms VPSP.HermiteFiniteNoiseOrdering.bandRatio_lt_one
#print axioms VPSP.HermiteFiniteNoiseOrdering.source_sq_le_interpolationVariance
#print axioms VPSP.HermiteFiniteNoiseOrdering.bandRatio_nonneg_closed
#print axioms VPSP.HermiteFiniteNoiseOrdering.bandRatio_le_one_closed
#print axioms VPSP.HermiteFiniteNoiseOrdering.oddBandIntegrand_nonneg_closed
#print axioms VPSP.HermiteFiniteNoiseOrdering.oddBandIntegrand_le_inv_source
#print axioms VPSP.HermiteFiniteNoiseOrdering.endpoint_tail_integral_le
#print axioms VPSP.HermiteFiniteNoiseOrdering.oddBandIntegrand_succ_lt
#print axioms VPSP.HermiteFiniteNoiseOrdering.oddBandMultiplier_succ_lt
