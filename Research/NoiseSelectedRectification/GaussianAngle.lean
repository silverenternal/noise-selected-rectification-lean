import Mathlib

/-!
# Gaussian rotation angle

This file isolates the analytic scalar appearing in the invariant planar
Gaussian family. It proves the domain facts before using the quotient, records
exact boundary values, identifies the closed form with an explicit interval
integral, and proves strict contraction on the full open parameter domain.
-/

namespace VPSP.GaussianAngle

/-- The closed-form angle after one exact rectification step. -/
noncomputable def phi (r θ : ℝ) : ℝ :=
  r * Real.sin θ * Real.arccos (r * Real.cos θ) /
    Real.sqrt (1 - r ^ 2 * Real.cos θ ^ 2)

/-- Correlation radius produced by Gaussian mixing with variance `c`. -/
noncomputable def radiusFromNoise (c : ℝ) : ℝ := Real.sqrt (1 - c)

/-- Covariance denominator along the interpolation time `t`. -/
noncomputable def interpolationVariance (r θ t : ℝ) : ℝ :=
  (1 - t) ^ 2 + 2 * r * Real.cos θ * t * (1 - t) + t ^ 2

/-- Angular velocity kernel whose integral gives `phi`. -/
noncomputable def angularKernel (r θ t : ℝ) : ℝ :=
  r * Real.sin θ / interpolationVariance r θ t

/-- The variance contribution which is present even when the endpoints are independent. -/
noncomputable def interpolationBase (t : ℝ) : ℝ := (1 - t) ^ 2 + t ^ 2

/-- An explicit arctangent primitive for `angularKernel`. -/
noncomputable def anglePrimitive (r θ t : ℝ) : ℝ :=
  (r * Real.sin θ / Real.sqrt (1 - (r * Real.cos θ) ^ 2)) *
    Real.arctan
      (((1 - r * Real.cos θ) / Real.sqrt (1 - (r * Real.cos θ) ^ 2)) *
        (2 * t - 1))

/-- The open parameter region used by the strict-contraction conjecture. -/
def InDomain (r θ : ℝ) : Prop :=
  0 < r ∧ r < 1 ∧ 0 < θ ∧ θ < Real.pi

theorem scaled_cos_mem_Ioo (r θ : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    -1 < r * Real.cos θ ∧ r * Real.cos θ < 1 := by
  have hcos_lower : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hcos_upper : Real.cos θ ≤ 1 := Real.cos_le_one θ
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hcos_lower hr0]
  · nlinarith [mul_le_mul_of_nonneg_left hcos_upper hr0]

theorem radicand_pos (r θ : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < 1 - r ^ 2 * Real.cos θ ^ 2 := by
  obtain ⟨hlower, hupper⟩ := scaled_cos_mem_Ioo r θ hr0 hr1
  have hproduct : 0 < (1 - r * Real.cos θ) * (1 + r * Real.cos θ) :=
    mul_pos (sub_pos.mpr hupper) (by linarith)
  nlinarith

theorem denominator_pos (r θ : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < Real.sqrt (1 - r ^ 2 * Real.cos θ ^ 2) :=
  Real.sqrt_pos.2 (radicand_pos r θ hr0 hr1)

theorem denominator_ne_zero (r θ : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Real.sqrt (1 - r ^ 2 * Real.cos θ ^ 2) ≠ 0 :=
  (denominator_pos r θ hr0 hr1).ne'

@[simp] theorem phi_zero (θ : ℝ) : phi 0 θ = 0 := by
  simp [phi]

@[simp] theorem radiusFromNoise_zero : radiusFromNoise 0 = 1 := by
  simp [radiusFromNoise]

@[simp] theorem radiusFromNoise_one : radiusFromNoise 1 = 0 := by
  simp [radiusFromNoise]

theorem radiusFromNoise_nonneg (c : ℝ) : 0 ≤ radiusFromNoise c := by
  simp [radiusFromNoise]

theorem radiusFromNoise_pos (c : ℝ) (hc : c < 1) :
    0 < radiusFromNoise c := by
  exact Real.sqrt_pos.2 (by rw [sub_pos]; exact hc)

theorem radiusFromNoise_lt_one (c : ℝ) (hc0 : 0 < c) :
    radiusFromNoise c < 1 := by
  rw [radiusFromNoise, Real.sqrt_lt' zero_lt_one]
  nlinarith

/-- The square-root noise parametrization cannot hide more than a factor two
of the physical noise budget. -/
theorem half_noise_le_radius_gap (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    c / 2 ≤ 1 - radiusFromNoise c := by
  have hradicand : 0 ≤ 1 - c := sub_nonneg.mpr hc1
  have hsquare : radiusFromNoise c ^ 2 = 1 - c := by
    rw [radiusFromNoise, Real.sq_sqrt hradicand]
  have hsqrt0 := radiusFromNoise_nonneg c
  have hsqrt1 : radiusFromNoise c ≤ 1 := by
    rw [radiusFromNoise, Real.sqrt_le_one]
    linarith
  nlinarith [sq_nonneg (1 - radiusFromNoise c)]

theorem phi_of_cos_eq_zero (r θ : ℝ) (hcos : Real.cos θ = 0) :
    phi r θ = r * Real.sin θ * (Real.pi / 2) := by
  simp [phi, hcos, Real.arccos_zero]

theorem phi_pi_div_two (r : ℝ) :
    phi r (Real.pi / 2) = r * (Real.pi / 2) := by
  rw [phi_of_cos_eq_zero r (Real.pi / 2) Real.cos_pi_div_two]
  rw [Real.sin_pi_div_two]
  ring

theorem phi_pi_div_two_strict_contraction (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    0 < phi r (Real.pi / 2) ∧ phi r (Real.pi / 2) < Real.pi / 2 := by
  rw [phi_pi_div_two]
  constructor <;> nlinarith [Real.pi_pos]

theorem phi_one (θ : ℝ) (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    phi 1 θ = θ := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hsquare : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  simp only [phi, one_pow, one_mul]
  rw [hsquare, Real.sqrt_sq hsin.le]
  rw [Real.arccos_cos hθ0.le hθpi.le]
  field_simp

theorem phi_at_zero_noise (θ : ℝ) (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    phi (radiusFromNoise 0) θ = θ := by
  simpa only [radiusFromNoise_zero] using phi_one θ hθ0 hθpi

@[simp] theorem phi_at_unit_noise (θ : ℝ) :
    phi (radiusFromNoise 1) θ = 0 := by
  simp

theorem continuousAt_phi_one (θ : ℝ) (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    ContinuousAt (fun r : ℝ => phi r θ) 1 := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hsquare : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hden : Real.sqrt (1 - (1 : ℝ) ^ 2 * Real.cos θ ^ 2) ≠ 0 := by
    simp only [one_pow, one_mul, hsquare]
    exact (Real.sqrt_pos.2 (sq_pos_of_pos hsin)).ne'
  have hnum : Continuous
      (fun r : ℝ => r * Real.sin θ * Real.arccos (r * Real.cos θ)) := by
    fun_prop
  have hden_cont : Continuous
      (fun r : ℝ => Real.sqrt (1 - r ^ 2 * Real.cos θ ^ 2)) := by
    fun_prop
  unfold phi
  exact hnum.continuousAt.div hden_cont.continuousAt hden

theorem tendsto_phi_one (θ : ℝ) (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    Filter.Tendsto (fun r : ℝ => phi r θ) (nhds 1) (nhds θ) := by
  simpa only [phi_one θ hθ0 hθpi] using
    (continuousAt_phi_one θ hθ0 hθpi).tendsto

theorem continuousAt_radiusFromNoise_zero : ContinuousAt radiusFromNoise 0 := by
  unfold radiusFromNoise
  fun_prop

/-- Vanishing physical noise recovers the unrectified rotation continuously. -/
theorem tendsto_phi_radius_zero (θ : ℝ) (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    Filter.Tendsto (fun c : ℝ => phi (radiusFromNoise c) θ)
      (nhds 0) (nhds θ) := by
  have hrad : Filter.Tendsto radiusFromNoise (nhds 0) (nhds 1) := by
    simpa only [radiusFromNoise_zero] using continuousAt_radiusFromNoise_zero.tendsto
  have hcompose := (tendsto_phi_one θ hθ0 hθpi).comp hrad
  change Filter.Tendsto ((fun r : ℝ => phi r θ) ∘ radiusFromNoise)
    (nhds 0) (nhds θ)
  exact hcompose

theorem phi_pos (r θ : ℝ) (h : InDomain r θ) :
    0 < phi r θ := by
  rcases h with ⟨hr0, hr1, hθ0, hθpi⟩
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hscaled : r * Real.cos θ < 1 :=
    (scaled_cos_mem_Ioo r θ hr0.le hr1).2
  have hacos : 0 < Real.arccos (r * Real.cos θ) := Real.arccos_pos.2 hscaled
  exact div_pos (mul_pos (mul_pos hr0 hsin) hacos)
    (denominator_pos r θ hr0.le hr1)

/-- Exact terminal inequality left by clearing the proved-positive denominator. -/
theorem phi_lt_iff_terminal_inequality (r θ : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    phi r θ < θ ↔
      r * Real.sin θ * Real.arccos (r * Real.cos θ) <
        θ * Real.sqrt (1 - r ^ 2 * Real.cos θ ^ 2) := by
  rw [phi, div_lt_iff₀ (denominator_pos r θ hr0 hr1)]

/-! The denominator dominates the tangential numerator whenever `r < 1`. -/
theorem tangential_lt_denominator (r θ : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hsin0 : 0 ≤ Real.sin θ) :
    r * Real.sin θ < Real.sqrt (1 - r ^ 2 * Real.cos θ ^ 2) := by
  have hleft0 : 0 ≤ r * Real.sin θ := mul_nonneg hr0 hsin0
  have hsq : (r * Real.sin θ) ^ 2 <
      (Real.sqrt (1 - r ^ 2 * Real.cos θ ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt (radicand_pos r θ hr0 hr1).le]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  nlinarith [sq_nonneg
    (Real.sqrt (1 - r ^ 2 * Real.cos θ ^ 2) - r * Real.sin θ),
    Real.sqrt_nonneg (1 - r ^ 2 * Real.cos θ ^ 2)]

theorem interpolationVariance_pos_of_scaled_cos (r θ t : ℝ)
    (ha : -1 < r * Real.cos θ ∧ r * Real.cos θ < 1) :
    0 < interpolationVariance r θ t := by
  have hsquare : 0 ≤ (t - (1 / 2 : ℝ)) ^ 2 := sq_nonneg _
  rw [interpolationVariance]
  nlinarith [ha.1, ha.2]

theorem interpolationVariance_pos (r θ t : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < interpolationVariance r θ t :=
  interpolationVariance_pos_of_scaled_cos r θ t
    (scaled_cos_mem_Ioo r θ hr0 hr1)

theorem interpolationVariance_one_pos (θ t : ℝ)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    0 < interpolationVariance 1 θ t := by
  have hcos_lower : -1 < Real.cos θ := by
    apply Real.arccos_lt_pi.mp
    rw [Real.arccos_cos hθ0.le hθpi.le]
    exact hθpi
  have hcos_upper : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hsquare : 0 ≤ (t - (1 / 2 : ℝ)) ^ 2 := sq_nonneg _
  have hidentity : interpolationVariance 1 θ t =
      2 * (1 - Real.cos θ) * (t - (1 / 2 : ℝ)) ^ 2 +
        (1 + Real.cos θ) / 2 := by
    rw [interpolationVariance]
    ring
  rw [hidentity]
  have hfirst : 0 ≤ 2 * (1 - Real.cos θ) * (t - (1 / 2 : ℝ)) ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hcos_upper)) hsquare
  nlinarith

theorem interpolationBase_ge_half (t : ℝ) :
    (1 / 2 : ℝ) ≤ interpolationBase t := by
  rw [interpolationBase]
  nlinarith [sq_nonneg (t - (1 / 2 : ℝ))]

theorem interpolationVariance_le_one (r θ t : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    interpolationVariance r θ t ≤ 1 := by
  have hcross : 0 ≤ t * (1 - t) := mul_nonneg ht0 (sub_nonneg.mpr ht1)
  have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hscale : r * Real.cos θ ≤ 1 := by
    calc
      r * Real.cos θ ≤ r * 1 := mul_le_mul_of_nonneg_left hcos hr0
      _ ≤ 1 := by simpa using hr1
  rw [interpolationVariance]
  nlinarith

/-- Exact pointwise loss of angular velocity under correlation shrinkage. -/
theorem angularKernel_gap_identity (r θ t : ℝ)
    (hvarOne : interpolationVariance 1 θ t ≠ 0)
    (hvarR : interpolationVariance r θ t ≠ 0) :
    angularKernel 1 θ t - angularKernel r θ t =
      (1 - r) * Real.sin θ * interpolationBase t /
        (interpolationVariance 1 θ t * interpolationVariance r θ t) := by
  rw [angularKernel, angularKernel, one_mul,
    div_sub_div (Real.sin θ) (r * Real.sin θ) hvarOne hvarR]
  congr 1
  rw [interpolationBase, interpolationVariance, interpolationVariance]
  ring

/-- A quantitative pointwise gap, uniform in interpolation time. -/
theorem angularKernel_gap_lower_bound (r θ t : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - r) * Real.sin θ / 2 ≤
      angularKernel 1 θ t - angularKernel r θ t := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hvarOne : 0 < interpolationVariance 1 θ t :=
    interpolationVariance_one_pos θ t hθ0 hθpi
  have hvarR : 0 < interpolationVariance r θ t :=
    interpolationVariance_pos r θ t hr0 hr1
  have hvarOneLe : interpolationVariance 1 θ t ≤ 1 :=
    interpolationVariance_le_one 1 θ t zero_le_one le_rfl ht0 ht1
  have hvarRLe : interpolationVariance r θ t ≤ 1 :=
    interpolationVariance_le_one r θ t hr0 hr1.le ht0 ht1
  have hproductPos : 0 < interpolationVariance 1 θ t * interpolationVariance r θ t :=
    mul_pos hvarOne hvarR
  have hproductLe : interpolationVariance 1 θ t * interpolationVariance r θ t ≤ 1 := by
    nlinarith [mul_nonneg hvarOne.le (sub_nonneg.mpr hvarRLe),
      mul_nonneg hvarR.le (sub_nonneg.mpr hvarOneLe)]
  rw [angularKernel_gap_identity r θ t hvarOne.ne' hvarR.ne']
  have hbase := interpolationBase_ge_half t
  have hnumerator : 0 ≤ (1 - r) * Real.sin θ :=
    mul_nonneg (sub_nonneg.mpr hr1.le) hsin.le
  apply (le_div_iff₀ hproductPos).2
  nlinarith [mul_le_mul_of_nonneg_left hproductLe hnumerator,
    mul_le_mul_of_nonneg_left hbase hnumerator]

theorem scaled_variance_lt_variance (r θ t : ℝ) (hr1 : r < 1) :
    r * interpolationVariance 1 θ t < interpolationVariance r θ t := by
  have hbase : 0 < (1 - t) ^ 2 + t ^ 2 := by
    nlinarith [sq_nonneg (t - (1 / 2 : ℝ))]
  rw [interpolationVariance, interpolationVariance]
  nlinarith

/-!
This is the key pointwise contraction used by the full-angle proof. The closed
formula is identified below with the integral of `angularKernel`; strict
integral monotonicity then gives `phi r θ < phi 1 θ = θ`.
-/
theorem angularKernel_lt_one (r θ t : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    angularKernel r θ t < angularKernel 1 θ t := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hvar_r : 0 < interpolationVariance r θ t :=
    interpolationVariance_pos r θ t hr0 hr1
  have hvar_one : 0 < interpolationVariance 1 θ t :=
    interpolationVariance_one_pos θ t hθ0 hθpi
  rw [angularKernel, angularKernel, one_mul, div_lt_div_iff₀ hvar_r hvar_one]
  have hscaled := scaled_variance_lt_variance r θ t hr1
  nlinarith

theorem hasDerivAt_anglePrimitive_of_scaled_cos (r θ t : ℝ)
    (ha : -1 < r * Real.cos θ ∧ r * Real.cos θ < 1) :
    HasDerivAt (anglePrimitive r θ) (angularKernel r θ t) t := by
  let a := r * Real.cos θ
  let s := Real.sqrt (1 - a ^ 2)
  have hs_pos : 0 < s := by
    dsimp [s, a]
    apply Real.sqrt_pos.2
    have hprod : 0 < (1 - r * Real.cos θ) * (1 + r * Real.cos θ) :=
      mul_pos (sub_pos.mpr ha.2) (by linarith [ha.1])
    nlinarith
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = 1 - a ^ 2 := by
    dsimp [s]
    exact Real.sq_sqrt (by nlinarith [ha.1, ha.2])
  have hlinear : HasDerivAt
      (fun u : ℝ => ((1 - a) / s) * (2 * u - 1))
      (((1 - a) / s) * 2) t := by
    have hbase : HasDerivAt (fun u : ℝ => 2 * u - 1) 2 t := by
      simpa [id] using ((hasDerivAt_id t).const_mul 2).sub_const 1
    exact hbase.const_mul ((1 - a) / s)
  have hraw := HasDerivAt.const_mul
    (r * Real.sin θ / s) hlinear.arctan
  change HasDerivAt
    (fun u : ℝ => (r * Real.sin θ / s) *
      Real.arctan (((1 - a) / s) * (2 * u - 1)))
    (angularKernel r θ t) t
  apply hraw.congr_deriv
  have hvar_ne : interpolationVariance r θ t ≠ 0 :=
    (interpolationVariance_pos_of_scaled_cos r θ t ha).ne'
  have harg_ne : 1 + (((1 - a) / s) * (2 * t - 1)) ^ 2 ≠ 0 := by
    positivity
  have hden_identity :
      s ^ 2 + (1 - a) ^ 2 * (2 * t - 1) ^ 2 =
        2 * (1 - a) * interpolationVariance r θ t := by
    rw [hs_sq, interpolationVariance]
    dsimp [a]
    ring
  rw [angularKernel]
  field_simp [hs_ne, hvar_ne, harg_ne]
  rw [hden_identity]
  ring

theorem hasDerivAt_anglePrimitive (r θ t : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasDerivAt (anglePrimitive r θ) (angularKernel r θ t) t :=
  hasDerivAt_anglePrimitive_of_scaled_cos r θ t
    (scaled_cos_mem_Ioo r θ hr0 hr1)

theorem intervalIntegral_angularKernel_eq_primitive_sub_of_scaled_cos (r θ : ℝ)
    (ha : -1 < r * Real.cos θ ∧ r * Real.cos θ < 1) :
    (∫ t in (0 : ℝ)..1, angularKernel r θ t) =
      anglePrimitive r θ 1 - anglePrimitive r θ 0 := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t _
    exact hasDerivAt_anglePrimitive_of_scaled_cos r θ t ha
  · have hvariance : Continuous (interpolationVariance r θ) := by
      unfold interpolationVariance
      fun_prop
    have hkernel : Continuous (angularKernel r θ) := by
      unfold angularKernel
      exact continuous_const.div hvariance
        (fun t => (interpolationVariance_pos_of_scaled_cos r θ t ha).ne')
    exact hkernel.intervalIntegrable _ _

theorem intervalIntegral_angularKernel_eq_primitive_sub (r θ : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∫ t in (0 : ℝ)..1, angularKernel r θ t) =
      anglePrimitive r θ 1 - anglePrimitive r θ 0 :=
  intervalIntegral_angularKernel_eq_primitive_sub_of_scaled_cos r θ
    (scaled_cos_mem_Ioo r θ hr0 hr1)

theorem two_mul_arctan_one_sub_div_sqrt (a : ℝ)
    (ha_lower : -1 < a) (ha_upper : a < 1) :
    2 * Real.arctan ((1 - a) / Real.sqrt (1 - a ^ 2)) = Real.arccos a := by
  let s := Real.sqrt (1 - a ^ 2)
  let q := (1 - a) / s
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by
    have hprod : 0 < (1 - a) * (1 + a) :=
      mul_pos (sub_pos.mpr ha_upper) (by linarith)
    nlinarith)
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = 1 - a ^ 2 := by
    dsimp [s]
    exact Real.sq_sqrt (by nlinarith [ha_lower, ha_upper])
  have hq_pos : 0 < q := div_pos (sub_pos.mpr ha_upper) hs_pos
  have hangle_nonneg : 0 ≤ 2 * Real.arctan q := by
    positivity
  have hangle_le_pi : 2 * Real.arctan q ≤ Real.pi := by
    nlinarith [Real.arctan_lt_pi_div_two q]
  have hcos : Real.cos (2 * Real.arctan q) = a := by
    rw [Real.cos_two_mul, Real.cos_sq_arctan]
    dsimp [q]
    field_simp [hs_ne]
    rw [hs_sq]
    ring
  change 2 * Real.arctan q = Real.arccos a
  calc
    2 * Real.arctan q = Real.arccos (Real.cos (2 * Real.arctan q)) :=
      (Real.arccos_cos hangle_nonneg hangle_le_pi).symm
    _ = Real.arccos a := by rw [hcos]

theorem anglePrimitive_sub_eq_phi_of_scaled_cos (r θ : ℝ)
    (ha : -1 < r * Real.cos θ ∧ r * Real.cos θ < 1) :
    anglePrimitive r θ 1 - anglePrimitive r θ 0 = phi r θ := by
  have hhalf := two_mul_arctan_one_sub_div_sqrt
    (r * Real.cos θ) ha.1 ha.2
  have hsqrt : Real.sqrt (1 - (r * Real.cos θ) ^ 2) =
      Real.sqrt (1 - r ^ 2 * Real.cos θ ^ 2) := by
    congr 2
    ring
  simp only [anglePrimitive]
  norm_num [Real.arctan_neg]
  rw [phi, ← hsqrt, ← hhalf]
  ring

theorem anglePrimitive_sub_eq_phi (r θ : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    anglePrimitive r θ 1 - anglePrimitive r θ 0 = phi r θ :=
  anglePrimitive_sub_eq_phi_of_scaled_cos r θ
    (scaled_cos_mem_Ioo r θ hr0 hr1)

theorem phi_eq_intervalIntegral_angularKernel_of_scaled_cos (r θ : ℝ)
    (ha : -1 < r * Real.cos θ ∧ r * Real.cos θ < 1) :
    phi r θ = ∫ t in (0 : ℝ)..1, angularKernel r θ t := by
  calc
    phi r θ = anglePrimitive r θ 1 - anglePrimitive r θ 0 :=
      (anglePrimitive_sub_eq_phi_of_scaled_cos r θ ha).symm
    _ = ∫ t in (0 : ℝ)..1, angularKernel r θ t :=
      (intervalIntegral_angularKernel_eq_primitive_sub_of_scaled_cos r θ ha).symm

theorem phi_eq_intervalIntegral_angularKernel (r θ : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    phi r θ = ∫ t in (0 : ℝ)..1, angularKernel r θ t :=
  phi_eq_intervalIntegral_angularKernel_of_scaled_cos r θ
    (scaled_cos_mem_Ioo r θ hr0 hr1)

theorem cos_mem_Ioo_of_angle (θ : ℝ) (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    -1 < Real.cos θ ∧ Real.cos θ < 1 := by
  have hacos_eq : Real.arccos (Real.cos θ) = θ :=
    Real.arccos_cos hθ0.le hθpi.le
  constructor
  · apply Real.arccos_lt_pi.mp
    rw [hacos_eq]
    exact hθpi
  · apply Real.arccos_pos.mp
    rw [hacos_eq]
    exact hθ0

theorem continuous_angularKernel_of_scaled_cos (r θ : ℝ)
    (ha : -1 < r * Real.cos θ ∧ r * Real.cos θ < 1) :
    Continuous (angularKernel r θ) := by
  have hvariance : Continuous (interpolationVariance r θ) := by
    unfold interpolationVariance
    fun_prop
  unfold angularKernel
  exact continuous_const.div hvariance
    (fun t => (interpolationVariance_pos_of_scaled_cos r θ t ha).ne')

/-- One rectification step loses at least half of `(1-r) sin θ`.

This estimate is deliberately uniform in interpolation time.  It is the
quantitative bridge from the exact Gaussian ODE to persistent-schedule
selection, rather than an abstract contraction assumption. -/
theorem phi_gap_lower_bound (r θ : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    (1 - r) * Real.sin θ / 2 ≤ θ - phi r θ := by
  have haR := scaled_cos_mem_Ioo r θ hr0 hr1
  have haOne : -1 < (1 : ℝ) * Real.cos θ ∧
      (1 : ℝ) * Real.cos θ < 1 := by
    simpa using cos_mem_Ioo_of_angle θ hθ0 hθpi
  have hcontR := continuous_angularKernel_of_scaled_cos r θ haR
  have hcontOne := continuous_angularKernel_of_scaled_cos 1 θ haOne
  have hmono :
      (∫ _t in (0 : ℝ)..1, (1 - r) * Real.sin θ / 2) ≤
        ∫ t in (0 : ℝ)..1, angularKernel 1 θ t - angularKernel r θ t := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact intervalIntegrable_const
    · exact hcontOne.sub hcontR |>.intervalIntegrable 0 1
    · intro t ht
      exact angularKernel_gap_lower_bound r θ t hr0 hr1 hθ0 hθpi ht.1 ht.2
  rw [intervalIntegral.integral_const,
    intervalIntegral.integral_sub (hcontOne.intervalIntegrable 0 1)
      (hcontR.intervalIntegrable 0 1)] at hmono
  norm_num [smul_eq_mul] at hmono
  rw [← phi_eq_intervalIntegral_angularKernel_of_scaled_cos 1 θ haOne,
    ← phi_eq_intervalIntegral_angularKernel r θ hr0 hr1,
    phi_one θ hθ0 hθpi] at hmono
  exact hmono

/-- Quantitative descent in the actual noise parameter `c`. -/
theorem phi_noise_gap_lower_bound (c θ : ℝ)
    (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    c * Real.sin θ / 4 ≤ θ - phi (radiusFromNoise c) θ := by
  have hsin : 0 ≤ Real.sin θ :=
    (Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi).le
  have hgap := phi_gap_lower_bound (radiusFromNoise c) θ
    (radiusFromNoise_nonneg c) (radiusFromNoise_lt_one c hc0) hθ0 hθpi
  have hradius := half_noise_le_radius_gap c hc0.le hc1
  nlinarith [mul_le_mul_of_nonneg_right hradius hsin]

theorem intervalIntegral_angularKernel_lt_one (r θ : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    (∫ t in (0 : ℝ)..1, angularKernel r θ t) <
      ∫ t in (0 : ℝ)..1, angularKernel 1 θ t := by
  have ha_r := scaled_cos_mem_Ioo r θ hr0 hr1
  have ha_one : -1 < (1 : ℝ) * Real.cos θ ∧
      (1 : ℝ) * Real.cos θ < 1 := by
    simpa using cos_mem_Ioo_of_angle θ hθ0 hθpi
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num)
    (continuous_angularKernel_of_scaled_cos r θ ha_r).continuousOn
    (continuous_angularKernel_of_scaled_cos 1 θ ha_one).continuousOn
  · intro t _
    exact (angularKernel_lt_one r θ t hr0 hr1 hθ0 hθpi).le
  · refine ⟨(1 / 2 : ℝ), ?_, angularKernel_lt_one r θ (1 / 2) hr0 hr1 hθ0 hθpi⟩
    constructor <;> norm_num

theorem phi_lt (r θ : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    phi r θ < θ := by
  have ha_one : -1 < (1 : ℝ) * Real.cos θ ∧
      (1 : ℝ) * Real.cos θ < 1 := by
    simpa using cos_mem_Ioo_of_angle θ hθ0 hθpi
  calc
    phi r θ = ∫ t in (0 : ℝ)..1, angularKernel r θ t :=
      phi_eq_intervalIntegral_angularKernel r θ hr0 hr1
    _ < ∫ t in (0 : ℝ)..1, angularKernel 1 θ t :=
      intervalIntegral_angularKernel_lt_one r θ hr0 hr1 hθ0 hθpi
    _ = phi 1 θ :=
      (phi_eq_intervalIntegral_angularKernel_of_scaled_cos 1 θ ha_one).symm
    _ = θ := phi_one θ hθ0 hθpi

theorem phi_strict_contraction (r θ : ℝ) (h : InDomain r θ) :
    0 < phi r θ ∧ phi r θ < θ := by
  exact ⟨phi_pos r θ h, phi_lt r θ h.1.le h.2.1 h.2.2.1 h.2.2.2⟩

/-!
For `π/2 ≤ θ < π`, scaling a nonpositive cosine toward zero makes its arccos
strictly smaller than `θ`.  Together with `tangential_lt_denominator`, this
closes the strict angle contraction on the entire upper half-angle range.
-/
theorem arccos_scaled_cos_lt (r θ : ℝ)
    (hr0 : 0 < r) (hr1 : r < 1)
    (hθhalf : Real.pi / 2 < θ) (hθpi : θ < Real.pi) :
    Real.arccos (r * Real.cos θ) < θ := by
  have hcos_neg : Real.cos θ < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hθhalf (by nlinarith [Real.pi_pos])
  have hcos_strict : Real.cos θ < r * Real.cos θ := by
    nlinarith
  have hscaled_upper : r * Real.cos θ ≤ 1 :=
    (scaled_cos_mem_Ioo r θ hr0.le hr1).2.le
  calc
    Real.arccos (r * Real.cos θ) < Real.arccos (Real.cos θ) :=
      Real.arccos_lt_arccos (Real.neg_one_le_cos θ) hcos_strict hscaled_upper
    _ = θ := Real.arccos_cos (by linarith [Real.pi_pos]) hθpi.le

theorem phi_lt_on_upper_half (r θ : ℝ)
    (hr0 : 0 < r) (hr1 : r < 1)
    (hθhalf : Real.pi / 2 ≤ θ) (hθpi : θ < Real.pi) :
    phi r θ < θ := by
  rcases hθhalf.eq_or_lt with hθeq | hθhalf_strict
  · subst θ
    exact (phi_pi_div_two_strict_contraction r hr0 hr1).2
  have hθ0 : 0 < θ := lt_of_lt_of_le (half_pos Real.pi_pos) hθhalf
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hden := denominator_pos r θ hr0.le hr1
  have hratio : r * Real.sin θ /
      Real.sqrt (1 - r ^ 2 * Real.cos θ ^ 2) < 1 := by
    rw [div_lt_one hden]
    exact tangential_lt_denominator r θ hr0.le hr1 hsin.le
  have hacos_pos : 0 < Real.arccos (r * Real.cos θ) :=
    Real.arccos_pos.2 (scaled_cos_mem_Ioo r θ hr0.le hr1).2
  have hacos_lt : Real.arccos (r * Real.cos θ) < θ :=
    arccos_scaled_cos_lt r θ hr0 hr1 hθhalf_strict hθpi
  rw [phi]
  calc
    r * Real.sin θ * Real.arccos (r * Real.cos θ) /
        Real.sqrt (1 - r ^ 2 * Real.cos θ ^ 2) =
        (r * Real.sin θ /
          Real.sqrt (1 - r ^ 2 * Real.cos θ ^ 2)) *
          Real.arccos (r * Real.cos θ) := by ring
    _ < Real.arccos (r * Real.cos θ) := by nlinarith
    _ < θ := hacos_lt

theorem phi_strict_contraction_on_upper_half (r θ : ℝ)
    (hr0 : 0 < r) (hr1 : r < 1)
    (hθhalf : Real.pi / 2 ≤ θ) (hθpi : θ < Real.pi) :
    0 < phi r θ ∧ phi r θ < θ := by
  exact ⟨phi_pos r θ ⟨hr0, hr1, lt_of_lt_of_le (half_pos Real.pi_pos) hθhalf, hθpi⟩,
    phi_lt_on_upper_half r θ hr0 hr1 hθhalf hθpi⟩

#print axioms scaled_cos_mem_Ioo
#print axioms radicand_pos
#print axioms phi_zero
#print axioms phi_at_zero_noise
#print axioms phi_one
#print axioms tendsto_phi_one
#print axioms tendsto_phi_radius_zero
#print axioms phi_pos
#print axioms phi_lt_iff_terminal_inequality
#print axioms angularKernel_lt_one
#print axioms hasDerivAt_anglePrimitive_of_scaled_cos
#print axioms two_mul_arctan_one_sub_div_sqrt
#print axioms phi_eq_intervalIntegral_angularKernel
#print axioms intervalIntegral_angularKernel_lt_one
#print axioms phi_lt
#print axioms phi_strict_contraction
#print axioms phi_gap_lower_bound
#print axioms phi_noise_gap_lower_bound
#print axioms phi_pi_div_two_strict_contraction
#print axioms phi_strict_contraction_on_upper_half

end VPSP.GaussianAngle
