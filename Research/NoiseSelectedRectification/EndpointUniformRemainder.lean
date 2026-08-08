import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Endpoint-uniform scalar remainder arithmetic

This file isolates the finite-dimensional arithmetic behind the endpoint
remainder gate in `UGD_CLASSICAL_CORE.md`.  It deliberately does **not** prove
the analytic input: differentiability of the quotient, a heat-semigroup graph
norm estimate, or an ODE stability theorem.

The first part records the conditional heat time

`s(t,c) = (1-t)^2 c / 2`.

An assumed raw quotient remainder bounded by `C s(t,c)^2`, after division by
the positive endpoint factor `1-t`, is bounded by
`C (1-t)^3 c^2 / 4`.  Integrating that explicit kernel on `[0,1]` gives the
sharp arithmetic constant `C c^2 / 16`.

The second part certifies the algebra of the general boundary split.  For an
interior loss exponent `m > 1`, regularity gain `beta`, and boundary exponent
`theta`, a power split `eta = c^kappa` can make both normalized exponents
positive exactly when

`1 - theta < kappa < beta / (m - 1)`.

The balanced choice `kappaStar = (beta + 1 - theta) / m` equalizes the two
exponents.  All theorems are over real scalars and introduce no analytic
axioms.
-/

namespace VPSP.EndpointUniformRemainder

open scoped Interval

noncomputable section

/-- Conditional heat time used by the endpoint scaling argument. -/
def conditionalHeatTime (t c : ℝ) : ℝ :=
  (1 - t) ^ 2 * c / 2

/-- The integrable endpoint kernel left after dividing an `O(s^2)` quotient
remainder by the endpoint factor `1-t`. -/
def endpointKernel (t : ℝ) : ℝ :=
  (1 - t) ^ 3

/-- The explicit pointwise majorant for the scaled remainder. -/
def scaledEndpointKernel (C c t : ℝ) : ℝ :=
  C * endpointKernel t * c ^ 2 / 4

/-- The raw `O(s^2)` estimate implies the scaled `O((1-t)^3 c^2)` estimate at
every strict pre-endpoint time.  The theorem does not assign a quotient value
at `t = 1`; that endpoint is handled by the integrable majorant below. -/
theorem pointwise_scaled_remainder_bound
    {t c C rawRemainder : ℝ}
    (ht : t < 1)
    (hraw : |rawRemainder| ≤ C * conditionalHeatTime t c ^ 2) :
    |rawRemainder / (1 - t)| ≤ scaledEndpointKernel C c t := by
  have hendpoint : 0 < 1 - t := sub_pos.mpr ht
  rw [abs_div, abs_of_pos hendpoint]
  apply (div_le_iff₀ hendpoint).2
  calc
    |rawRemainder| ≤ C * conditionalHeatTime t c ^ 2 := hraw
    _ = scaledEndpointKernel C c t * (1 - t) := by
      unfold conditionalHeatTime scaledEndpointKernel endpointKernel
      ring

/-- A polynomial primitive for the endpoint kernel. -/
def endpointPrimitive (t : ℝ) : ℝ :=
  -((1 - t) ^ 4) / 4

theorem endpointPrimitive_hasDerivAt (t : ℝ) :
    HasDerivAt endpointPrimitive (endpointKernel t) t := by
  unfold endpointPrimitive endpointKernel
  have h := ((((hasDerivAt_const t 1).sub (hasDerivAt_id t)).pow 4).neg.div_const 4)
  convert h using 1 <;> try rfl
  simp only [Function.id_def, Nat.cast_ofNat, Pi.sub_apply]
  norm_num

/-- Exact mass of the endpoint kernel. -/
theorem integral_endpointKernel :
    (∫ t in (0 : ℝ)..1, endpointKernel t) = 1 / 4 := by
  have hcont : Continuous endpointKernel := by
    unfold endpointKernel
    fun_prop
  calc
    (∫ t in (0 : ℝ)..1, endpointKernel t) =
        endpointPrimitive 1 - endpointPrimitive 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => endpointPrimitive_hasDerivAt t)
        (hcont.intervalIntegrable 0 1)
    _ = 1 / 4 := by norm_num [endpointPrimitive]

/-- Exact integral of the explicit scaled majorant. -/
theorem integral_scaledEndpointKernel (C c : ℝ) :
    (∫ t in (0 : ℝ)..1, scaledEndpointKernel C c t) = C * c ^ 2 / 16 := by
  have hcongr :
      (∫ t in (0 : ℝ)..1, scaledEndpointKernel C c t) =
        (C * c ^ 2 / 4) * ∫ t in (0 : ℝ)..1, endpointKernel t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    unfold scaledEndpointKernel
    ring
  rw [hcongr, integral_endpointKernel]
  ring

/-- Honest integrated endpoint estimate.  The function `scaledRemainder` is
the already-scaled velocity remainder.  Its interval integrability and its
pointwise absolute majorization are explicit analytic inputs; the conclusion
is the scalar `O(c^2)` consequence. -/
theorem integrated_scaled_remainder_bound
    (C c : ℝ) (scaledRemainder : ℝ → ℝ)
    (hint : IntervalIntegrable scaledRemainder MeasureTheory.volume 0 1)
    (hpoint : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |scaledRemainder t| ≤ scaledEndpointKernel C c t) :
    |∫ t in (0 : ℝ)..1, scaledRemainder t| ≤ C * c ^ 2 / 16 := by
  have hkernel_cont : Continuous (scaledEndpointKernel C c) := by
    unfold scaledEndpointKernel endpointKernel
    fun_prop
  have hkernel_int :
      IntervalIntegrable (scaledEndpointKernel C c) MeasureTheory.volume 0 1 :=
    hkernel_cont.intervalIntegrable 0 1
  have hneg_int :
      IntervalIntegrable (fun t : ℝ => -(scaledRemainder t)) MeasureTheory.volume 0 1 :=
    IntervalIntegrable.neg (E := ℝ) hint
  have hupper :
      (∫ t in (0 : ℝ)..1, scaledRemainder t) ≤
        ∫ t in (0 : ℝ)..1, scaledEndpointKernel C c t := by
    exact intervalIntegral.integral_mono_on (by norm_num) hint hkernel_int
      (fun t ht => (abs_le.mp (hpoint t ht)).2)
  have hlower :
      (∫ t in (0 : ℝ)..1, -(scaledRemainder t)) ≤
        ∫ t in (0 : ℝ)..1, scaledEndpointKernel C c t := by
    exact intervalIntegral.integral_mono_on (by norm_num) hneg_int hkernel_int
      (fun t ht => by linarith [(abs_le.mp (hpoint t ht)).1])
  rw [integral_scaledEndpointKernel] at hupper hlower
  rw [intervalIntegral.integral_neg] at hlower
  exact abs_le.mpr ⟨by linarith, hupper⟩

/-! ## General boundary-split exponent arithmetic -/

/-- The exponent that balances the normalized interior and boundary errors. -/
def kappaStar (beta theta m : ℝ) : ℝ :=
  (beta + 1 - theta) / m

/-- The balanced split equalizes the normalized interior exponent
`beta - kappa (m-1)` and boundary exponent `kappa + theta - 1`. -/
theorem kappaStar_balances_exponents
    {beta theta m : ℝ} (hm : m ≠ 0) :
    beta - kappaStar beta theta m * (m - 1) =
      kappaStar beta theta m + theta - 1 := by
  unfold kappaStar
  field_simp [hm]
  ring

/-- Closed form of the common exponent at the balanced split. -/
theorem kappaStar_common_exponent
    {beta theta m : ℝ} (hm : m ≠ 0) :
    kappaStar beta theta m + theta - 1 =
      (beta - (m - 1) * (1 - theta)) / m := by
  unfold kappaStar
  field_simp [hm]
  ring

/-- A positive gap between the boundary and interior thresholds puts the
balanced exponent strictly inside the feasible interval. -/
theorem kappaStar_feasible
    {beta theta m : ℝ}
    (hm : 1 < m)
    (hgap : (m - 1) * (1 - theta) < beta) :
    1 - theta < kappaStar beta theta m ∧
      kappaStar beta theta m < beta / (m - 1) := by
  have hm0 : 0 < m := lt_trans (by norm_num) hm
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  constructor
  · rw [kappaStar, lt_div_iff₀ hm0]
    nlinarith
  · rw [kappaStar, div_lt_div_iff₀ hm0 hm1]
    nlinarith

/-- The general power-law boundary split is feasible exactly when its lower
threshold lies below its upper threshold. -/
theorem exists_feasible_kappa_iff
    {beta theta m : ℝ} (hm : 1 < m) :
    (∃ kappa : ℝ,
      1 - theta < kappa ∧ kappa < beta / (m - 1)) ↔
      (m - 1) * (1 - theta) < beta := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  constructor
  · rintro ⟨kappa, hlower, hupper⟩
    have hthreshold : 1 - theta < beta / (m - 1) := lt_trans hlower hupper
    have hproduct := (lt_div_iff₀ hm1).mp hthreshold
    nlinarith
  · intro hgap
    exact ⟨kappaStar beta theta m, kappaStar_feasible hm hgap⟩

/-- At a feasible split, both normalized power exponents are positive. -/
theorem feasible_kappa_gives_positive_exponents
    {beta theta m kappa : ℝ}
    (hm : 1 < m)
    (hfeasible : 1 - theta < kappa ∧
      kappa < beta / (m - 1)) :
    0 < beta - kappa * (m - 1) ∧
      0 < kappa + theta - 1 := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  constructor
  · have := (lt_div_iff₀ hm1).mp hfeasible.2
    nlinarith
  · linarith [hfeasible.1]

end

end VPSP.EndpointUniformRemainder

#print axioms VPSP.EndpointUniformRemainder.pointwise_scaled_remainder_bound
#print axioms VPSP.EndpointUniformRemainder.integral_endpointKernel
#print axioms VPSP.EndpointUniformRemainder.integrated_scaled_remainder_bound
#print axioms VPSP.EndpointUniformRemainder.kappaStar_balances_exponents
#print axioms VPSP.EndpointUniformRemainder.kappaStar_feasible
#print axioms VPSP.EndpointUniformRemainder.exists_feasible_kappa_iff
#print axioms VPSP.EndpointUniformRemainder.feasible_kappa_gives_positive_exponents
