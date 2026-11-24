import Research.NoiseSelectedRectification.RadialTwistOUContractedCoercivity

/-!
# Off-balance radial surjectivity of the contracted centre

For fixed parameters, the Euclidean output radius of the contracted radial
twist is the scalar function

`H(r) = sqrt (a² + t² + 2 a t cos (κ (r² - 4))) * r`,

where `a = (1-t)sqrt(1-c)`.  Away from the balance surface `a=t`, this
continuous function starts at zero and grows at least as `|a-t|r`.  The
intermediate value theorem therefore gives a quantitatively bounded source
radius for every target radius.

This is radial surjectivity only.  Lifting it to vector surjectivity requires
an explicit continuous/angular phase selection for the complex coefficient
`a + t exp(iθ(r))`; no injectivity is assumed.
-/

namespace VPSP.RadialTwistOUContractedRadialSurjectivity

open Set Filter
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedCoercivity

noncomputable section

def contractedRadialOutputModulus (κ c t r : ℝ) : ℝ :=
  Real.sqrt
      (contractedIdentityCoefficient c t ^ 2 + t ^ 2 +
        2 * contractedIdentityCoefficient c t * t *
          Real.cos (affineProfile κ (r ^ 2))) * r

theorem continuous_contractedRadialOutputModulus (κ c t : ℝ) :
    Continuous (contractedRadialOutputModulus κ c t) := by
  unfold contractedRadialOutputModulus affineProfile
  fun_prop

@[simp] theorem contractedRadialOutputModulus_zero (κ c t : ℝ) :
    contractedRadialOutputModulus κ c t 0 = 0 := by
  simp [contractedRadialOutputModulus]

theorem radialCoefficient_nonneg
    {κ c t r : ℝ} (hc : c ≤ 1) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    0 ≤ contractedIdentityCoefficient c t ^ 2 + t ^ 2 +
      2 * contractedIdentityCoefficient c t * t *
        Real.cos (affineProfile κ (r ^ 2)) := by
  let a := contractedIdentityCoefficient c t
  let θ := affineProfile κ (r ^ 2)
  have ha : 0 ≤ a := contractedIdentityCoefficient_nonneg hc ht₀ ht₁
  have hcos : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hplus : 0 ≤ Real.cos θ + 1 := by linarith
  have hcross : 0 ≤ 2 * a * t * (Real.cos θ + 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha) ht₀) hplus
  change 0 ≤ a ^ 2 + t ^ 2 + 2 * a * t * Real.cos θ
  nlinarith [sq_nonneg (a - t)]

/-- Scalar form of the exact off-balance radial coercivity. -/
theorem abs_gap_mul_le_contractedRadialOutputModulus
    {κ c t r : ℝ} (hc : c ≤ 1) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hr : 0 ≤ r) :
    |contractedIdentityCoefficient c t - t| * r ≤
      contractedRadialOutputModulus κ c t r := by
  let a := contractedIdentityCoefficient c t
  let θ := affineProfile κ (r ^ 2)
  let q := a ^ 2 + t ^ 2 + 2 * a * t * Real.cos θ
  have ha : 0 ≤ a := contractedIdentityCoefficient_nonneg hc ht₀ ht₁
  have hcos : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hplus : 0 ≤ Real.cos θ + 1 := by linarith
  have hcross : 0 ≤ 2 * a * t * (Real.cos θ + 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha) ht₀) hplus
  have hq : 0 ≤ q := by
    dsimp [q]
    nlinarith [sq_nonneg (a - t)]
  have hsquare : |a - t| ^ 2 ≤ q := by
    rw [sq_abs]
    dsimp [q]
    nlinarith
  have hsqrt : |a - t| ≤ Real.sqrt q :=
    (Real.le_sqrt (abs_nonneg _) hq).2 hsquare
  unfold contractedRadialOutputModulus
  change |a - t| * r ≤ Real.sqrt q * r
  exact mul_le_mul_of_nonneg_right hsqrt hr

/-- Off the balance surface, the radial output tends to infinity. -/
theorem contractedRadialOutputModulus_tendsto_atTop
    {κ c t : ℝ} (hc : c ≤ 1) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hgap : contractedIdentityCoefficient c t ≠ t) :
    Tendsto (contractedRadialOutputModulus κ c t) atTop atTop := by
  let g := |contractedIdentityCoefficient c t - t|
  have hg : 0 < g := abs_pos.mpr (sub_ne_zero.mpr hgap)
  have hlinear : Tendsto (fun r : ℝ => r * g) atTop atTop :=
    Filter.Tendsto.atTop_mul_const hg Filter.tendsto_id
  apply tendsto_atTop_mono' atTop _ hlinear
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  have hlower := abs_gap_mul_le_contractedRadialOutputModulus
    hc ht₀ ht₁ hr (κ := κ)
  simpa [g, mul_comm] using hlower

/-- Quantitative radial surjectivity parent.  Every nonnegative target radius
has a source radius no larger than `rho / |a-t|`. -/
theorem exists_radius_le_of_off_balance
    {κ c t rho : ℝ} (hc : c ≤ 1) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hgap : contractedIdentityCoefficient c t ≠ t) (hrho : 0 ≤ rho) :
    ∃ r ∈ Set.Icc (0 : ℝ)
        (rho / |contractedIdentityCoefficient c t - t|),
      contractedRadialOutputModulus κ c t r = rho := by
  let g := |contractedIdentityCoefficient c t - t|
  let R := rho / g
  have hg : 0 < g := abs_pos.mpr (sub_ne_zero.mpr hgap)
  have hR : 0 ≤ R := div_nonneg hrho hg.le
  have hHR : rho ≤ contractedRadialOutputModulus κ c t R := by
    have hlower := abs_gap_mul_le_contractedRadialOutputModulus
      hc ht₀ ht₁ hR (κ := κ)
    have hcancel : g * R = rho := by
      dsimp [R]
      field_simp [ne_of_gt hg]
    rw [hcancel] at hlower
    exact hlower
  have hrange : rho ∈ Set.Icc
      (contractedRadialOutputModulus κ c t 0)
      (contractedRadialOutputModulus κ c t R) := by
    simpa using And.intro hrho hHR
  have himage := intermediate_value_Icc hR
    (continuous_contractedRadialOutputModulus κ c t).continuousOn hrange
  rcases himage with ⟨r, hr, heq⟩
  refine ⟨r, ?_, heq⟩
  simpa [R, g] using hr

/-- The balance-surface cancellation remains visible in the radial modulus. -/
theorem explicit_balanced_radial_zero :
    contractedRadialOutputModulus (-Real.pi / 3) (3 / 4) (1 / 3) 1 = 0 := by
  have hs : Real.sqrt (1 - (3 / 4 : ℝ)) = 1 / 2 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
    norm_num
  unfold contractedRadialOutputModulus contractedIdentityCoefficient
    ouRetainedScale affineProfile
  rw [hs]
  norm_num

end

end VPSP.RadialTwistOUContractedRadialSurjectivity

#print axioms VPSP.RadialTwistOUContractedRadialSurjectivity.abs_gap_mul_le_contractedRadialOutputModulus
#print axioms VPSP.RadialTwistOUContractedRadialSurjectivity.exists_radius_le_of_off_balance
#print axioms VPSP.RadialTwistOUContractedRadialSurjectivity.explicit_balanced_radial_zero
