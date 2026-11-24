import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A pointwise Gaussian envelope from a quantitative normal form

This is a small analytic atom for the still-open P1 theorem.  It makes one
part of the desired geometric-to-probabilistic implication explicit: a
linear lower normal scale together with a quadratic remainder controls the
*actual nonlinear residual* on a stated window, and therefore controls the
Gaussian likelihood pointwise.  No summability, chart cover, Jacobian, or
posterior-law conclusion is assumed here.

The window uses `L + 1`, rather than dividing by `L`, so the result covers the
exactly linear case without a hidden nonzero-remainder assumption.
-/

namespace VPSP.P1QuadraticNormalEnvelope

noncomputable section

variable {E G : Type*}
variable [NormedAddCommGroup E] [NormedAddCommGroup G]

/-- The normal radius which is simultaneously valid for the geometric chart
and for the quantitative linearization.  Keeping this `min` explicit is
essential: in a family of charts, a small linear scale `a` and a large
quadratic remainder `L` must shrink the usable normal window together.

This definition is deliberately independent of any posterior or chart-mass
argument.  It is the local analytic object that a genuine normal-bundle
construction must provide before coarea can be invoked. -/
def effectiveNormalRadius (geometricRadius a L : ℝ) : ℝ :=
  min geometricRadius (a / (2 * (L + 1)))

theorem effectiveNormalRadius_pos
    {geometricRadius a L : ℝ}
    (hgeometricRadius : 0 < geometricRadius) (ha : 0 < a) (hL : 0 ≤ L) :
    0 < effectiveNormalRadius geometricRadius a L := by
  unfold effectiveNormalRadius
  apply lt_min hgeometricRadius
  exact div_pos ha (mul_pos (by norm_num) (by linarith))

theorem effectiveNormalRadius_le_geometricRadius (geometricRadius a L : ℝ) :
    effectiveNormalRadius geometricRadius a L ≤ geometricRadius := by
  exact min_le_left _ _

theorem effectiveNormalRadius_le_quadraticScale (geometricRadius a L : ℝ) :
    effectiveNormalRadius geometricRadius a L ≤ a / (2 * (L + 1)) := by
  exact min_le_right _ _

/-- The reciprocal of the usable radius is bounded by a *coupled* spectral
and curvature cost.  In particular, it cannot in general be replaced by
separate penalties in `a⁻¹` and `L`: the meaningful quantity is
`(L + 1) / a`. -/
theorem effectiveNormalRadius_inv_le_coupledCost
    {geometricRadius a L : ℝ}
    (hgeometricRadius : 0 < geometricRadius) (ha : 0 < a) (hL : 0 ≤ L) :
    (effectiveNormalRadius geometricRadius a L)⁻¹ ≤
      geometricRadius⁻¹ + 2 * (L + 1) / a := by
  unfold effectiveNormalRadius
  have hLone : 0 < L + 1 := by linarith
  have hcoupled : 0 ≤ 2 * (L + 1) / a := by positivity
  have hgeometric_inv : 0 ≤ geometricRadius⁻¹ := by positivity
  by_cases hchoice : geometricRadius ≤ a / (2 * (L + 1))
  · rw [min_eq_left hchoice]
    exact le_add_of_nonneg_right hcoupled
  · have hchoice' : a / (2 * (L + 1)) ≤ geometricRadius := le_of_not_ge hchoice
    rw [min_eq_right hchoice']
    have hrewrite : (a / (2 * (L + 1)))⁻¹ = 2 * (L + 1) / a := by
      field_simp [ne_of_gt ha, ne_of_gt hLone]
    rw [hrewrite]
    exact le_add_of_nonneg_left hgeometric_inv

/-- A dimension-free polynomial form of the coupled-window estimate.  The
constant is explicit and harmless for summability; the key point is that the
right-hand side retains the ratio `(L + 1) / a` rather than splitting it into
unrelated regularity terms. -/
theorem effectiveNormalRadius_inv_pow_le_coupledCost
    {geometricRadius a L : ℝ} (q : ℕ)
    (hgeometricRadius : 0 < geometricRadius) (ha : 0 < a) (hL : 0 ≤ L) :
    (effectiveNormalRadius geometricRadius a L)⁻¹ ^ q ≤
      2 ^ q * (geometricRadius⁻¹ ^ q + (2 * (L + 1) / a) ^ q) := by
  have hbase := effectiveNormalRadius_inv_le_coupledCost hgeometricRadius ha hL
  have hinv : 0 ≤ (effectiveNormalRadius geometricRadius a L)⁻¹ := by
    exact inv_nonneg.mpr (effectiveNormalRadius_pos hgeometricRadius ha hL).le
  have hgeometric_inv : 0 ≤ geometricRadius⁻¹ := by positivity
  have hcoupled : 0 ≤ 2 * (L + 1) / a := by positivity
  calc
    (effectiveNormalRadius geometricRadius a L)⁻¹ ^ q ≤
        (geometricRadius⁻¹ + 2 * (L + 1) / a) ^ q :=
      pow_le_pow_left₀ hinv hbase q
    _ ≤ 2 ^ (q - 1) * (geometricRadius⁻¹ ^ q + (2 * (L + 1) / a) ^ q) :=
      add_pow_le hgeometric_inv hcoupled q
    _ ≤ 2 ^ q * (geometricRadius⁻¹ ^ q + (2 * (L + 1) / a) ^ q) := by
      have hsum : 0 ≤ geometricRadius⁻¹ ^ q + (2 * (L + 1) / a) ^ q := by positivity
      apply mul_le_mul_of_nonneg_right _ hsum
      exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)

/-- A quadratic normal remainder cannot cancel more than half of a positive
linear normal scale on the explicit window `a / (2(L+1))`. -/
theorem norm_lower_of_linear_scale_and_quadratic_remainder
    (f ell : E → G) (a L : ℝ) (v : E)
    (ha : 0 < a) (hL : 0 ≤ L)
    (hlinear : a * ‖v‖ ≤ ‖ell v‖)
    (hremainder : ‖f v - ell v‖ ≤ L * ‖v‖ ^ 2)
    (hwindow : ‖v‖ ≤ a / (2 * (L + 1))) :
    (a / 2) * ‖v‖ ≤ ‖f v‖ := by
  have hnorm : 0 ≤ ‖v‖ := norm_nonneg _
  have hLone : 0 < L + 1 := by linarith
  have hden : 0 < 2 * (L + 1) := mul_pos (by norm_num) hLone
  have hsmall : L * ‖v‖ ≤ a / 2 := by
    calc
      L * ‖v‖ ≤ L * (a / (2 * (L + 1))) := by gcongr
      _ ≤ (L + 1) * (a / (2 * (L + 1))) := by
        gcongr
        · linarith
      _ = a / 2 := by field_simp [ne_of_gt hLone]
  have hrem : ‖f v - ell v‖ ≤ (a / 2) * ‖v‖ := by
    calc
      ‖f v - ell v‖ ≤ L * ‖v‖ ^ 2 := hremainder
      _ = (L * ‖v‖) * ‖v‖ := by ring
      _ ≤ (a / 2) * ‖v‖ := mul_le_mul_of_nonneg_right hsmall hnorm
  have htriangle : ‖ell v‖ ≤ ‖f v‖ + ‖f v - ell v‖ := by
    calc
      ‖ell v‖ = ‖f v - (f v - ell v)‖ := by congr 1; abel
      _ ≤ ‖f v‖ + ‖f v - ell v‖ := norm_sub_le _ _
  nlinarith [hlinear, htriangle, hrem]

/-- The preceding normal-form lower bound turns directly into a Gaussian
likelihood envelope.  This is a pointwise inequality for the real nonlinear
residual `f v`; it is not a surrogate linear likelihood. -/
theorem gaussian_likelihood_le_of_linear_scale_and_quadratic_remainder
    (f ell : E → G) (a L epsilon : ℝ) (v : E)
    (ha : 0 < a) (hL : 0 ≤ L) (hepsilon : 0 < epsilon)
    (hlinear : a * ‖v‖ ≤ ‖ell v‖)
    (hremainder : ‖f v - ell v‖ ≤ L * ‖v‖ ^ 2)
    (hwindow : ‖v‖ ≤ a / (2 * (L + 1))) :
    Real.exp (-(‖f v‖ ^ 2) / (2 * epsilon ^ 2)) ≤
      Real.exp (-(((a / 2) * ‖v‖) ^ 2) / (2 * epsilon ^ 2)) := by
  apply Real.exp_le_exp.mpr
  have hlower := norm_lower_of_linear_scale_and_quadratic_remainder
    f ell a L v ha hL hlinear hremainder hwindow
  have hbase : 0 ≤ (a / 2) * ‖v‖ := by positivity
  have hsq : ((a / 2) * ‖v‖) ^ 2 ≤ ‖f v‖ ^ 2 :=
    (sq_le_sq₀ hbase (norm_nonneg _)).mpr hlower
  have hden : 0 < 2 * epsilon ^ 2 := by positivity
  have hdiv : ((a / 2) * ‖v‖) ^ 2 / (2 * epsilon ^ 2) ≤
      ‖f v‖ ^ 2 / (2 * epsilon ^ 2) :=
    div_le_div_of_nonneg_right hsq hden.le
  simpa only [neg_div] using neg_le_neg hdiv

end

end VPSP.P1QuadraticNormalEnvelope

#print axioms VPSP.P1QuadraticNormalEnvelope.norm_lower_of_linear_scale_and_quadratic_remainder
#print axioms VPSP.P1QuadraticNormalEnvelope.gaussian_likelihood_le_of_linear_scale_and_quadratic_remainder
#print axioms VPSP.P1QuadraticNormalEnvelope.effectiveNormalRadius_inv_le_coupledCost
#print axioms VPSP.P1QuadraticNormalEnvelope.effectiveNormalRadius_inv_pow_le_coupledCost
