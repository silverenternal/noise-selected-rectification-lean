import Research.NoiseSelectedRectification.HermiteFiniteNoiseOrdering
import Research.NoiseSelectedRectification.GaussianLinearSkewMultiplier

/-!
# Boundary coordinate for the finite-noise Hermite spectrum

The change of variables

`u = sqrt(1-r^2) (1-t) / (t+(1-t)r)`

turns the candidate odd-band multiplier into a truncated Student/Beta
integral.  This file certifies the exact coordinate algebra and Jacobian.  The
integral substitution and its sharp `k^{-1/2}` asymptotic remain named analytic
nodes in `FINITE_NOISE_BOUNDARY_LAYER.md`.
-/

namespace VPSP.HermiteFiniteNoiseBoundaryLayer

open VPSP.HermiteFiniteNoiseOrdering

noncomputable def correlationSine (r : ℝ) : ℝ :=
  Real.sqrt (1 - r ^ 2)

noncomputable def boundaryCoordinate (r t : ℝ) : ℝ :=
  correlationSine r * (1 - t) / interpolationCoefficient r t

noncomputable def boundaryDerivative (r t : ℝ) : ℝ :=
  -correlationSine r / interpolationCoefficient r t ^ 2

noncomputable def studentKernel (k : ℕ) (u : ℝ) : ℝ :=
  1 / (1 + u ^ 2) ^ (k + 1)

noncomputable def truncatedStudentIntegral (r : ℝ) (k : ℕ) : ℝ :=
  ∫ u in (0 : ℝ)..correlationSine r / r, studentKernel k u

theorem correlationSine_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < correlationSine r := by
  unfold correlationSine
  rw [Real.sqrt_pos]
  nlinarith

theorem correlationSine_sq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    correlationSine r ^ 2 = 1 - r ^ 2 := by
  unfold correlationSine
  exact Real.sq_sqrt (by nlinarith)

@[simp] theorem boundaryCoordinate_one (r : ℝ) :
    boundaryCoordinate r 1 = 0 := by
  simp [boundaryCoordinate]

theorem boundaryCoordinate_zero (r : ℝ) :
    boundaryCoordinate r 0 = correlationSine r / r := by
  simp [boundaryCoordinate, interpolationCoefficient]

theorem hasDerivAt_boundaryCoordinate {r t : ℝ}
    (hr0 : 0 < r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    HasDerivAt (boundaryCoordinate r)
      (boundaryDerivative r t) t := by
  have ha : interpolationCoefficient r t ≠ 0 :=
    ne_of_gt (interpolationCoefficient_pos_closed hr0 ht0 ht1)
  have hnum : HasDerivAt (fun x : ℝ => correlationSine r * (1 - x))
      (-correlationSine r) t := by
    simpa using HasDerivAt.const_mul (correlationSine r)
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
  have hden : HasDerivAt (interpolationCoefficient r) (1 - r) t := by
    have h := (hasDerivAt_id t).add
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const r)
    have hfun : interpolationCoefficient r =
        id + fun x : ℝ => (1 - x) * r := by
      funext x
      simp only [interpolationCoefficient, Pi.add_apply, id_eq]
    rw [hfun]
    apply h.congr_deriv
    ring
  have hquot := hnum.div hden ha
  change HasDerivAt
    ((fun x : ℝ => correlationSine r * (1 - x)) / interpolationCoefficient r)
    (-correlationSine r / interpolationCoefficient r t ^ 2) t
  apply hquot.congr_deriv
  unfold interpolationCoefficient
  field_simp [ha]
  ring

theorem continuous_studentKernel (k : ℕ) : Continuous (studentKernel k) := by
  unfold studentKernel
  apply Continuous.div continuous_const (by fun_prop)
  intro u
  positivity

theorem continuousOn_boundaryDerivative {r : ℝ}
    (hr0 : 0 < r) (_hr1 : r < 1) :
    ContinuousOn (boundaryDerivative r) (Set.Icc (0 : ℝ) 1) := by
  have ha : Continuous (interpolationCoefficient r) := by
    unfold interpolationCoefficient
    fun_prop
  have ha0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, interpolationCoefficient r t ^ 2 ≠ 0 := by
    intro t ht
    exact pow_ne_zero 2 (ne_of_gt (interpolationCoefficient_pos_closed hr0 ht.1 ht.2))
  unfold boundaryDerivative
  fun_prop

/-- Exact variance identity behind the boundary-layer substitution. -/
theorem one_add_boundaryCoordinate_sq {r t : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 + boundaryCoordinate r t ^ 2 =
      interpolationVariance r t / interpolationCoefficient r t ^ 2 := by
  have ha : interpolationCoefficient r t ≠ 0 :=
    ne_of_gt (interpolationCoefficient_pos_closed hr0 ht0 ht1)
  have hs := correlationSine_sq hr0 hr1
  unfold boundaryCoordinate interpolationVariance
  field_simp [ha]
  nlinarith

/-- Exact pointwise kernel after the boundary-coordinate algebra.  The
Jacobian theorem above then turns its interpolation-time integral into the
truncated Student/Beta integral recorded in the handwritten derivation. -/
theorem oddBandIntegrand_boundary_form {r t : ℝ} (k : ℕ)
    (hr0 : 0 < r) (hr1 : r < 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    oddBandIntegrand r t k =
      r / interpolationCoefficient r t ^ 2 /
        (1 + boundaryCoordinate r t ^ 2) ^ (k + 1) := by
  have ha : interpolationCoefficient r t ≠ 0 :=
    ne_of_gt (interpolationCoefficient_pos_closed hr0 ht0 ht1)
  have hq : interpolationVariance r t ≠ 0 :=
    ne_of_gt (interpolationVariance_pos_closed hr0 hr1 ht0 ht1)
  rw [one_add_boundaryCoordinate_sq hr0 hr1 ht0 ht1]
  unfold oddBandIntegrand bandRatio
  have hrecip : interpolationVariance r t / interpolationCoefficient r t ^ 2 =
      (interpolationCoefficient r t ^ 2 / interpolationVariance r t)⁻¹ := by
    field_simp [ha, hq]
  rw [hrecip, inv_pow, div_inv_eq_mul, pow_succ]
  have hbase : r / interpolationVariance r t =
      r / interpolationCoefficient r t ^ 2 *
        (interpolationCoefficient r t ^ 2 / interpolationVariance r t) := by
    field_simp [ha, hq]
  rw [hbase]
  ring

theorem transformedKernel_mul_derivative {r t : ℝ} (k : ℕ)
    (hr0 : 0 < r) (hr1 : r < 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (studentKernel k ∘ boundaryCoordinate r) t * boundaryDerivative r t =
      -(correlationSine r / r) * oddBandIntegrand r t k := by
  rw [oddBandIntegrand_boundary_form k hr0 hr1 ht0 ht1]
  simp only [studentKernel, boundaryDerivative, Function.comp_apply]
  have hr : r ≠ 0 := ne_of_gt hr0
  have ha : interpolationCoefficient r t ≠ 0 :=
    ne_of_gt (interpolationCoefficient_pos_closed hr0 ht0 ht1)
  field_simp [hr, ha]

/-- Exact finite-refresh multiplier as a truncated Student/Beta integral. -/
theorem oddBandMultiplier_eq_truncatedStudent {r : ℝ} (k : ℕ)
    (hr0 : 0 < r) (hr1 : r < 1) :
    oddBandMultiplier r k =
      (r / correlationSine r) * truncatedStudentIntegral r k := by
  have hr : r ≠ 0 := ne_of_gt hr0
  have hs : correlationSine r ≠ 0 := ne_of_gt (correlationSine_pos hr0 hr1)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (boundaryCoordinate r) (boundaryDerivative r t) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    exact hasDerivAt_boundaryCoordinate hr0 ht.1 ht.2
  have hsubst := intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := 1)
    (f := boundaryCoordinate r) (f' := boundaryDerivative r)
    (g := studentKernel k)
    hderiv (by
      simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
        continuousOn_boundaryDerivative hr0 hr1)
    (continuous_studentKernel k)
  have hcongr :
      (∫ t in (0 : ℝ)..1,
          (studentKernel k ∘ boundaryCoordinate r) t * boundaryDerivative r t) =
        ∫ t in (0 : ℝ)..1,
          -(correlationSine r / r) * oddBandIntegrand r t k := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    exact transformedKernel_mul_derivative k hr0 hr1 ht.1 ht.2
  rw [hcongr, intervalIntegral.integral_const_mul,
    boundaryCoordinate_zero, boundaryCoordinate_one,
    intervalIntegral.integral_symm] at hsubst
  have hreverse : correlationSine r *
        (∫ t in (1 : ℝ)..0, oddBandIntegrand r t k) =
      r * (∫ u in correlationSine r / r..(0 : ℝ), studentKernel k u) := by
    field_simp [hr] at hsubst
    simpa using hsubst
  have hpositiveeq : correlationSine r *
        (∫ t in (0 : ℝ)..1, oddBandIntegrand r t k) =
      r * (∫ u in (0 : ℝ)..correlationSine r / r, studentKernel k u) := by
    calc
      correlationSine r *
          (∫ t in (0 : ℝ)..1, oddBandIntegrand r t k) =
        -(correlationSine r *
          (∫ t in (1 : ℝ)..0, oddBandIntegrand r t k)) := by
            rw [intervalIntegral.integral_symm]
            ring
      _ = -(r *
          (∫ u in correlationSine r / r..(0 : ℝ), studentKernel k u)) := by
            rw [hreverse]
      _ = r *
          (∫ u in (0 : ℝ)..correlationSine r / r, studentKernel k u) := by
            rw [intervalIntegral.integral_symm]
            ring
  unfold oddBandMultiplier truncatedStudentIntegral
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hs).2
  simpa [mul_comm] using hpositiveeq

@[simp] theorem truncatedStudentIntegral_zero (r : ℝ) :
    truncatedStudentIntegral r 0 =
      Real.arctan (correlationSine r / r) := by
  unfold truncatedStudentIntegral studentKernel
  simp

/-- The boundary formula recovers the independently derived first-Hermite
skew multiplier exactly. -/
theorem oddBandMultiplier_zero_eq_skewMultiplier {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    oddBandMultiplier r 0 =
      VPSP.GaussianLinearSkewMultiplier.skewMultiplier r := by
  rw [oddBandMultiplier_eq_truncatedStudent 0 hr0 hr1,
    truncatedStudentIntegral_zero]
  unfold correlationSine
  rw [← Real.arccos_eq_arctan hr0]
  unfold VPSP.GaussianLinearSkewMultiplier.skewMultiplier
  field_simp [ne_of_gt (Real.sqrt_pos.2 (by nlinarith : 0 < 1 - r ^ 2))]

end VPSP.HermiteFiniteNoiseBoundaryLayer

#print axioms VPSP.HermiteFiniteNoiseBoundaryLayer.hasDerivAt_boundaryCoordinate
#print axioms VPSP.HermiteFiniteNoiseBoundaryLayer.one_add_boundaryCoordinate_sq
#print axioms VPSP.HermiteFiniteNoiseBoundaryLayer.oddBandIntegrand_boundary_form
#print axioms VPSP.HermiteFiniteNoiseBoundaryLayer.transformedKernel_mul_derivative
#print axioms VPSP.HermiteFiniteNoiseBoundaryLayer.oddBandMultiplier_eq_truncatedStudent
#print axioms VPSP.HermiteFiniteNoiseBoundaryLayer.oddBandMultiplier_zero_eq_skewMultiplier
