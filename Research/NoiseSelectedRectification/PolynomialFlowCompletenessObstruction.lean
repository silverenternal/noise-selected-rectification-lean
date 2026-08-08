import Mathlib

/-!
# Weighted-divergence does not imply flow completeness

The Gaussian weighted-divergence constraint is only an infinitesimal
pushforward condition.  This file gives an explicit polynomial field satisfying
that constraint whose classical flow blows up in finite time.

It is generated from the weighted Hamiltonian potential
`p(x,y)=x^2 y`: if `rho=exp(-(x^2+y^2)/2)`, then
`u=rho^{-1} J grad(rho p)`.  The formulas below avoid assuming this identity;
weighted divergence and blow-up are checked directly.
-/

namespace VPSP.PolynomialFlowCompletenessObstruction

open Filter

noncomputable def fieldX (x y : ℝ) : ℝ := x ^ 2 * (y ^ 2 - 1)

noncomputable def fieldY (x y : ℝ) : ℝ := x * y * (2 - x ^ 2)

/-- The polynomial field satisfies `div u - (x,y) dot u = 0` exactly. -/
theorem weightedDivergence_zero (x y : ℝ) :
    2 * x * (y ^ 2 - 1) + x * (2 - x ^ 2) -
      x * fieldX x y - y * fieldY x y = 0 := by
  unfold fieldX fieldY
  ring

/-- The horizontal axis is invariant, and the vector field restricted to it is
the scalar Riccati field `x'=-x^2`. -/
theorem field_on_horizontal_axis (x : ℝ) :
    fieldX x 0 = -x ^ 2 ∧ fieldY x 0 = 0 := by
  simp [fieldX, fieldY]

noncomputable def explicitTrajectory (x0 t : ℝ) : ℝ :=
  x0 / (1 + x0 * t)

noncomputable def blowupTime (x0 : ℝ) : ℝ := -1 / x0

theorem explicitTrajectory_zero (x0 : ℝ) : explicitTrajectory x0 0 = x0 := by
  simp [explicitTrajectory]

/-- Before its pole, the explicit trajectory solves the restricted ODE. -/
theorem hasDerivAt_explicitTrajectory {x0 t : ℝ}
    (hden : 1 + x0 * t ≠ 0) :
    HasDerivAt (explicitTrajectory x0)
      (-(explicitTrajectory x0 t) ^ 2) t := by
  unfold explicitTrajectory
  have hden_deriv : HasDerivAt (fun s : ℝ => 1 + x0 * s) x0 t := by
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id t).const_mul x0).const_add 1
  have hquot : HasDerivAt (fun s : ℝ => x0 / (1 + x0 * s))
      ((0 * (1 + x0 * t) - x0 * x0) / (1 + x0 * t) ^ 2) t :=
    (hasDerivAt_const (x := t) x0).div hden_deriv hden
  convert hquot using 1
  field_simp [hden]
  ring

/-- Sampling one reciprocal step before the finite pole produces exactly the
negative integers. -/
theorem explicitTrajectory_blowup_samples {x0 : ℝ} (hx0 : x0 ≠ 0) (n : ℕ) :
    explicitTrajectory x0 (blowupTime x0 - 1 / ((n + 1 : ℕ) : ℝ)) =
      -((n + 1 : ℕ) : ℝ) := by
  let N : ℝ := ((n + 1 : ℕ) : ℝ)
  have hN : N ≠ 0 := by dsimp [N]; positivity
  unfold explicitTrajectory blowupTime
  change x0 / (1 + x0 * (-1 / x0 - 1 / N)) = -N
  have hdeneq : 1 + x0 * (-1 / x0 - 1 / N) = -x0 / N := by
    field_simp [hx0, hN]
    ring
  rw [hdeneq]
  field_simp [hx0, hN]

theorem blowup_samples_tendsto_atBot {x0 : ℝ} (hx0 : x0 ≠ 0) :
    Tendsto
      (fun n : ℕ => explicitTrajectory x0
        (blowupTime x0 - 1 / ((n + 1 : ℕ) : ℝ)))
      atTop atBot := by
  have hnat : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
  have hneg : Tendsto (fun n : ℕ => -((n + 1 : ℕ) : ℝ)) atTop atBot :=
    tendsto_neg_atBot_iff.mpr hnat
  exact hneg.congr' <| Filter.Eventually.of_forall fun n =>
    (explicitTrajectory_blowup_samples hx0 n).symm

theorem blowup_sample_times_tendsto_finite {x0 : ℝ} :
    Tendsto
      (fun n : ℕ => blowupTime x0 - 1 / ((n + 1 : ℕ) : ℝ))
      atTop (nhds (blowupTime x0)) := by
  have hden : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
  have hfrac : Tendsto (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
    simpa only [Pi.one_apply] using hone.div_atTop hden
  have hconst : Tendsto (fun _ : ℕ => blowupTime x0) atTop
      (nhds (blowupTime x0)) := tendsto_const_nhds
  simpa only [Nat.cast_add, Nat.cast_one, sub_zero] using hconst.sub hfrac

/-- For a negative initial state, the pole occurs at a finite positive time. -/
theorem blowupTime_pos {x0 : ℝ} (hx0 : x0 < 0) : 0 < blowupTime x0 := by
  unfold blowupTime
  exact div_pos_of_neg_of_neg (by norm_num) hx0

/-- A premise-free witness: the initial point `(-1,0)` has finite positive
blow-up time exactly one. -/
@[simp] theorem blowupTime_neg_one : blowupTime (-1) = 1 := by
  norm_num [blowupTime]

/-- Along the premise-free witness, the sample times approach one while the
trajectory values are exactly the negative integers. -/
theorem neg_one_blowup_samples (n : ℕ) :
    explicitTrajectory (-1)
      (1 - 1 / ((n + 1 : ℕ) : ℝ)) = -((n + 1 : ℕ) : ℝ) := by
  simpa using explicitTrajectory_blowup_samples (x0 := (-1 : ℝ)) (by norm_num) n

/-- Closed, independently inhabited counterexample package.  It contains no
mathematical premise: the vector field is explicitly Gaussian-divergence-free,
the observation times converge to the finite value one, and the corresponding
trajectory values diverge to negative infinity. -/
theorem closed_finite_time_blowup_counterexample :
    (∀ x y : ℝ,
      2 * x * (y ^ 2 - 1) + x * (2 - x ^ 2) -
        x * fieldX x y - y * fieldY x y = 0) ∧
    Tendsto
      (fun n : ℕ => 1 - 1 / ((n + 1 : ℕ) : ℝ))
      atTop (nhds 1) ∧
    Tendsto
      (fun n : ℕ => explicitTrajectory (-1)
        (1 - 1 / ((n + 1 : ℕ) : ℝ)))
      atTop atBot := by
  refine ⟨fun x y => weightedDivergence_zero x y, ?_, ?_⟩
  · simpa using (blowup_sample_times_tendsto_finite (x0 := (-1 : ℝ)))
  · simpa using (blowup_samples_tendsto_atBot (x0 := (-1 : ℝ)) (by norm_num))

end VPSP.PolynomialFlowCompletenessObstruction

#print axioms VPSP.PolynomialFlowCompletenessObstruction.weightedDivergence_zero
#print axioms VPSP.PolynomialFlowCompletenessObstruction.field_on_horizontal_axis
#print axioms VPSP.PolynomialFlowCompletenessObstruction.explicitTrajectory_zero
#print axioms VPSP.PolynomialFlowCompletenessObstruction.hasDerivAt_explicitTrajectory
#print axioms VPSP.PolynomialFlowCompletenessObstruction.explicitTrajectory_blowup_samples
#print axioms VPSP.PolynomialFlowCompletenessObstruction.blowup_samples_tendsto_atBot
#print axioms VPSP.PolynomialFlowCompletenessObstruction.blowup_sample_times_tendsto_finite
#print axioms VPSP.PolynomialFlowCompletenessObstruction.blowupTime_pos
#print axioms VPSP.PolynomialFlowCompletenessObstruction.blowupTime_neg_one
#print axioms VPSP.PolynomialFlowCompletenessObstruction.neg_one_blowup_samples
#print axioms VPSP.PolynomialFlowCompletenessObstruction.closed_finite_time_blowup_counterexample
