import Research.CommutatorSafeChannelFreezing.QFUSAffineCodimTwo

/-!
# A nonlinear compact torus calibration for quantitative Frobenius stability

On the flat three-torus, consider the globally periodic graph fields

`X_epsilon = partial_x + cos(theta_epsilon(z)) partial_z` and
`Y_epsilon = partial_y + sin(theta_epsilon(z)) partial_z`,

with the zero-winding, zero-phase-gauge lift
`theta_epsilon(z) = epsilon * sin z`.  The coefficient curve is genuinely
nonlinear.  Its Wronskian, and hence the scalar Levi coefficient of this graph
slice, is exactly `epsilon * cos z`.

The constant coefficient `(1, 0)` is an integrable global correction.  This
file proves a uniform pointwise squared-distance estimate by twice the squared
Levi amplitude.  The result is a fixed-family compact calibration, not a
general nearby-foliation theorem: the phase gauge and winding class have been
fixed by construction, and no claim is made for arbitrary distributions.
-/

namespace QFUS

noncomputable def nonlinearPhase (epsilon z : ℝ) : ℝ :=
  epsilon * Real.sin z

noncomputable def nonlinearCircleCoefficient (epsilon z : ℝ) : Vec2 :=
  (Real.cos (nonlinearPhase epsilon z), Real.sin (nonlinearPhase epsilon z))

noncomputable def nonlinearCircleDerivative (epsilon z : ℝ) : Vec2 :=
  (-Real.sin (nonlinearPhase epsilon z) * (epsilon * Real.cos z),
    Real.cos (nonlinearPhase epsilon z) * (epsilon * Real.cos z))

noncomputable def nonlinearWronskian (epsilon z : ℝ) : ℝ :=
  let coefficient := nonlinearCircleCoefficient epsilon z
  let derivative := nonlinearCircleDerivative epsilon z
  coefficient.1 * derivative.2 - coefficient.2 * derivative.1

def NonlinearTorusInvolutive (epsilon : ℝ) : Prop :=
  ∀ z, nonlinearWronskian epsilon z = 0

noncomputable def nonlinearCoefficientSqDistance (epsilon z : ℝ) : ℝ :=
  sqNorm2 (vecSub (nonlinearCircleCoefficient epsilon z) (1, 0))

def nonlinearGlobalLeviBudgetSq (epsilon : ℝ) : ℝ :=
  epsilon ^ 2

noncomputable def phaseGaugeCircleCoefficient (phi epsilon z : ℝ) : Vec2 :=
  (Real.cos (phi + nonlinearPhase epsilon z),
    Real.sin (phi + nonlinearPhase epsilon z))

noncomputable def phaseGaugeCircleDerivative (phi epsilon z : ℝ) : Vec2 :=
  (-Real.sin (phi + nonlinearPhase epsilon z) * (epsilon * Real.cos z),
    Real.cos (phi + nonlinearPhase epsilon z) * (epsilon * Real.cos z))

noncomputable def phaseGaugeWronskian (phi epsilon z : ℝ) : ℝ :=
  let coefficient := phaseGaugeCircleCoefficient phi epsilon z
  let derivative := phaseGaugeCircleDerivative phi epsilon z
  coefficient.1 * derivative.2 - coefficient.2 * derivative.1

noncomputable def phaseGaugeCorrection (phi : ℝ) : Vec2 :=
  (Real.cos phi, Real.sin phi)

noncomputable def phaseGaugeCoefficientSqDistance (phi epsilon z : ℝ) : ℝ :=
  sqNorm2 (vecSub (phaseGaugeCircleCoefficient phi epsilon z) (phaseGaugeCorrection phi))

theorem nonlinearPhase_formula (epsilon : ℝ) :
    nonlinearPhase epsilon = fun z => epsilon * Real.sin z := by
  rfl

theorem nonlinearPhase_formula_hasDerivAt (epsilon z : ℝ) :
    HasDerivAt (fun t : ℝ => epsilon * Real.sin t) (epsilon * Real.cos z) z := by
  exact (Real.hasDerivAt_sin z).const_mul epsilon

theorem nonlinearCircle_fst_formula_hasDerivAt (epsilon z : ℝ) :
    HasDerivAt (Real.cos ∘ fun t : ℝ => epsilon * Real.sin t)
      (-Real.sin (epsilon * Real.sin z) * (epsilon * Real.cos z)) z := by
  exact (Real.hasDerivAt_cos (epsilon * Real.sin z)).comp z
    (nonlinearPhase_formula_hasDerivAt epsilon z)

theorem nonlinearCircle_snd_formula_hasDerivAt (epsilon z : ℝ) :
    HasDerivAt (Real.sin ∘ fun t : ℝ => epsilon * Real.sin t)
      (Real.cos (epsilon * Real.sin z) * (epsilon * Real.cos z)) z := by
  exact (Real.hasDerivAt_sin (epsilon * Real.sin z)).comp z
    (nonlinearPhase_formula_hasDerivAt epsilon z)

theorem nonlinearWronskian_eq (epsilon z : ℝ) :
    nonlinearWronskian epsilon z = epsilon * Real.cos z := by
  rw [nonlinearWronskian]
  simp only [nonlinearCircleCoefficient, nonlinearCircleDerivative]
  have htrig := Real.sin_sq_add_cos_sq (nonlinearPhase epsilon z)
  calc
    Real.cos (nonlinearPhase epsilon z) *
          (Real.cos (nonlinearPhase epsilon z) * (epsilon * Real.cos z)) -
        Real.sin (nonlinearPhase epsilon z) *
          (-Real.sin (nonlinearPhase epsilon z) * (epsilon * Real.cos z)) =
        (Real.sin (nonlinearPhase epsilon z) ^ 2 +
          Real.cos (nonlinearPhase epsilon z) ^ 2) * (epsilon * Real.cos z) := by ring
    _ = epsilon * Real.cos z := by rw [htrig]; ring

theorem phaseGaugeWronskian_eq (phi epsilon z : ℝ) :
    phaseGaugeWronskian phi epsilon z = epsilon * Real.cos z := by
  rw [phaseGaugeWronskian]
  simp only [phaseGaugeCircleCoefficient, phaseGaugeCircleDerivative]
  have htrig := Real.sin_sq_add_cos_sq (phi + nonlinearPhase epsilon z)
  calc
    Real.cos (phi + nonlinearPhase epsilon z) *
          (Real.cos (phi + nonlinearPhase epsilon z) * (epsilon * Real.cos z)) -
        Real.sin (phi + nonlinearPhase epsilon z) *
          (-Real.sin (phi + nonlinearPhase epsilon z) * (epsilon * Real.cos z)) =
        (Real.sin (phi + nonlinearPhase epsilon z) ^ 2 +
          Real.cos (phi + nonlinearPhase epsilon z) ^ 2) * (epsilon * Real.cos z) := by ring
    _ = epsilon * Real.cos z := by rw [htrig]; ring

theorem nonlinearPhase_periodic (epsilon : ℝ) :
    Function.Periodic (nonlinearPhase epsilon) (2 * Real.pi) := by
  intro z
  simp [nonlinearPhase, Real.sin_add_two_pi]

theorem nonlinearCircleCoefficient_periodic (epsilon : ℝ) :
    Function.Periodic (nonlinearCircleCoefficient epsilon) (2 * Real.pi) := by
  intro z
  apply Prod.ext <;> simp [nonlinearCircleCoefficient, nonlinearPhase, Real.sin_add_two_pi]

theorem nonlinearWronskian_periodic (epsilon : ℝ) :
    Function.Periodic (nonlinearWronskian epsilon) (2 * Real.pi) := by
  intro z
  rw [nonlinearWronskian_eq, nonlinearWronskian_eq]
  simp [Real.cos_add_two_pi]

theorem nonlinearTorusInvolutive_iff (epsilon : ℝ) :
    NonlinearTorusInvolutive epsilon ↔ epsilon = 0 := by
  constructor
  · intro h
    have hzero := h 0
    simpa [nonlinearWronskian_eq] using hzero
  · rintro rfl
    intro z
    simp [nonlinearWronskian_eq]

theorem nonlinearWronskian_sq_le_budget (epsilon z : ℝ) :
    nonlinearWronskian epsilon z ^ 2 ≤ nonlinearGlobalLeviBudgetSq epsilon := by
  rw [nonlinearWronskian_eq]
  have hcos : |Real.cos z| ≤ 1 := Real.abs_cos_le_one z
  have hcosSq : Real.cos z ^ 2 ≤ 1 := by
    have hcosAbs : |Real.cos z| ≤ |(1 : ℝ)| := by simpa using hcos
    simpa using sq_le_sq.mpr hcosAbs
  simp only [nonlinearGlobalLeviBudgetSq]
  nlinarith [sq_nonneg epsilon, mul_self_nonneg (epsilon * Real.cos z)]

theorem nonlinearWronskian_sq_attains_budget (epsilon : ℝ) :
    nonlinearWronskian epsilon 0 ^ 2 = nonlinearGlobalLeviBudgetSq epsilon := by
  simp [nonlinearWronskian_eq, nonlinearGlobalLeviBudgetSq]

theorem nonlinearPhase_abs_le_amplitude (epsilon z : ℝ) :
    |nonlinearPhase epsilon z| ≤ |epsilon| := by
  calc
    |nonlinearPhase epsilon z| = |epsilon| * |Real.sin z| := by
      simp [nonlinearPhase, abs_mul]
    _ ≤ |epsilon| * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_sin_le_one z) (abs_nonneg epsilon)
    _ = |epsilon| := by ring

theorem nonlinearCoefficientSqDistance_bound (epsilon z : ℝ) :
    nonlinearCoefficientSqDistance epsilon z ≤ 2 * epsilon ^ 2 := by
  let phase := nonlinearPhase epsilon z
  have hcos : |Real.cos phase - 1| ≤ |phase| := by
    simpa using Real.abs_cos_sub_cos_le phase 0
  have hsin : |Real.sin phase| ≤ |phase| := Real.abs_sin_le_abs
  have hphase : |phase| ≤ |epsilon| := nonlinearPhase_abs_le_amplitude epsilon z
  have hcosSq : (Real.cos phase - 1) ^ 2 ≤ phase ^ 2 := sq_le_sq.mpr hcos
  have hsinSq : Real.sin phase ^ 2 ≤ phase ^ 2 := sq_le_sq.mpr hsin
  have hphaseSq : phase ^ 2 ≤ epsilon ^ 2 := sq_le_sq.mpr hphase
  simp only [nonlinearCoefficientSqDistance, sqNorm2, vecSub,
    nonlinearCircleCoefficient, sub_zero]
  nlinarith

theorem phaseGaugeCoefficientSqDistance_bound (phi epsilon z : ℝ) :
    phaseGaugeCoefficientSqDistance phi epsilon z ≤ 2 * epsilon ^ 2 := by
  let phase := nonlinearPhase epsilon z
  have hcos : |Real.cos (phi + phase) - Real.cos phi| ≤ |phase| := by
    have h := Real.abs_cos_sub_cos_le (phi + phase) phi
    simpa only [add_sub_cancel_left] using h
  have hsin : |Real.sin (phi + phase) - Real.sin phi| ≤ |phase| := by
    have h := Real.abs_sin_sub_sin_le (phi + phase) phi
    simpa only [add_sub_cancel_left] using h
  have hphase : |phase| ≤ |epsilon| := nonlinearPhase_abs_le_amplitude epsilon z
  have hcosSq : (Real.cos (phi + phase) - Real.cos phi) ^ 2 ≤ phase ^ 2 := sq_le_sq.mpr hcos
  have hsinSq : (Real.sin (phi + phase) - Real.sin phi) ^ 2 ≤ phase ^ 2 := sq_le_sq.mpr hsin
  have hphaseSq : phase ^ 2 ≤ epsilon ^ 2 := sq_le_sq.mpr hphase
  simp only [phaseGaugeCoefficientSqDistance, sqNorm2, vecSub,
    phaseGaugeCircleCoefficient, phaseGaugeCorrection]
  nlinarith

theorem phaseGauge_tame_bound_and_levi_invariance (phi epsilon : ℝ) :
    (∀ z, phaseGaugeWronskian phi epsilon z = nonlinearWronskian epsilon z) ∧
      ∀ z, phaseGaugeCoefficientSqDistance phi epsilon z ≤
        2 * nonlinearGlobalLeviBudgetSq epsilon := by
  constructor
  · intro z
    rw [phaseGaugeWronskian_eq, nonlinearWronskian_eq]
  · intro z
    simpa [nonlinearGlobalLeviBudgetSq] using
      phaseGaugeCoefficientSqDistance_bound phi epsilon z

theorem nonlinear_torus_period_fixed_tame_correction (epsilon : ℝ) :
    Function.Periodic (nonlinearCircleCoefficient epsilon) (2 * Real.pi) ∧
      (NonlinearTorusInvolutive epsilon ↔ epsilon = 0) ∧
      ∀ z, nonlinearCoefficientSqDistance epsilon z ≤
        2 * nonlinearGlobalLeviBudgetSq epsilon := by
  refine ⟨nonlinearCircleCoefficient_periodic epsilon,
    nonlinearTorusInvolutive_iff epsilon, ?_⟩
  intro z
  simpa [nonlinearGlobalLeviBudgetSq] using
    nonlinearCoefficientSqDistance_bound epsilon z

#print axioms nonlinearCircle_fst_formula_hasDerivAt
#print axioms nonlinearCircle_snd_formula_hasDerivAt
#print axioms nonlinearWronskian_eq
#print axioms phaseGaugeWronskian_eq
#print axioms nonlinearWronskian_periodic
#print axioms nonlinearTorusInvolutive_iff
#print axioms nonlinearWronskian_sq_attains_budget
#print axioms phaseGauge_tame_bound_and_levi_invariance
#print axioms nonlinear_torus_period_fixed_tame_correction

end QFUS
