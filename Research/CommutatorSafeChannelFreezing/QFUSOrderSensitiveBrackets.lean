import Research.CommutatorSafeChannelFreezing.QFUSFrequencyAmplitude

/-!
# Exact order-sensitive bracket calibration

This finite `2 x 2` model separates first-level dwell statistics from the
second-level order information carried by a commutator.  The generators are
nilpotent, so `I + hA` and `I + hB` are their exact exponential steps.

The symmetric `A/2-B-A/2` composition has no quadratic antisymmetric defect;
its remaining cubic residual is computed exactly.  These are BCH,
rough-path-signature, and splitting calibrations, not novelty claims.
-/

namespace QFUS

structure Mat2 where
  m11 : ℝ
  m12 : ℝ
  m21 : ℝ
  m22 : ℝ

def matZero : Mat2 := ⟨0, 0, 0, 0⟩

def matIdentity : Mat2 := ⟨1, 0, 0, 1⟩

def matAdd (X Y : Mat2) : Mat2 :=
  ⟨X.m11 + Y.m11, X.m12 + Y.m12, X.m21 + Y.m21, X.m22 + Y.m22⟩

def matSub (X Y : Mat2) : Mat2 :=
  ⟨X.m11 - Y.m11, X.m12 - Y.m12, X.m21 - Y.m21, X.m22 - Y.m22⟩

def matScale (a : ℝ) (X : Mat2) : Mat2 :=
  ⟨a * X.m11, a * X.m12, a * X.m21, a * X.m22⟩

def matMul (X Y : Mat2) : Mat2 :=
  ⟨X.m11 * Y.m11 + X.m12 * Y.m21,
    X.m11 * Y.m12 + X.m12 * Y.m22,
    X.m21 * Y.m11 + X.m22 * Y.m21,
    X.m21 * Y.m12 + X.m22 * Y.m22⟩

def matApply (X : Mat2) (v : Vec2) : Vec2 :=
  (X.m11 * v.1 + X.m12 * v.2, X.m21 * v.1 + X.m22 * v.2)

def matCommutator (X Y : Mat2) : Mat2 :=
  matSub (matMul X Y) (matMul Y X)

def nilpotentStep (h : ℝ) (X : Mat2) : Mat2 :=
  matAdd matIdentity (matScale h X)

def generatorA : Mat2 := ⟨0, 1, 0, 0⟩

def generatorB : Mat2 := ⟨0, 0, 1, 0⟩

def lieTrotterAB (h : ℝ) : Mat2 :=
  matMul (nilpotentStep h generatorA) (nilpotentStep h generatorB)

def lieTrotterBA (h : ℝ) : Mat2 :=
  matMul (nilpotentStep h generatorB) (nilpotentStep h generatorA)

noncomputable def strangABA (h : ℝ) : Mat2 :=
  matMul (matMul (nilpotentStep (h / 2) generatorA)
    (nilpotentStep h generatorB)) (nilpotentStep (h / 2) generatorA)

noncomputable def symmetricSecondOrderTarget (h : ℝ) : Mat2 :=
  matAdd (matAdd matIdentity (matScale h (matAdd generatorA generatorB)))
    (matScale (h ^ 2 / 2)
      (matAdd (matMul generatorA generatorB) (matMul generatorB generatorA)))

def orderSensitiveCoordinate (X : Mat2) : ℝ := X.m11 - X.m22

structure FirstLevelScheduleStats where
  dwellA : ℝ
  dwellB : ℝ
  writeMagnitudeA : ℝ
  writeMagnitudeB : ℝ

noncomputable def equalDwellStats (h : ℝ) : FirstLevelScheduleStats :=
  ⟨h, h, |h|, |h|⟩

noncomputable def forwardFirstLevelStats (h : ℝ) : FirstLevelScheduleStats :=
  equalDwellStats h

noncomputable def reverseFirstLevelStats (h : ℝ) : FirstLevelScheduleStats :=
  equalDwellStats h

theorem mat_ext (X Y : Mat2)
    (h11 : X.m11 = Y.m11) (h12 : X.m12 = Y.m12)
    (h21 : X.m21 = Y.m21) (h22 : X.m22 = Y.m22) : X = Y := by
  cases X
  cases Y
  simp_all

theorem matSub_eq_zero_iff (X Y : Mat2) : matSub X Y = matZero ↔ X = Y := by
  constructor
  · intro h
    apply mat_ext
    all_goals
      have := congrArg (fun M : Mat2 => M.m11) h
      have := congrArg (fun M : Mat2 => M.m12) h
      have := congrArg (fun M : Mat2 => M.m21) h
      have := congrArg (fun M : Mat2 => M.m22) h
      simp [matSub, matZero] at *
      linarith
  · rintro rfl
    apply mat_ext <;> simp [matSub, matZero]

theorem generatorA_square_zero : matMul generatorA generatorA = matZero := by
  apply mat_ext <;> norm_num [matMul, generatorA, matZero]

theorem generatorB_square_zero : matMul generatorB generatorB = matZero := by
  apply mat_ext <;> norm_num [matMul, generatorB, matZero]

theorem generator_commutator_formula :
    matCommutator generatorA generatorB = ⟨1, 0, 0, -1⟩ := by
  apply mat_ext <;> norm_num [matCommutator, matMul, matSub, generatorA, generatorB]

theorem generator_commutator_nonzero :
    matCommutator generatorA generatorB ≠ matZero := by
  intro h
  have h11 := congrArg (fun M : Mat2 => M.m11) h
  norm_num [matCommutator, generatorA, generatorB, matMul, matSub, matZero] at h11

theorem generator_commutator_reversal :
    matCommutator generatorB generatorA =
      matScale (-1) (matCommutator generatorA generatorB) := by
  apply mat_ext <;> norm_num [matCommutator, generatorA, generatorB, matMul, matSub, matScale]

theorem nilpotent_step_order_discrepancy (h : ℝ) (X Y : Mat2) :
    matSub (matMul (nilpotentStep h X) (nilpotentStep h Y))
        (matMul (nilpotentStep h Y) (nilpotentStep h X)) =
      matScale (h ^ 2) (matCommutator X Y) := by
  apply mat_ext <;>
    simp [matSub, matMul, nilpotentStep, matAdd, matScale, matIdentity, matCommutator] <;> ring

theorem commuting_generators_make_order_invisible (h : ℝ) (X Y : Mat2)
    (hcomm : matCommutator X Y = matZero) :
    matMul (nilpotentStep h X) (nilpotentStep h Y) =
      matMul (nilpotentStep h Y) (nilpotentStep h X) := by
  apply (matSub_eq_zero_iff _ _).mp
  rw [nilpotent_step_order_discrepancy, hcomm]
  apply mat_ext <;> simp [matScale, matZero]

theorem forward_reverse_same_first_level_stats (h : ℝ) :
    forwardFirstLevelStats h = reverseFirstLevelStats h := by
  rfl

theorem lieTrotterAB_formula (h : ℝ) :
    lieTrotterAB h = ⟨1 + h ^ 2, h, h, 1⟩ := by
  apply mat_ext
  all_goals simp [lieTrotterAB, nilpotentStep, generatorA, generatorB,
    matMul, matAdd, matScale, matIdentity] <;> ring

theorem lieTrotterBA_formula (h : ℝ) :
    lieTrotterBA h = ⟨1, h, h, 1 + h ^ 2⟩ := by
  apply mat_ext
  all_goals simp [lieTrotterBA, nilpotentStep, generatorA, generatorB,
    matMul, matAdd, matScale, matIdentity] <;> ring

theorem reversed_schedule_flips_exact_commutator (h : ℝ) :
    matSub (lieTrotterAB h) (lieTrotterBA h) =
        matScale (h ^ 2) (matCommutator generatorA generatorB) ∧
      matSub (lieTrotterBA h) (lieTrotterAB h) =
        matScale (h ^ 2) (matCommutator generatorB generatorA) := by
  constructor
  · exact nilpotent_step_order_discrepancy h generatorA generatorB
  · exact nilpotent_step_order_discrepancy h generatorB generatorA

theorem same_dwell_different_matrix_endpoint (h : ℝ) (hne : h ≠ 0) :
    forwardFirstLevelStats h = reverseFirstLevelStats h ∧
      lieTrotterAB h ≠ lieTrotterBA h := by
  refine ⟨forward_reverse_same_first_level_stats h, ?_⟩
  intro heq
  have h11 := congrArg (fun M : Mat2 => M.m11) heq
  rw [lieTrotterAB_formula, lieTrotterBA_formula] at h11
  simp only at h11
  apply hne
  nlinarith

theorem same_initial_state_different_endpoint (h : ℝ) (hne : h ≠ 0) :
    matApply (lieTrotterAB h) (1, 0) ≠ matApply (lieTrotterBA h) (1, 0) := by
  intro heq
  have hfst := congrArg Prod.fst heq
  simp [lieTrotterAB_formula, lieTrotterBA_formula, matApply] at hfst
  apply hne
  nlinarith

theorem lieTrotter_order_coordinate (h : ℝ) :
    orderSensitiveCoordinate (lieTrotterAB h) = h ^ 2 ∧
      orderSensitiveCoordinate (lieTrotterBA h) = -(h ^ 2) := by
  rw [lieTrotterAB_formula, lieTrotterBA_formula]
  simp [orderSensitiveCoordinate]

theorem strangABA_formula (h : ℝ) :
    strangABA h = ⟨1 + h ^ 2 / 2, h + h ^ 3 / 4, h, 1 + h ^ 2 / 2⟩ := by
  apply mat_ext
  all_goals simp [strangABA, nilpotentStep, generatorA, generatorB,
    matMul, matAdd, matScale, matIdentity] <;> ring

theorem symmetric_second_order_target_formula (h : ℝ) :
    symmetricSecondOrderTarget h = ⟨1 + h ^ 2 / 2, h, h, 1 + h ^ 2 / 2⟩ := by
  apply mat_ext <;> simp [symmetricSecondOrderTarget, generatorA, generatorB,
    matMul, matAdd, matScale, matIdentity]

theorem lieTrotter_exact_quadratic_commutator_residual (h : ℝ) :
    matSub (lieTrotterAB h) (symmetricSecondOrderTarget h) =
      matScale (h ^ 2 / 2) (matCommutator generatorA generatorB) := by
  rw [lieTrotterAB_formula, symmetric_second_order_target_formula,
    generator_commutator_formula]
  apply mat_ext
  all_goals simp [matSub, matScale] <;> ring

theorem symmetric_composition_cancels_quadratic_order_defect (h : ℝ) :
    orderSensitiveCoordinate (strangABA h) = 0 := by
  rw [strangABA_formula]
  simp [orderSensitiveCoordinate]

theorem symmetric_composition_exact_cubic_residual (h : ℝ) :
    matSub (strangABA h) (symmetricSecondOrderTarget h) =
      matScale (h ^ 3 / 4) generatorA := by
  rw [strangABA_formula, symmetric_second_order_target_formula]
  apply mat_ext <;> simp [matSub, matScale, generatorA]

theorem symmetric_composition_finite_error_decomposition (h : ℝ) :
    orderSensitiveCoordinate (strangABA h) = 0 ∧
      matSub (strangABA h) (symmetricSecondOrderTarget h) =
        matScale (h ^ 3 / 4) generatorA :=
  ⟨symmetric_composition_cancels_quadratic_order_defect h,
    symmetric_composition_exact_cubic_residual h⟩

#print axioms generatorA_square_zero
#print axioms generatorB_square_zero
#print axioms nilpotent_step_order_discrepancy
#print axioms commuting_generators_make_order_invisible
#print axioms reversed_schedule_flips_exact_commutator
#print axioms same_dwell_different_matrix_endpoint
#print axioms same_initial_state_different_endpoint
#print axioms lieTrotter_exact_quadratic_commutator_residual
#print axioms symmetric_composition_finite_error_decomposition

end QFUS
