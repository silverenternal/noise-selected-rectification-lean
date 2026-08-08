import Mathlib

/-!
# Why the classical posterior-characteristic package is not an RLF package

The positive-noise radial posterior quotient has, on every compact
preterminal interval, joint continuity, local spatial Lipschitz bounds and a
linear-growth estimate.  These facts give pointwise classical
characteristics.  They do *not*, as a matter of logic, give the global
Gaussian-Sobolev and density estimates required by a regular Lagrangian-flow
theorem.

This file formalizes the elementary obstruction used by the M5 decision: even
a smooth scalar field with linear growth can have arbitrarily negative spatial
derivatives.  The witness is deliberately not
the posterior quotient.  It proves that the posterior's existing local and
growth lemmas cannot be promoted to RLF wording without a separate global
derivative/divergence argument for that exact quotient.
-/

namespace VPSP.RadialTwistRLFHypotheses

noncomputable section

/-- A smooth field with linear growth.  At odd integers it has fixed points
whose linearized divergence is arbitrarily negative. -/
def oscillatoryLinearField (x : ℝ) : ℝ := x * Real.sin (x * Real.pi)

/-- The witness has the same kind of global linear-amplitude control that is
used to continue classical ODE trajectories. -/
theorem abs_oscillatoryLinearField_le (x : ℝ) :
    |oscillatoryLinearField x| ≤ |x| := by
  unfold oscillatoryLinearField
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_sin_le_one _)

/-- Each natural-number lattice point is an equilibrium. -/
theorem oscillatoryLinearField_nat_eq_zero (n : ℕ) :
    oscillatoryLinearField n = 0 := by
  unfold oscillatoryLinearField
  simp [Real.sin_nat_mul_pi]

/-- Exact derivative of the witness. -/
theorem hasDerivAt_oscillatoryLinearField (x : ℝ) :
    HasDerivAt (fun y : ℝ => y * Real.sin (y * Real.pi))
      (Real.sin (x * Real.pi) + x * (Real.cos (x * Real.pi) * Real.pi)) x := by
  have hinner : HasDerivAt (fun y : ℝ => y * Real.pi) Real.pi x := by
    simpa using (hasDerivAt_id x).mul_const Real.pi
  have hproduct := (hasDerivAt_id x).mul
    ((Real.hasDerivAt_sin (x * Real.pi)).comp x hinner)
  change HasDerivAt (id * (Real.sin ∘ fun y : ℝ => y * Real.pi)) _ x
  simpa only [Function.comp_apply, id_eq, one_mul] using hproduct

/-- At an odd integer the divergence is exactly a negative quantity whose
magnitude grows linearly with the integer. -/
theorem deriv_oscillatoryLinearField_odd (n : ℕ) :
    deriv oscillatoryLinearField (((2 * n + 1 : ℕ) : ℝ)) =
      -(((2 * n + 1 : ℕ) : ℝ) * Real.pi) := by
  change deriv (fun x : ℝ => x * Real.sin (x * Real.pi)) _ = _
  have hderiv :=
    (hasDerivAt_oscillatoryLinearField (((2 * n + 1 : ℕ) : ℝ))).deriv
  rw [hderiv]
  have hsin : Real.sin (((2 * n + 1 : ℕ) : ℝ) * Real.pi) = 0 := by
    exact Real.sin_nat_mul_pi _
  have hcos : Real.cos (((2 * n + 1 : ℕ) : ℝ) * Real.pi) = -1 := by
    rw [Real.cos_nat_mul_pi]
    exact (show Odd (2 * n + 1) by exact ⟨n, rfl⟩).neg_one_pow
  rw [hsin, hcos]
  ring

/-- There is no global lower bound on the derivative of the witness.  Thus
linear growth by itself does not bound negative divergence.  This does not
by itself rule out the weaker Gaussian exponential-divergence condition used
by Ambrosio--Figalli; it only blocks an invalid inference from growth alone. -/
theorem not_bddBelow_deriv_oscillatoryLinearField :
    ¬ BddBelow (Set.range (deriv oscillatoryLinearField)) := by
  intro hbounded
  rcases hbounded with ⟨a, ha⟩
  obtain ⟨n : ℕ, hn⟩ : ∃ n : ℕ, -a / Real.pi + 1 < (2 * n + 1 : ℕ) := by
    obtain ⟨m : ℕ, hm⟩ := exists_nat_gt (-a / Real.pi)
    refine ⟨m, ?_⟩
    have hm' : -a / Real.pi < (m : ℝ) := by exact_mod_cast hm
    have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    norm_num [Nat.cast_add, Nat.cast_mul]
    nlinarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hn' : -a < ((2 * n + 1 : ℕ) : ℝ) * Real.pi := by
    have := (div_lt_iff₀ hpi).mp (show -a / Real.pi < ((2 * n + 1 : ℕ) : ℝ) by
      linarith)
    simpa using this
  have hmem := ha ⟨(((2 * n + 1 : ℕ) : ℝ)), rfl⟩
  rw [deriv_oscillatoryLinearField_odd n] at hmem
  linarith

/-- The logical M5 obstruction in one theorem: a smooth linear-growth field
can have unbounded negative derivative.  Consequently the existing posterior
facts (local Lipschitz plus linear growth) are insufficient evidence for an
RLF; the exact posterior quotient must separately supply the global
Gaussian-derivative/divergence estimates required by the selected theorem. -/
theorem linear_growth_and_classical_regulariy_do_not_imply_compression_gate :
    (∀ x : ℝ, |oscillatoryLinearField x| ≤ |x|) ∧
    (∀ n : ℕ, oscillatoryLinearField n = 0) ∧
    ¬ BddBelow (Set.range (deriv oscillatoryLinearField)) := by
  exact ⟨abs_oscillatoryLinearField_le,
    oscillatoryLinearField_nat_eq_zero,
    not_bddBelow_deriv_oscillatoryLinearField⟩

end

end VPSP.RadialTwistRLFHypotheses

#print axioms VPSP.RadialTwistRLFHypotheses.abs_oscillatoryLinearField_le
#print axioms VPSP.RadialTwistRLFHypotheses.oscillatoryLinearField_nat_eq_zero
#print axioms VPSP.RadialTwistRLFHypotheses.hasDerivAt_oscillatoryLinearField
#print axioms VPSP.RadialTwistRLFHypotheses.deriv_oscillatoryLinearField_odd
#print axioms VPSP.RadialTwistRLFHypotheses.not_bddBelow_deriv_oscillatoryLinearField
#print axioms VPSP.RadialTwistRLFHypotheses.linear_growth_and_classical_regulariy_do_not_imply_compression_gate
