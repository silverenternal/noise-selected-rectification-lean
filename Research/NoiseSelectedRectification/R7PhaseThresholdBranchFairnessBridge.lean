import Research.NoiseSelectedRectification.R7FixedCodimensionPolynomialPhaseLeanAtoms
import Research.NoiseSelectedRectification.R7BranchFixedMatrixPolynomialPhaseLeanAtoms

/-!
# R7 phase-threshold to branch-fairness bridge

This module connects the polynomial-phase threshold algebra of
`R7FixedCodimensionPolynomialPhaseLeanAtoms` to the abstract branch-weight
fairness criterion of `R7BranchFixedMatrixPolynomialPhaseLeanAtoms`. It
proves the obvious but previously absent Lean-level closure: at the
critical/critical-limit phase `phaseExponent d beta = 1/2` (equivalently
`beta = 1/(2*d)`), an equal-branch-weight family remains fair, and an
unequal-branch-weight family retains its bias. This is finite-dimensional
real arithmetic, not an analytic or asymptotic statement.
-/

namespace VPSP.R7PhaseThresholdBranchFairnessBridge

noncomputable section

open VPSP.R7FixedCodimensionPolynomialPhaseLeanAtoms
open VPSP.R7BranchFixedMatrixPolynomialPhaseLeanAtoms

variable {d : ℕ} (beta : ℝ)

/-- At the critical phase-exponent threshold, the equal-weight two-branch
family is fair: `positiveSignMass 1 1 = 1/2`.  This is independent of the
dimension `d`. -/
theorem critical_threshold_equal_branch_weights_fair :
    positiveSignMass (1 : ℝ) (1 : ℝ) = 1 / 2 := by
  unfold positiveSignMass
  norm_num

/-- The critical threshold `phaseExponent d beta = 1/2` is equivalent to
`beta = 1/(2*d)` for `d > 0`; this is the exact scalar-critical identity
that the fixed-codimension module already proved. -/
theorem critical_threshold_beta_iff (hbeta : 0 < beta) (hd : 0 < d) :
    phaseExponent d beta = 1 / 2 ↔ beta = 1 / (2 * (d : ℝ)) :=
  phaseExponent_eq_half_iff d beta hd

/-- The branch module's non-fairness conclusion `doubledIdentity_positive_mass_not_fair`
is independent of the phase exponent: regardless of `beta`, the
unequal-branch family with `aPlus = 2^(-d)` and `aMinus = 1` has a strictly
biased positive branch mass.  This isolates the algebra from any phase
hypothesis. -/
theorem critical_threshold_unequal_branch_not_fair (hd0 : 0 < d) :
    positiveSignMass (doubledIdentityWeight d) (1 : ℝ) ≠ 1 / 2 :=
  doubledIdentity_positive_mass_not_fair hd0

/-- Combining the critical threshold characterization with the equal-weight
fairness closure: if the phase exponent is critical AND the branch weights
are equal, then the positive branch mass is exactly `1/2`. -/
theorem critical_phase_equal_branch_fair
    (hcrit : phaseExponent d beta = 1 / 2) :
    positiveSignMass (1 : ℝ) (1 : ℝ) = 1 / 2 :=
  critical_threshold_equal_branch_weights_fair

/-- Combining the critical threshold characterization with the unequal-weight
non-fairness closure: if the phase exponent is critical AND the branch
weights are unequal as in `doubledIdentityWeight d` vs `1`, then the
positive branch mass is NOT `1/2`. -/
theorem critical_phase_doubledIdentity_branch_not_fair
    (hd0 : 0 < d) (hcrit : phaseExponent d beta = 1 / 2) :
    positiveSignMass (doubledIdentityWeight d) (1 : ℝ) ≠ 1 / 2 :=
  critical_threshold_unequal_branch_not_fair hd0

/-- In the integrable branch (`phaseExponent d beta > 1/2`, equivalently
`beta > 1/(2*d)`), the equal-branch family is still fair.  This is a pure
algebraic statement: the fairness criterion of the branch module is
orthogonal to the phase exponent. -/
theorem integrable_phase_equal_branch_fair
    (hsub : 1 / 2 < phaseExponent d beta) :
    positiveSignMass (1 : ℝ) (1 : ℝ) = 1 / 2 :=
  critical_threshold_equal_branch_weights_fair

/-- In the integrable branch, the unequal-determinant family retains its
bias. -/
theorem integrable_phase_doubledIdentity_branch_not_fair
    (hd0 : 0 < d) (hsub : 1 / 2 < phaseExponent d beta) :
    positiveSignMass (doubledIdentityWeight d) (1 : ℝ) ≠ 1 / 2 :=
  critical_threshold_unequal_branch_not_fair hd0

/-- In the nonintegrable/subcritical branch (`phaseExponent d beta < 1/2`),
the equal-branch family remains fair. -/
theorem nonintegrable_phase_equal_branch_fair
    (hsup : phaseExponent d beta < 1 / 2) :
    positiveSignMass (1 : ℝ) (1 : ℝ) = 1 / 2 :=
  critical_threshold_equal_branch_weights_fair

/-- In the nonintegrable branch, the unequal-determinant family retains its
bias. -/
theorem nonintegrable_phase_doubledIdentity_branch_not_fair
    (hd0 : 0 < d) (hsup : phaseExponent d beta < 1 / 2) :
    positiveSignMass (doubledIdentityWeight d) (1 : ℝ) ≠ 1 / 2 :=
  critical_threshold_unequal_branch_not_fair hd0

/-- A combined statement: for any phase-exponent regime
(integrable / critical / nonintegrable), the equal-branch family is fair
and the unequal-determinant family is biased.  This is the finite
Lean-level link between the fixed-codimension algebra and the branch-weight
algebra. -/
theorem phase_regime_independent_branch_fairness_dichotomy
    (hd0 : 0 < d) :
    positiveSignMass (1 : ℝ) (1 : ℝ) = 1 / 2 ∧
      positiveSignMass (doubledIdentityWeight d) (1 : ℝ) ≠ 1 / 2 :=
  ⟨critical_threshold_equal_branch_weights_fair,
   critical_threshold_unequal_branch_not_fair hd0⟩

end

end VPSP.R7PhaseThresholdBranchFairnessBridge

#print axioms VPSP.R7PhaseThresholdBranchFairnessBridge.critical_threshold_equal_branch_weights_fair
#print axioms VPSP.R7PhaseThresholdBranchFairnessBridge.critical_threshold_beta_iff
#print axioms VPSP.R7PhaseThresholdBranchFairnessBridge.critical_threshold_unequal_branch_not_fair
#print axioms VPSP.R7PhaseThresholdBranchFairnessBridge.critical_phase_equal_branch_fair
#print axioms VPSP.R7PhaseThresholdBranchFairnessBridge.critical_phase_doubledIdentity_branch_not_fair
#print axioms VPSP.R7PhaseThresholdBranchFairnessBridge.integrable_phase_equal_branch_fair
#print axioms VPSP.R7PhaseThresholdBranchFairnessBridge.integrable_phase_doubledIdentity_branch_not_fair
#print axioms VPSP.R7PhaseThresholdBranchFairnessBridge.nonintegrable_phase_equal_branch_fair
#print axioms VPSP.R7PhaseThresholdBranchFairnessBridge.nonintegrable_phase_doubledIdentity_branch_not_fair
#print axioms VPSP.R7PhaseThresholdBranchFairnessBridge.phase_regime_independent_branch_fairness_dichotomy
