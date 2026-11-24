import Mathlib.Analysis.Normed.Module.Basic

/-!
# Algebra of a multibranch posterior quotient

When a posterior numerator and denominator split into core and outside
contributions, the full conditional velocity is a denominator-weighted mixture
of the two branch velocities.  This elementary identity is the exact interface
required after the positive-mass overlap theorem: discarding the outside branch
is valid only after controlling its posterior weight or its velocity mismatch.

The file is deliberately finite-dimensional and algebraic.  It does not assert
that any particular integral is finite or that an endpoint-uniform estimate is
available.
-/

namespace VPSP.PosteriorMultibranchQuotient

noncomputable section

/-- Conditional velocity represented by a vector numerator and scalar
denominator. -/
def branchVelocity (numerator : ℝ × ℝ) (denominator : ℝ) : ℝ × ℝ :=
  denominator⁻¹ • numerator

/-- Full two-branch quotient before rewriting it as a convex mixture. -/
def fullVelocity (coreNumerator outsideNumerator : ℝ × ℝ)
    (coreDenominator outsideDenominator : ℝ) : ℝ × ℝ :=
  (coreDenominator + outsideDenominator)⁻¹ •
    (coreNumerator + outsideNumerator)

def corePosteriorWeight (coreDenominator outsideDenominator : ℝ) : ℝ :=
  coreDenominator / (coreDenominator + outsideDenominator)

def outsidePosteriorWeight (coreDenominator outsideDenominator : ℝ) : ℝ :=
  outsideDenominator / (coreDenominator + outsideDenominator)

theorem posteriorWeights_add_one
    {coreDenominator outsideDenominator : ℝ}
    (hsum : coreDenominator + outsideDenominator ≠ 0) :
    corePosteriorWeight coreDenominator outsideDenominator +
        outsidePosteriorWeight coreDenominator outsideDenominator = 1 := by
  unfold corePosteriorWeight outsidePosteriorWeight
  field_simp

/-- Exact branch-mixture representation of the full posterior velocity. -/
theorem fullVelocity_eq_weighted_branches
    {coreNumerator outsideNumerator : ℝ × ℝ}
    {coreDenominator outsideDenominator : ℝ}
    (hcore : coreDenominator ≠ 0)
    (houtside : outsideDenominator ≠ 0)
    (hsum : coreDenominator + outsideDenominator ≠ 0) :
    fullVelocity coreNumerator outsideNumerator
        coreDenominator outsideDenominator =
      corePosteriorWeight coreDenominator outsideDenominator •
          branchVelocity coreNumerator coreDenominator +
        outsidePosteriorWeight coreDenominator outsideDenominator •
          branchVelocity outsideNumerator outsideDenominator := by
  ext <;>
    simp [fullVelocity, branchVelocity, corePosteriorWeight,
      outsidePosteriorWeight, smul_eq_mul] <;>
    field_simp

/-- The exact error made by replacing the full quotient with the core-only
quotient.  It is the outside posterior weight times the branch-velocity
mismatch, not merely the outside source mass. -/
theorem fullVelocity_sub_coreVelocity
    {coreNumerator outsideNumerator : ℝ × ℝ}
    {coreDenominator outsideDenominator : ℝ}
    (hcore : coreDenominator ≠ 0)
    (houtside : outsideDenominator ≠ 0)
    (hsum : coreDenominator + outsideDenominator ≠ 0) :
    fullVelocity coreNumerator outsideNumerator
          coreDenominator outsideDenominator -
        branchVelocity coreNumerator coreDenominator =
      outsidePosteriorWeight coreDenominator outsideDenominator •
        (branchVelocity outsideNumerator outsideDenominator -
          branchVelocity coreNumerator coreDenominator) := by
  rw [fullVelocity_eq_weighted_branches hcore houtside hsum]
  have hweights := posteriorWeights_add_one hsum
  have hcoreWeight :
      corePosteriorWeight coreDenominator outsideDenominator =
        1 - outsidePosteriorWeight coreDenominator outsideDenominator := by
    linarith
  rw [hcoreWeight]
  ext <;>
    simp [smul_eq_mul] <;>
    ring

theorem corePosteriorWeight_pos
    {coreDenominator outsideDenominator : ℝ}
    (hcore : 0 < coreDenominator) (houtside : 0 < outsideDenominator) :
    0 < corePosteriorWeight coreDenominator outsideDenominator := by
  exact div_pos hcore (add_pos hcore houtside)

theorem outsidePosteriorWeight_pos
    {coreDenominator outsideDenominator : ℝ}
    (hcore : 0 < coreDenominator) (houtside : 0 < outsideDenominator) :
    0 < outsidePosteriorWeight coreDenominator outsideDenominator := by
  exact div_pos houtside (add_pos hcore houtside)

theorem outsidePosteriorWeight_lt_one
    {coreDenominator outsideDenominator : ℝ}
    (hcore : 0 < coreDenominator) (houtside : 0 < outsideDenominator) :
    outsidePosteriorWeight coreDenominator outsideDenominator < 1 := by
  unfold outsidePosteriorWeight
  exact (div_lt_one (add_pos hcore houtside)).2 (by linarith)

/-- Ratio gate used by analytic branch estimates: adding the outside mass to
the denominator can only decrease its own posterior weight. -/
theorem outsidePosteriorWeight_le_outside_div_core
    {coreDenominator outsideDenominator : ℝ}
    (hcore : 0 < coreDenominator) (houtside : 0 ≤ outsideDenominator) :
    outsidePosteriorWeight coreDenominator outsideDenominator ≤
      outsideDenominator / coreDenominator := by
  unfold outsidePosteriorWeight
  exact div_le_div_of_nonneg_left houtside hcore
    (le_add_of_nonneg_right houtside)

/-! ## Quantitative stability of one branch quotient -/

theorem branchVelocity_sub_branchVelocity_decomposition
    (numerator referenceNumerator : ℝ × ℝ)
    {denominator referenceDenominator : ℝ}
    (hdenominator : denominator ≠ 0)
    (hreference : referenceDenominator ≠ 0) :
    branchVelocity numerator denominator -
        branchVelocity referenceNumerator referenceDenominator =
      denominator⁻¹ • (numerator - referenceNumerator) +
        (denominator⁻¹ - referenceDenominator⁻¹) • referenceNumerator := by
  ext <;>
    simp [branchVelocity, smul_eq_mul] <;>
    field_simp [hdenominator, hreference] <;>
    ring

/-- A denominator lower bound and numerator/denominator errors give an
explicit quotient error.  This is the deterministic algebra needed after the
posterior integral estimates; no convergence hypothesis is hidden here. -/
theorem norm_branchVelocity_sub_branchVelocity_le
    (numerator referenceNumerator : ℝ × ℝ)
    {denominator referenceDenominator : ℝ}
    (hdenominator : 0 < denominator)
    (hreference : 0 < referenceDenominator) :
    ‖branchVelocity numerator denominator -
        branchVelocity referenceNumerator referenceDenominator‖ ≤
      denominator⁻¹ * ‖numerator - referenceNumerator‖ +
        (|denominator - referenceDenominator| /
          (denominator * referenceDenominator)) * ‖referenceNumerator‖ := by
  rw [branchVelocity_sub_branchVelocity_decomposition numerator referenceNumerator
    (ne_of_gt hdenominator) (ne_of_gt hreference)]
  calc
    ‖denominator⁻¹ • (numerator - referenceNumerator) +
        (denominator⁻¹ - referenceDenominator⁻¹) • referenceNumerator‖ ≤
      ‖denominator⁻¹ • (numerator - referenceNumerator)‖ +
        ‖(denominator⁻¹ - referenceDenominator⁻¹) • referenceNumerator‖ :=
      norm_add_le _ _
    _ = denominator⁻¹ * ‖numerator - referenceNumerator‖ +
        |denominator⁻¹ - referenceDenominator⁻¹| * ‖referenceNumerator‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hdenominator)]
    _ = denominator⁻¹ * ‖numerator - referenceNumerator‖ +
        (|denominator - referenceDenominator| /
          (denominator * referenceDenominator)) * ‖referenceNumerator‖ := by
      congr 2
      rw [show denominator⁻¹ - referenceDenominator⁻¹ =
        (referenceDenominator - denominator) /
          (denominator * referenceDenominator) by
        field_simp [ne_of_gt hdenominator, ne_of_gt hreference]]
      rw [abs_div, abs_mul, abs_of_pos hdenominator,
        abs_of_pos hreference, abs_sub_comm]

/-- Stable full/core comparison written directly in terms of the outside
numerator and denominator.  In particular it never divides by the outside
denominator, which may vanish much faster than its numerator near an endpoint. -/
theorem norm_fullVelocity_sub_coreVelocity_le_direct
    (coreNumerator outsideNumerator : ℝ × ℝ)
    {coreDenominator outsideDenominator : ℝ}
    (hcore : 0 < coreDenominator) (houtside : 0 ≤ outsideDenominator) :
    ‖fullVelocity coreNumerator outsideNumerator
          coreDenominator outsideDenominator -
        branchVelocity coreNumerator coreDenominator‖ ≤
      (coreDenominator + outsideDenominator)⁻¹ * ‖outsideNumerator‖ +
        (outsideDenominator /
          ((coreDenominator + outsideDenominator) * coreDenominator)) *
            ‖coreNumerator‖ := by
  have hfull : 0 < coreDenominator + outsideDenominator :=
    add_pos_of_pos_of_nonneg hcore houtside
  have hq := norm_branchVelocity_sub_branchVelocity_le
    (coreNumerator + outsideNumerator) coreNumerator hfull hcore
  rw [add_sub_cancel_left] at hq
  have hdiff :
      |(coreDenominator + outsideDenominator) - coreDenominator| =
        outsideDenominator := by
    rw [add_sub_cancel_left, abs_of_nonneg houtside]
  simpa [fullVelocity, branchVelocity, smul_add, hdiff,
    abs_of_nonneg houtside] using hq

/-! ## Centred quotient defects -/

/-- A branch quotient converges to a proposed vector `b` exactly when its
centred numerator `numerator - denominator • b` is small relative to the
denominator.  This formulation keeps numerator and denominator cancellation
coupled. -/
theorem branchVelocity_sub_reference_eq_centered
    (numerator reference : ℝ × ℝ) {denominator : ℝ}
    (hdenominator : denominator ≠ 0) :
    branchVelocity numerator denominator - reference =
      denominator⁻¹ • (numerator - denominator • reference) := by
  ext <;>
    simp [branchVelocity, smul_eq_mul] <;>
    field_simp [hdenominator]

/-- Exact two-branch centred decomposition around one proposed limit. -/
theorem fullVelocity_sub_reference_eq_centered
    (coreNumerator outsideNumerator reference : ℝ × ℝ)
    {coreDenominator outsideDenominator : ℝ}
    (hsum : coreDenominator + outsideDenominator ≠ 0) :
    fullVelocity coreNumerator outsideNumerator
        coreDenominator outsideDenominator - reference =
      (coreDenominator + outsideDenominator)⁻¹ •
        ((coreNumerator - coreDenominator • reference) +
          (outsideNumerator - outsideDenominator • reference)) := by
  ext <;>
    simp [fullVelocity, smul_eq_mul] <;>
    field_simp [hsum] <;>
    ring

/-- Stable norm bound for the full centred quotient.  It never forms either
branch quotient separately. -/
theorem norm_fullVelocity_sub_reference_le_centered
    (coreNumerator outsideNumerator reference : ℝ × ℝ)
    {coreDenominator outsideDenominator : ℝ}
    (hcore : 0 < coreDenominator) (houtside : 0 ≤ outsideDenominator) :
    ‖fullVelocity coreNumerator outsideNumerator
        coreDenominator outsideDenominator - reference‖ ≤
      (coreDenominator + outsideDenominator)⁻¹ *
        (‖coreNumerator - coreDenominator • reference‖ +
          ‖outsideNumerator - outsideDenominator • reference‖) := by
  have hsum : 0 < coreDenominator + outsideDenominator :=
    add_pos_of_pos_of_nonneg hcore houtside
  rw [fullVelocity_sub_reference_eq_centered _ _ _ (ne_of_gt hsum)]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsum)]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_pos.mpr hsum).le

/-- The outside centred defect is controlled by its true numerator and mass;
no division by a vanishing outside denominator occurs. -/
theorem norm_outside_centered_le
    (outsideNumerator reference : ℝ × ℝ) {outsideDenominator : ℝ}
    (houtside : 0 ≤ outsideDenominator) :
    ‖outsideNumerator - outsideDenominator • reference‖ ≤
      ‖outsideNumerator‖ + outsideDenominator * ‖reference‖ := by
  calc
    ‖outsideNumerator - outsideDenominator • reference‖ ≤
        ‖outsideNumerator‖ + ‖outsideDenominator • reference‖ := norm_sub_le _ _
    _ = ‖outsideNumerator‖ + outsideDenominator * ‖reference‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg houtside]

/-- Hybrid centred decomposition: the core defect is already normalized by
the core denominator, whereas the outside defect is kept unnormalized.  This
is the endpoint-stable representation used when the outside mass vanishes. -/
theorem fullVelocity_sub_reference_eq_coreNormalized_add_outsideCentered
    (coreNumerator outsideNumerator reference : ℝ × ℝ)
    {coreDenominator outsideDenominator : ℝ}
    (hcore : coreDenominator ≠ 0)
    (hsum : coreDenominator + outsideDenominator ≠ 0) :
    fullVelocity coreNumerator outsideNumerator
        coreDenominator outsideDenominator - reference =
      corePosteriorWeight coreDenominator outsideDenominator •
          (coreDenominator⁻¹ •
            (coreNumerator - coreDenominator • reference)) +
        (coreDenominator + outsideDenominator)⁻¹ •
          (outsideNumerator - outsideDenominator • reference) := by
  rw [fullVelocity_sub_reference_eq_centered _ _ _ hsum]
  ext <;>
    simp [corePosteriorWeight, smul_eq_mul] <;>
    field_simp [hcore, hsum]

/-- Norm gate corresponding to the hybrid decomposition.  The core posterior
weight is at most one, and the full inverse denominator is bounded by the
core inverse. -/
theorem norm_fullVelocity_sub_reference_le_coreNormalized_add_outsideCentered
    (coreNumerator outsideNumerator reference : ℝ × ℝ)
    {coreDenominator outsideDenominator : ℝ}
    (hcore : 0 < coreDenominator) (houtside : 0 ≤ outsideDenominator) :
    ‖fullVelocity coreNumerator outsideNumerator
        coreDenominator outsideDenominator - reference‖ ≤
      ‖coreDenominator⁻¹ •
          (coreNumerator - coreDenominator • reference)‖ +
        coreDenominator⁻¹ *
          ‖outsideNumerator - outsideDenominator • reference‖ := by
  have hsum : 0 < coreDenominator + outsideDenominator :=
    add_pos_of_pos_of_nonneg hcore houtside
  rw [fullVelocity_sub_reference_eq_coreNormalized_add_outsideCentered
    _ _ _ (ne_of_gt hcore) (ne_of_gt hsum)]
  calc
    ‖corePosteriorWeight coreDenominator outsideDenominator •
          (coreDenominator⁻¹ •
            (coreNumerator - coreDenominator • reference)) +
        (coreDenominator + outsideDenominator)⁻¹ •
          (outsideNumerator - outsideDenominator • reference)‖ ≤
      ‖corePosteriorWeight coreDenominator outsideDenominator •
          (coreDenominator⁻¹ •
            (coreNumerator - coreDenominator • reference))‖ +
        ‖(coreDenominator + outsideDenominator)⁻¹ •
          (outsideNumerator - outsideDenominator • reference)‖ := norm_add_le _ _
    _ ≤ ‖coreDenominator⁻¹ •
          (coreNumerator - coreDenominator • reference)‖ +
        coreDenominator⁻¹ *
          ‖outsideNumerator - outsideDenominator • reference‖ := by
      have hweight0 : 0 ≤ corePosteriorWeight coreDenominator outsideDenominator :=
        (div_nonneg hcore.le hsum.le)
      have hweight1 : corePosteriorWeight coreDenominator outsideDenominator ≤ 1 := by
        unfold corePosteriorWeight
        exact (div_le_one hsum).2 (le_add_of_nonneg_right houtside)
      have hinv : (coreDenominator + outsideDenominator)⁻¹ ≤
          coreDenominator⁻¹ := by
        exact (inv_le_inv₀ hsum hcore).2 (le_add_of_nonneg_right houtside)
      simp only [norm_smul, Real.norm_eq_abs]
      rw [abs_of_nonneg hweight0, abs_of_pos (inv_pos.mpr hcore),
        abs_of_pos (inv_pos.mpr hsum)]
      exact add_le_add
        (mul_le_of_le_one_left
          (mul_nonneg (inv_nonneg.mpr hcore.le) (norm_nonneg _)) hweight1)
        (mul_le_mul_of_nonneg_right hinv (norm_nonneg _))

/-! ## Why source-tail mass is not a posterior-weight bound -/

/-- A small outside prior mass `epsilon` paired with a much smaller core
likelihood.  Both denominator contributions stay strictly positive. -/
def amplifiedCoreDenominator (epsilon : ℝ) : ℝ :=
  (1 - epsilon) * epsilon ^ 2

def amplifiedOutsideDenominator (epsilon : ℝ) : ℝ := epsilon

theorem amplifiedPosteriorWeight_formula
    {epsilon : ℝ} (hepsilon : epsilon ≠ 0) :
    outsidePosteriorWeight (amplifiedCoreDenominator epsilon)
        (amplifiedOutsideDenominator epsilon) =
      (1 + (1 - epsilon) * epsilon)⁻¹ := by
  unfold outsidePosteriorWeight amplifiedCoreDenominator
    amplifiedOutsideDenominator
  field_simp
  ring

/-- Even though the outside source mass is `epsilon -> 0`, its posterior
weight can remain at least `4/5`.  Therefore LC2 needs a likelihood-ratio or
branch-velocity estimate, not tail probability alone. -/
theorem amplifiedOutsidePosteriorWeight_ge_four_fifths
    {epsilon : ℝ} (hepsilon0 : 0 < epsilon) (hepsilon1 : epsilon < 1) :
    (4 / 5 : ℝ) ≤
      outsidePosteriorWeight (amplifiedCoreDenominator epsilon)
        (amplifiedOutsideDenominator epsilon) := by
  rw [amplifiedPosteriorWeight_formula (ne_of_gt hepsilon0)]
  rw [inv_eq_one_div]
  have ha : (1 - epsilon) * epsilon ≤ 1 / 4 := by
    nlinarith [sq_nonneg (epsilon - 1 / 2)]
  have hden : 0 < 1 + (1 - epsilon) * epsilon := by
    positivity
  apply (le_div_iff₀ hden).2
  nlinarith

/-- Norm-level form of the exact branch error. -/
theorem norm_fullVelocity_sub_coreVelocity
    {coreNumerator outsideNumerator : ℝ × ℝ}
    {coreDenominator outsideDenominator : ℝ}
    (hcore : 0 < coreDenominator) (houtside : 0 < outsideDenominator) :
    ‖fullVelocity coreNumerator outsideNumerator
          coreDenominator outsideDenominator -
        branchVelocity coreNumerator coreDenominator‖ =
      outsidePosteriorWeight coreDenominator outsideDenominator *
        ‖branchVelocity outsideNumerator outsideDenominator -
          branchVelocity coreNumerator coreDenominator‖ := by
  rw [fullVelocity_sub_coreVelocity (ne_of_gt hcore) (ne_of_gt houtside)
    (ne_of_gt (add_pos hcore houtside)), norm_smul]
  rw [Real.norm_eq_abs, abs_of_pos (outsidePosteriorWeight_pos hcore houtside)]

end

end VPSP.PosteriorMultibranchQuotient

#print axioms VPSP.PosteriorMultibranchQuotient.fullVelocity_eq_weighted_branches
#print axioms VPSP.PosteriorMultibranchQuotient.fullVelocity_sub_coreVelocity
#print axioms VPSP.PosteriorMultibranchQuotient.norm_fullVelocity_sub_coreVelocity
#print axioms VPSP.PosteriorMultibranchQuotient.outsidePosteriorWeight_le_outside_div_core
#print axioms VPSP.PosteriorMultibranchQuotient.norm_branchVelocity_sub_branchVelocity_le
#print axioms VPSP.PosteriorMultibranchQuotient.norm_fullVelocity_sub_coreVelocity_le_direct
#print axioms VPSP.PosteriorMultibranchQuotient.branchVelocity_sub_reference_eq_centered
#print axioms VPSP.PosteriorMultibranchQuotient.fullVelocity_sub_reference_eq_centered
#print axioms VPSP.PosteriorMultibranchQuotient.norm_fullVelocity_sub_reference_le_centered
#print axioms VPSP.PosteriorMultibranchQuotient.norm_outside_centered_le
#print axioms VPSP.PosteriorMultibranchQuotient.fullVelocity_sub_reference_eq_coreNormalized_add_outsideCentered
#print axioms VPSP.PosteriorMultibranchQuotient.norm_fullVelocity_sub_reference_le_coreNormalized_add_outsideCentered
#print axioms VPSP.PosteriorMultibranchQuotient.amplifiedOutsidePosteriorWeight_ge_four_fifths
