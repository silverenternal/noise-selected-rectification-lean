import Research.NoiseSelectedRectification.P1IntrinsicTubeBudget
import Research.NoiseSelectedRectification.P1EscapingPosteriorCounterexample

/-!
# Factorwise geometric obstruction for the escaping P1 posterior

The escaping posterior is already an actual non-tight Gaussian-posterior
example.  This module links its *real* Gaussian branch density and exact root
slope to the same factorwise `GaussianTubeGeometry` complexity used on the
positive radial side.  It does not pretend to construct a valid global tube
atlas for the escaping map; rather, it proves that every certificate whose
radius/Jacobian/tangential factors are no more favourable than the true
zero-dimensional branch data has a non-summable budget.
-/

namespace VPSP.P1EscapingTubeComplexity

open VPSP.P1IntrinsicTubeBudget
open VPSP.P1EscapingPosteriorCounterexample

noncomputable section

/-- The zero-dimensional intrinsic Gaussian branch weight at the `n`th
escaping root: prior density divided by the exact normal derivative scale. -/
def escapingReferenceTubeBudget (n : ℕ) : ℝ :=
  standardGaussianDensity (n : ℝ) / integerBranchSlope n

theorem escapingReferenceTubeBudget_nonneg (n : ℕ) :
    0 ≤ escapingReferenceTubeBudget n := by
  unfold escapingReferenceTubeBudget
  exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _))
    (integerBranchSlope_pos n).le

theorem escapingReferenceTubeBudget_not_summable :
    ¬ Summable escapingReferenceTubeBudget := by
  change ¬ Summable (fun n : ℕ ↦
    standardGaussianDensity (n : ℝ) / integerBranchSlope n)
  exact integer_branch_coefficients_not_summable

/-! ## The displayed fixed-atlas complexity really fails

The P1 target does not merely ask for a convenient factorwise tube budget.  On
a zero-dimensional clean fibre its displayed quantity has one summand per
root,

`(Gaussian prior / normal slope) * overlap *
  (1 + inverse-radius^q + remainder-bound^q)`.

The constant `1` and the fact that a genuine cover has multiplicity at least
one already force this summand to dominate the actual local posterior weight.
Thus the escaping example is outside the stated complexity class for every
choice of positive chart radii and nonnegative remainder controls; this is not
an artefact of choosing an unfavourable auxiliary geometry.
-/

/-- The zero-dimensional specialization of the displayed `G_q` summand in
`P1_EXACT_THEOREM_TARGET.md`.  `radius` and `remainder` represent any fixed
normal-chart radius and any nonnegative local quadratic-remainder control;
`overlap` is the chart-cover multiplicity at the root. -/
def escapingDisplayedAtlasComplexityTerm (q : ℕ) (radius remainder overlap : ℕ → ℝ)
    (n : ℕ) : ℝ :=
  escapingReferenceTubeBudget n * overlap n *
    (1 + (radius n)⁻¹ ^ q + (remainder n) ^ q)

theorem escapingDisplayedAtlasComplexityTerm_nonneg
    (q : ℕ) (radius remainder overlap : ℕ → ℝ)
    (hradius : ∀ n, 0 < radius n)
    (hremainder : ∀ n, 0 ≤ remainder n)
    (hoverlap : ∀ n, 0 ≤ overlap n) (n : ℕ) :
    0 ≤ escapingDisplayedAtlasComplexityTerm q radius remainder overlap n := by
  unfold escapingDisplayedAtlasComplexityTerm
  have hinverse : 0 ≤ (radius n)⁻¹ := inv_nonneg.mpr (hradius n).le
  exact mul_nonneg
    (mul_nonneg (escapingReferenceTubeBudget_nonneg n) (hoverlap n))
    (add_nonneg (add_nonneg zero_le_one (pow_nonneg hinverse _))
      (pow_nonneg (hremainder n) _))

/-- Every genuine fixed atlas dominates the physical branch coefficient.  The
proof deliberately does not impose an upper bound on chart radii or remainder
constants: divergence follows from the `1` already present in the target
complexity. -/
theorem escapingReferenceTubeBudget_le_displayedAtlasComplexityTerm
    (q : ℕ) (radius remainder overlap : ℕ → ℝ)
    (hradius : ∀ n, 0 < radius n)
    (hremainder : ∀ n, 0 ≤ remainder n)
    (hoverlap : ∀ n, 1 ≤ overlap n) (n : ℕ) :
    escapingReferenceTubeBudget n ≤
      escapingDisplayedAtlasComplexityTerm q radius remainder overlap n := by
  have hweight : 0 ≤ escapingReferenceTubeBudget n :=
    escapingReferenceTubeBudget_nonneg n
  have hinverse : 0 ≤ (radius n)⁻¹ := inv_nonneg.mpr (hradius n).le
  have hfactor : 1 ≤ 1 + (radius n)⁻¹ ^ q + (remainder n) ^ q := by
    have hleft : 0 ≤ (radius n)⁻¹ ^ q := pow_nonneg hinverse _
    have hright : 0 ≤ (remainder n) ^ q := pow_nonneg (hremainder n) _
    linarith
  unfold escapingDisplayedAtlasComplexityTerm
  calc
    escapingReferenceTubeBudget n = escapingReferenceTubeBudget n * 1 := (mul_one _).symm
    _ ≤ escapingReferenceTubeBudget n * overlap n :=
      mul_le_mul_of_nonneg_left (hoverlap n) hweight
    _ ≤ escapingReferenceTubeBudget n * overlap n *
        (1 + (radius n)⁻¹ ^ q + (remainder n) ^ q) :=
      by
        simpa using (mul_le_mul_of_nonneg_left hfactor
          (mul_nonneg hweight (le_trans zero_le_one (hoverlap n))))

/-- The smooth escaping posterior cannot satisfy the fixed-atlas `G_q`
summability condition from the P1 target, for any exponent `q`.  This is the
missing displayed-condition obstruction: it refers to the actual Gaussian
prior and exact root slopes, not merely to a hand-designed tube budget. -/
theorem not_summable_escapingDisplayedAtlasComplexityTerm
    (q : ℕ) (radius remainder overlap : ℕ → ℝ)
    (hradius : ∀ n, 0 < radius n)
    (hremainder : ∀ n, 0 ≤ remainder n)
    (hoverlap : ∀ n, 1 ≤ overlap n) :
    ¬ Summable (escapingDisplayedAtlasComplexityTerm q radius remainder overlap) := by
  intro hsummable
  apply escapingReferenceTubeBudget_not_summable
  exact hsummable.of_nonneg_of_le escapingReferenceTubeBudget_nonneg
    (escapingReferenceTubeBudget_le_displayedAtlasComplexityTerm
      q radius remainder overlap hradius hremainder hoverlap)

/-- A factorwise geometry cannot evade the escaping obstruction merely by
renaming the physical branch factors.  The hypotheses deliberately express
an *optimistic* certificate: radius at most one, normal lower bound no larger
than the exact derivative scale, tangential size at least the true Gaussian
atom, and overlap at least one.  If even such a certificate were summable, so
would be the known divergent physical branch-weight sequence. -/
theorem escapingReferenceTubeBudget_le_gaussianTubeBudget
    (geometry : GaussianTubeGeometry)
    (hradius : ∀ n : ℕ, geometry.normalRadius n ≤ 1)
    (hjacobian : ∀ n : ℕ, geometry.normalJacobianLower n ≤ integerBranchSlope n)
    (htangential : ∀ n : ℕ, standardGaussianDensity (n : ℝ) ≤ geometry.weightedTangentialSize n)
    (hoverlap : ∀ n : ℕ, 1 ≤ geometry.overlapMultiplicity n) (n : ℕ) :
    escapingReferenceTubeBudget n ≤ gaussianTubeBudget geometry n := by
  have hslope : 0 < integerBranchSlope n := integerBranchSlope_pos n
  have hden : 0 < geometry.normalRadius n * geometry.normalJacobianLower n :=
    mul_pos (geometry.normalRadius_pos n) (geometry.normalJacobianLower_pos n)
  have hden_le : geometry.normalRadius n * geometry.normalJacobianLower n ≤
      integerBranchSlope n := by
    calc
      geometry.normalRadius n * geometry.normalJacobianLower n ≤
          1 * geometry.normalJacobianLower n := by
        exact mul_le_mul_of_nonneg_right (hradius n)
          (geometry.normalJacobianLower_pos n).le
      _ ≤ 1 * integerBranchSlope n := by
        exact mul_le_mul_of_nonneg_left (hjacobian n) zero_le_one
      _ = integerBranchSlope n := one_mul _
  have hnum : standardGaussianDensity (n : ℝ) ≤
      geometry.overlapMultiplicity n * geometry.weightedTangentialSize n := by
    calc
      standardGaussianDensity (n : ℝ) ≤ 1 * geometry.weightedTangentialSize n := by
        simpa using htangential n
      _ ≤ geometry.overlapMultiplicity n * geometry.weightedTangentialSize n := by
        exact mul_le_mul_of_nonneg_right (hoverlap n)
          (geometry.weightedTangentialSize_nonneg n)
  unfold escapingReferenceTubeBudget gaussianTubeBudget
  calc
    standardGaussianDensity (n : ℝ) / integerBranchSlope n ≤
        (geometry.overlapMultiplicity n * geometry.weightedTangentialSize n) /
          integerBranchSlope n :=
      div_le_div_of_nonneg_right hnum hslope.le
    _ ≤ (geometry.overlapMultiplicity n * geometry.weightedTangentialSize n) /
          (geometry.normalRadius n * geometry.normalJacobianLower n) :=
      div_le_div_of_nonneg_left
        (mul_nonneg (geometry.overlapMultiplicity_nonneg n)
          (geometry.weightedTangentialSize_nonneg n)) hden hden_le

/-- Therefore no factorwise certificate satisfying those physical comparison
bounds can discharge the countable tail in the escaping example. -/
theorem not_summable_gaussianTubeBudget_of_escaping_comparison
    (geometry : GaussianTubeGeometry)
    (hradius : ∀ n : ℕ, geometry.normalRadius n ≤ 1)
    (hjacobian : ∀ n : ℕ, geometry.normalJacobianLower n ≤ integerBranchSlope n)
    (htangential : ∀ n : ℕ, standardGaussianDensity (n : ℝ) ≤ geometry.weightedTangentialSize n)
    (hoverlap : ∀ n : ℕ, 1 ≤ geometry.overlapMultiplicity n) :
    ¬ Summable (gaussianTubeBudget geometry) := by
  intro hsummable
  apply escapingReferenceTubeBudget_not_summable
  exact hsummable.of_nonneg_of_le escapingReferenceTubeBudget_nonneg
    (escapingReferenceTubeBudget_le_gaussianTubeBudget geometry
      hradius hjacobian htangential hoverlap)

end

end VPSP.P1EscapingTubeComplexity

#print axioms VPSP.P1EscapingTubeComplexity.escapingReferenceTubeBudget_not_summable
#print axioms VPSP.P1EscapingTubeComplexity.escapingDisplayedAtlasComplexityTerm_nonneg
#print axioms VPSP.P1EscapingTubeComplexity.escapingReferenceTubeBudget_le_displayedAtlasComplexityTerm
#print axioms VPSP.P1EscapingTubeComplexity.not_summable_escapingDisplayedAtlasComplexityTerm
#print axioms VPSP.P1EscapingTubeComplexity.escapingReferenceTubeBudget_le_gaussianTubeBudget
#print axioms VPSP.P1EscapingTubeComplexity.not_summable_gaussianTubeBudget_of_escaping_comparison
