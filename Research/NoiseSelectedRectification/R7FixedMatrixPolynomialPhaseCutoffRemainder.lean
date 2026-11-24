import Research.NoiseSelectedRectification.R7FixedBranchCutoffStability

/-!
# Actual scalar polynomial-phase cutoff remainder for a fixed R7 branch

For the fixed-matrix two-branch algebra, this module supplies one concrete
finite-dimensional cutoff calculation.  The normal coordinate is one real
coordinate and the (quadratic polynomial) phase density is
`exp (-b * u^2)`, with `b > 0`.  Cutting it off on `|u| ≤ N` changes its full
mass by the literal outside-cutoff integral.

The result proves that this actual remainder tends to zero and feeds the
existing two-branch cutoff-stability theorem.  It does **not** prove that a
general R7 nonlinear phase has this scalar density, nor a uniform-in-model
cutoff estimate, determinant factorization, or a total-variation theorem for
the manuscript's full small-noise law.
-/

namespace VPSP.R7FixedMatrixPolynomialPhaseCutoffRemainder

open MeasureTheory Filter Topology
open VPSP.R7FixedBranchCutoffStability
open VPSP.R7BranchFixedMatrixPolynomialPhaseLeanAtoms

noncomputable section

/-- The literal unnormalised tail outside the symmetric finite cutoff for the
one-dimensional quadratic polynomial phase `b * u²`. -/
def scalarQuadraticPhaseTail (b : ℝ) (N : ℕ) : ℝ :=
  ∫ u : ℝ in {u | (N : ℝ) < |u|}, Real.exp (-b * u ^ 2)

/-- The signed error made by replacing the full branch mass with the cutoff
mass: the cutoff has omitted precisely this positive tail. -/
def scalarQuadraticPhaseRemainder (b : ℝ) (N : ℕ) : ℝ :=
  -scalarQuadraticPhaseTail b N

/-- An actual positive quadratic phase has a vanishing symmetric-cutoff tail.
This is dominated convergence with the explicitly integrable Gaussian
`exp (-b*u²)`, not an abstract remainder hypothesis. -/
theorem tendsto_scalarQuadraticPhaseTail_zero {b : ℝ} (hb : 0 < b) :
    Tendsto (scalarQuadraticPhaseTail b) atTop (𝓝 0) := by
  let f : ℝ → ℝ := fun u => Real.exp (-b * u ^ 2)
  have hf : Integrable f := by
    simpa [f] using (integrable_exp_neg_mul_sq hb)
  have hmeas : ∀ N : ℕ, MeasurableSet {u : ℝ | (N : ℝ) < |u|} := by
    intro N
    exact measurableSet_lt
      (measurable_const : Measurable (fun _ : ℝ => (N : ℝ))) measurable_id.abs
  have hFmeas : ∀ N : ℕ, AEStronglyMeasurable
      (({u : ℝ | (N : ℝ) < |u|}).indicator f) := by
    intro N
    exact hf.aestronglyMeasurable.indicator (hmeas N)
  have hbound : ∀ N : ℕ, ∀ᵐ u : ℝ,
      ‖(({u : ℝ | (N : ℝ) < |u|}).indicator f) u‖ ≤ f u := by
    intro N
    filter_upwards with u
    by_cases hu : (N : ℝ) < |u|
    · rw [Set.indicator_of_mem
        (show u ∈ {v : ℝ | (N : ℝ) < |v|} from hu) f]
      exact le_of_eq (abs_of_nonneg (Real.exp_nonneg _))
    · rw [Set.indicator_of_notMem
        (show u ∉ {v : ℝ | (N : ℝ) < |v|} from hu) f]
      dsimp [f]
      simpa using (Real.exp_nonneg (- (b * u ^ 2)))
  have hlim : ∀ᵐ u : ℝ, Tendsto
      (fun N : ℕ => (({u : ℝ | (N : ℝ) < |u|}).indicator f) u)
      atTop (𝓝 0) := by
    filter_upwards with u
    have hcutoff : ∀ᶠ N : ℕ in atTop, |u| ≤ (N : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |u|)
    apply Filter.EventuallyEq.tendsto
    filter_upwards [hcutoff] with N hN
    rw [Set.indicator_of_notMem
      (show u ∉ {v : ℝ | (N : ℝ) < |v|} from not_lt.mpr hN) f]
  have hconv := tendsto_integral_filter_of_dominated_convergence
    (fun u : ℝ => f u) (Filter.Eventually.of_forall hFmeas)
    (Filter.Eventually.of_forall hbound) hf hlim
  change Tendsto (fun N => scalarQuadraticPhaseTail b N) atTop (𝓝 0)
  simpa only [scalarQuadraticPhaseTail, f, integral_indicator (hmeas _),
    integral_zero] using hconv

/-- The literal signed cutoff error tends to zero. -/
theorem tendsto_scalarQuadraticPhaseRemainder_zero {b : ℝ} (hb : 0 < b) :
    Tendsto (scalarQuadraticPhaseRemainder b) atTop (𝓝 0) := by
  change Tendsto (fun N => -scalarQuadraticPhaseTail b N) atTop (𝓝 0)
  simpa only [neg_zero] using (tendsto_scalarQuadraticPhaseTail_zero hb).neg

/-- Concrete fixed-branch consequence: if the two fixed matrix branch weights
are positive and their scalar quadratic normal phases have positive
coefficients, their actual symmetric cutoffs converge to the exact normalized
positive sign mass. -/
theorem tendsto_cutoffPositiveSignMass_scalarQuadraticPhase
    {aPlus aMinus bPlus bMinus : ℝ}
    (haPlus : 0 < aPlus) (haMinus : 0 < aMinus)
    (hbPlus : 0 < bPlus) (hbMinus : 0 < bMinus) :
    Tendsto
      (fun N : ℕ => cutoffPositiveSignMass aPlus aMinus
        (scalarQuadraticPhaseRemainder bPlus N)
        (scalarQuadraticPhaseRemainder bMinus N))
      atTop (𝓝 (positiveSignMass aPlus aMinus)) := by
  exact tendsto_cutoffPositiveSignMass_of_tendsto_remainders_zero
    haPlus haMinus _ _
    (tendsto_scalarQuadraticPhaseRemainder_zero hbPlus)
    (tendsto_scalarQuadraticPhaseRemainder_zero hbMinus)

end

end VPSP.R7FixedMatrixPolynomialPhaseCutoffRemainder

#print axioms VPSP.R7FixedMatrixPolynomialPhaseCutoffRemainder.tendsto_scalarQuadraticPhaseTail_zero
#print axioms VPSP.R7FixedMatrixPolynomialPhaseCutoffRemainder.tendsto_scalarQuadraticPhaseRemainder_zero
#print axioms VPSP.R7FixedMatrixPolynomialPhaseCutoffRemainder.tendsto_cutoffPositiveSignMass_scalarQuadraticPhase
