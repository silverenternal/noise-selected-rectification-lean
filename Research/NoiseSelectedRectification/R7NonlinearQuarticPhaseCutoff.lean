import Research.NoiseSelectedRectification.R7FixedBranchCutoffStability
import Research.NoiseSelectedRectification.R7BranchFixedMatrixPolynomialPhaseLeanAtoms

/-!
# A nonlinear quartic normal-phase cutoff atom for R7

This file treats the literal one-dimensional nonlinear phase
`b * u^2 + c * u^4`, with `b > 0` and `0 ≤ c`.  Its hard cutoff remainder is
shown to vanish.  Thus two fixed branches carrying (possibly different)
quartic corrections have their cutoff sign mass converge to the normalized
full nonlinear phase masses.

This is a finite-dimensional local normal-coordinate result only.  It does
not identify a manuscript phase with this polynomial, give a uniform family
bound, or prove global/small-noise total-variation convergence.
-/

namespace VPSP.R7NonlinearQuarticPhaseCutoff

open MeasureTheory Filter Topology
open VPSP.R7FixedBranchCutoffStability
open VPSP.R7BranchFixedMatrixPolynomialPhaseLeanAtoms

noncomputable section

/-- Nonlinear quartic phase density with a strictly coercive quadratic part. -/
def quarticPhaseDensity (b c u : ℝ) : ℝ :=
  Real.exp (-(b * u ^ 2 + c * u ^ 4))

/-- The omitted mass outside the symmetric hard cutoff. -/
def quarticPhaseTail (b c : ℝ) (N : ℕ) : ℝ :=
  ∫ u : ℝ in {u | (N : ℝ) < |u|}, quarticPhaseDensity b c u

/-- The signed error made by using the cutoff mass. -/
def quarticPhaseRemainder (b c : ℝ) (N : ℕ) : ℝ := -quarticPhaseTail b c N

/-- A nonnegative quartic correction is dominated by its quadratic Gaussian
core, hence is integrable. -/
theorem integrable_quarticPhaseDensity {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) :
    Integrable (quarticPhaseDensity b c) := by
  let g : ℝ → ℝ := fun u => Real.exp (-b * u ^ 2)
  have hg : Integrable g := by
    simpa [g] using (integrable_exp_neg_mul_sq hb)
  apply hg.mono'
  · unfold quarticPhaseDensity
    exact (by fun_prop : Continuous (fun u : ℝ =>
      Real.exp (-(b * u ^ 2 + c * u ^ 4)))).aestronglyMeasurable
  filter_upwards with u
  have hpow : 0 ≤ u ^ 4 := by positivity
  have hle : -(b * u ^ 2 + c * u ^ 4) ≤ -b * u ^ 2 := by
    nlinarith
  unfold quarticPhaseDensity
  change |Real.exp (-(b * u ^ 2 + c * u ^ 4))| ≤ Real.exp (-b * u ^ 2)
  rw [abs_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.mpr hle

/-- The actual hard-cutoff tail of a coercive nonlinear quartic phase tends
to zero.  The proof is dominated convergence, with an explicit Gaussian
majorant. -/
theorem tendsto_quarticPhaseTail_zero {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) :
    Tendsto (quarticPhaseTail b c) atTop (𝓝 0) := by
  let f : ℝ → ℝ := quarticPhaseDensity b c
  have hf : Integrable f := by
    simpa [f] using integrable_quarticPhaseDensity hb hc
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
    · rw [Set.indicator_of_mem (show u ∈ {v : ℝ | (N : ℝ) < |v|} from hu) f]
      exact le_of_eq (abs_of_nonneg (Real.exp_nonneg _))
    · rw [Set.indicator_of_notMem
        (show u ∉ {v : ℝ | (N : ℝ) < |v|} from hu) f]
      dsimp [f, quarticPhaseDensity]
      convert Real.exp_nonneg (-(b * u ^ 2 + c * u ^ 4)) using 1 <;> ring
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
    f (Filter.Eventually.of_forall hFmeas)
    (Filter.Eventually.of_forall hbound) hf hlim
  change Tendsto (fun N => quarticPhaseTail b c N) atTop (𝓝 0)
  simpa only [quarticPhaseTail, f, integral_indicator (hmeas _), integral_zero] using hconv

theorem tendsto_quarticPhaseRemainder_zero {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) :
    Tendsto (quarticPhaseRemainder b c) atTop (𝓝 0) := by
  change Tendsto (fun N => -quarticPhaseTail b c N) atTop (𝓝 0)
  simpa only [neg_zero] using (tendsto_quarticPhaseTail_zero hb hc).neg

/-- Abstract cutoff algebra: when `aPlus` and `aMinus` are already the two
full branch masses, the supplied quartic tails give a convergent cutoff ratio.
This statement alone does **not** identify those masses with the integrals of
`quarticPhaseDensity`; use
`tendsto_actualQuarticPhasePositiveBranchCutoff` for that identification. -/
theorem tendsto_cutoffPositiveSignMass_quarticPhase
    {aPlus aMinus bPlus bMinus cPlus cMinus : ℝ}
    (haPlus : 0 < aPlus) (haMinus : 0 < aMinus)
    (hbPlus : 0 < bPlus) (hbMinus : 0 < bMinus)
    (hcPlus : 0 ≤ cPlus) (hcMinus : 0 ≤ cMinus) :
    Tendsto
      (fun N : ℕ => cutoffPositiveSignMass aPlus aMinus
        (quarticPhaseRemainder bPlus cPlus N)
        (quarticPhaseRemainder bMinus cMinus N))
      atTop (𝓝 (positiveSignMass aPlus aMinus)) := by
  exact tendsto_cutoffPositiveSignMass_of_tendsto_remainders_zero
    haPlus haMinus _ _
    (tendsto_quarticPhaseRemainder_zero hbPlus hcPlus)
    (tendsto_quarticPhaseRemainder_zero hbMinus hcMinus)

/-- A coercive quartic phase has strictly positive full Lebesgue mass. -/
theorem quarticPhaseMass_pos {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) :
    0 < ∫ u : ℝ, quarticPhaseDensity b c u := by
  have hint : Integrable (quarticPhaseDensity b c) :=
    integrable_quarticPhaseDensity hb hc
  have hnonneg : 0 ≤ quarticPhaseDensity b c := by
    intro u
    exact (Real.exp_pos _).le
  have hsupp : Function.support (quarticPhaseDensity b c) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro u
    rw [Function.mem_support]
    exact (Real.exp_pos _).ne'
  apply (integral_pos_iff_support_of_nonneg hnonneg hint).2
  rw [hsupp]
  exact isOpen_univ.measure_pos volume Set.univ_nonempty

/-- The algebraic full-minus-tail two-branch quartic ratio converges to the
normalized full nonlinear branch masses.  Here `aPlus` and `aMinus` are
prefactors, and both the limiting weights and their remainders carry the
corresponding phase integrals/tails. -/
theorem tendsto_actualQuarticPhasePositiveBranchCutoff
    {aPlus aMinus bPlus bMinus cPlus cMinus : ℝ}
    (haPlus : 0 < aPlus) (haMinus : 0 < aMinus)
    (hbPlus : 0 < bPlus) (hbMinus : 0 < bMinus)
    (hcPlus : 0 ≤ cPlus) (hcMinus : 0 ≤ cMinus) :
    Tendsto
      (fun N : ℕ => cutoffPositiveSignMass
        (aPlus * ∫ u : ℝ, quarticPhaseDensity bPlus cPlus u)
        (aMinus * ∫ u : ℝ, quarticPhaseDensity bMinus cMinus u)
        (aPlus * quarticPhaseRemainder bPlus cPlus N)
        (aMinus * quarticPhaseRemainder bMinus cMinus N))
      atTop
      (𝓝 (positiveSignMass
        (aPlus * ∫ u : ℝ, quarticPhaseDensity bPlus cPlus u)
        (aMinus * ∫ u : ℝ, quarticPhaseDensity bMinus cMinus u))) := by
  apply tendsto_cutoffPositiveSignMass_of_tendsto_remainders_zero
  · exact mul_pos haPlus (quarticPhaseMass_pos hbPlus hcPlus)
  · exact mul_pos haMinus (quarticPhaseMass_pos hbMinus hcMinus)
  · simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℕ => aPlus) atTop (𝓝 aPlus)).mul
      (tendsto_quarticPhaseRemainder_zero hbPlus hcPlus))
  · simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℕ => aMinus) atTop (𝓝 aMinus)).mul
      (tendsto_quarticPhaseRemainder_zero hbMinus hcMinus))

end
end VPSP.R7NonlinearQuarticPhaseCutoff

#print axioms VPSP.R7NonlinearQuarticPhaseCutoff.integrable_quarticPhaseDensity
#print axioms VPSP.R7NonlinearQuarticPhaseCutoff.tendsto_quarticPhaseTail_zero
#print axioms VPSP.R7NonlinearQuarticPhaseCutoff.tendsto_cutoffPositiveSignMass_quarticPhase
