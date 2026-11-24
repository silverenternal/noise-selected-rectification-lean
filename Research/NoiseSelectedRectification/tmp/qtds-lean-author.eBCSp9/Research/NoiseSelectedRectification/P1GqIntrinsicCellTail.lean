import Research.NoiseSelectedRectification.P1CountablePosteriorLaw

/-!
# Countable tails derived from one integrable geometric `G_q` field

The P1 theorem must not accept a branchwise `Summable` envelope as a second
hypothesis.  This file formalizes the measure-theoretic step that is often
left implicit: once the displayed nonnegative geometric field is integrable,
the masses of *literal disjoint allocated cells* are summable and their
`N`-tails vanish.  The cell masses are set integrals of that one field, not
free data.

This is deliberately not a normal-bundle or coarea theorem.  A nonlinear
clean-fibre construction must still supply the field and the allocated cells;
local normal COV must still prove that its likelihood contribution is bounded
by these derived masses.  No such missing geometric fact is encoded here.
-/

namespace VPSP.P1GqIntrinsicCellTail

open Filter Topology MeasureTheory Set
open scoped BigOperators
open VPSP.CountableStratifiedGaussianPosteriorSelection
open VPSP.P1CountablePosteriorLaw

noncomputable section

variable {X : Type*} [MeasurableSpace X]

/-- The actual geometric mass of an allocated cell: it is a restriction of
one integrable `G_q` field, rather than a branchwise majorant parameter. -/
def intrinsicGqCellMass (mu : Measure X) (gq : X → ℝ) (cell : ℕ → Set X) (i : ℕ) : ℝ :=
  ∫ x in cell i, gq x ∂mu

/-- Countable additivity for an allocated atlas.  This gives the exact
geometric total and is the formal replacement for asserting `Summable M`. -/
theorem hasSum_intrinsicGqCellMass
    (mu : Measure X) (gq : X → ℝ) (cell : ℕ → Set X)
    (hcell_measurable : ∀ i, MeasurableSet (cell i))
    (hcell_disjoint : Pairwise (Function.onFun Disjoint cell))
    (hgq_integrable : Integrable gq mu) :
    HasSum (intrinsicGqCellMass mu gq cell)
      (∫ x in ⋃ i, cell i, gq x ∂mu) := by
  change HasSum (fun i : ℕ => ∫ x in cell i, gq x ∂mu)
    (∫ x in ⋃ i, cell i, gq x ∂mu)
  exact hasSum_integral_iUnion hcell_measurable hcell_disjoint hgq_integrable.integrableOn

/-- The derived cell sequence is summable; no `Summable` hypothesis appears
in the statement. -/
theorem summable_intrinsicGqCellMass
    (mu : Measure X) (gq : X → ℝ) (cell : ℕ → Set X)
    (hcell_measurable : ∀ i, MeasurableSet (cell i))
    (hcell_disjoint : Pairwise (Function.onFun Disjoint cell))
    (hgq_integrable : Integrable gq mu) :
    Summable (intrinsicGqCellMass mu gq cell) :=
  (hasSum_intrinsicGqCellMass mu gq cell hcell_measurable hcell_disjoint hgq_integrable).summable

/-- Nonnegativity is inherited from the one field under restriction, so later
likelihood estimates can use these masses without a signed-tail shortcut. -/
theorem intrinsicGqCellMass_nonneg
    (mu : Measure X) (gq : X → ℝ) (cell : ℕ → Set X) (i : ℕ)
    (hgq_nonneg : ∀ᵐ x ∂mu, 0 ≤ gq x) :
    0 ≤ intrinsicGqCellMass mu gq cell i := by
  unfold intrinsicGqCellMass
  exact integral_nonneg_of_ae (ae_restrict_of_ae hgq_nonneg)

/-- The actual countable geometric tail vanishes.  This is the `N` part of
the required `N`-then-`epsilon` control and follows from the single field
integral, not from a separately named envelope sequence. -/
theorem tendsto_intrinsicGqCellMass_tail_zero
    (mu : Measure X) (gq : X → ℝ) (cell : ℕ → Set X)
    (hcell_measurable : ∀ i, MeasurableSet (cell i))
    (hcell_disjoint : Pairwise (Function.onFun Disjoint cell))
    (hgq_integrable : Integrable gq mu) :
    Tendsto (fun N : ℕ => ∑' i : ℕ, intrinsicGqCellMass mu gq cell (i + N))
      atTop (𝓝 0) := by
  let mass : ℕ → ℝ := intrinsicGqCellMass mu gq cell
  have hsum : Summable mass :=
    summable_intrinsicGqCellMass mu gq cell hcell_measurable hcell_disjoint hgq_integrable
  have htail_eq : ∀ N : ℕ, (∑' i : ℕ, mass (i + N)) =
      (∑' i : ℕ, mass i) - ∑ i ∈ Finset.range N, mass i := by
    intro N
    linarith [hsum.sum_add_tsum_nat_add N]
  have hlimit : Tendsto (fun N : ℕ =>
      (∑' i : ℕ, mass i) - ∑ i ∈ Finset.range N, mass i) atTop (𝓝 0) := by
    have hconstant : Tendsto (fun _N : ℕ => ∑' i : ℕ, mass i) atTop
        (𝓝 (∑' i : ℕ, mass i)) := tendsto_const_nhds
    have hpartial : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, mass i) atTop
        (𝓝 (∑' i : ℕ, mass i)) := hsum.tendsto_sum_tsum_nat
    simpa using hconstant.sub hpartial
  change Tendsto (fun N : ℕ => ∑' i : ℕ, mass (i + N)) atTop (𝓝 0)
  rw [show (fun N : ℕ => ∑' i : ℕ, mass (i + N)) = fun N : ℕ =>
      (∑' i : ℕ, mass i) - ∑ i ∈ Finset.range N, mass i by
        funext N
        exact htail_eq N]
  exact hlimit

/-- Epsilon form of the derived tail theorem.  Any uniform local likelihood
bound by a fixed multiple of these masses can use this conclusion directly;
the multiplier and bound themselves must come from the actual normal chart. -/
theorem intrinsicGqCellMass_tail_eventually_small
    (mu : Measure X) (gq : X → ℝ) (cell : ℕ → Set X)
    (hcell_measurable : ∀ i, MeasurableSet (cell i))
    (hcell_disjoint : Pairwise (Function.onFun Disjoint cell))
    (hgq_integrable : Integrable gq mu)
    {eta : ℝ} (heta : 0 < eta) :
    ∀ᶠ N : ℕ in atTop,
      |∑' i : ℕ, intrinsicGqCellMass mu gq cell (i + N)| < eta := by
  have htail := tendsto_intrinsicGqCellMass_tail_zero
    mu gq cell hcell_measurable hcell_disjoint hgq_integrable
  filter_upwards [Metric.tendsto_nhds.mp htail eta heta] with N hN
  simpa [Real.dist_eq] using hN

/-- The geometric-cell tail is uniformly small for every nonnegative family
whose actual local likelihood contributions obey one chart-derived constant
times the restricted `G_q` masses.  Crucially, the conclusion has no
branchwise summability premise: all summability is derived above from the
single integrable field. -/
theorem uniformTail_of_intrinsicGqCellMass_bound
    {Parameter : Type*}
    (mu : Measure X) (gq : X → ℝ) (cell : ℕ → Set X)
    (hcell_measurable : ∀ i, MeasurableSet (cell i))
    (hcell_disjoint : Pairwise (Function.onFun Disjoint cell))
    (hgq_integrable : Integrable gq mu)
    (hgq_nonneg : ∀ᵐ x ∂mu, 0 ≤ gq x)
    (contribution : Parameter → ℕ → ℝ) (constant : ℝ)
    (hconstant_nonneg : 0 ≤ constant)
    (hcontribution_nonneg : ∀ parameter i, 0 ≤ contribution parameter i)
    (hcontribution_le : ∀ parameter i,
      contribution parameter i ≤ constant * intrinsicGqCellMass mu gq cell i)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ parameter,
      ∑' i : ℕ, contribution parameter (i + N) < eta := by
  let mass : ℕ → ℝ := intrinsicGqCellMass mu gq cell
  have hmass : Summable mass :=
    summable_intrinsicGqCellMass mu gq cell hcell_measurable hcell_disjoint hgq_integrable
  have htail : Tendsto (fun N : ℕ => ∑' i : ℕ, mass (i + N)) atTop (𝓝 0) :=
    tendsto_intrinsicGqCellMass_tail_zero mu gq cell
      hcell_measurable hcell_disjoint hgq_integrable
  have hscaled_tail : Tendsto (fun N : ℕ =>
      constant * ∑' i : ℕ, mass (i + N)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul htail
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.mp hscaled_tail) eta heta)
  refine ⟨N, fun parameter => ?_⟩
  have hmass_tail : Summable (fun i : ℕ => mass (i + N)) :=
    (summable_nat_add_iff N).2 hmass
  have hscaled_mass_tail : Summable (fun i : ℕ => constant * mass (i + N)) :=
    hmass_tail.mul_left constant
  have hcontribution_tail : Summable (fun i : ℕ => contribution parameter (i + N)) :=
    hscaled_mass_tail.of_nonneg_of_le
      (fun i => hcontribution_nonneg parameter (i + N))
      (fun i => hcontribution_le parameter (i + N))
  have hmass_tail_nonneg : 0 ≤ ∑' i : ℕ, mass (i + N) :=
    tsum_nonneg fun i => intrinsicGqCellMass_nonneg mu gq cell (i + N) hgq_nonneg
  have hscaled_tail_nonneg : 0 ≤ constant * ∑' i : ℕ, mass (i + N) :=
    mul_nonneg hconstant_nonneg hmass_tail_nonneg
  calc
    ∑' i : ℕ, contribution parameter (i + N) ≤
        ∑' i : ℕ, constant * mass (i + N) :=
      hcontribution_tail.tsum_le_tsum
        (fun i => hcontribution_le parameter (i + N)) hscaled_mass_tail
    _ = constant * ∑' i : ℕ, mass (i + N) := by
      exact hmass_tail.tsum_mul_left constant
    _ < eta := by
      have hNzero : |constant * ∑' i : ℕ, mass (i + N)| < eta := by
        simpa only [dist_zero_right, Real.norm_eq_abs] using hN N le_rfl
      rwa [abs_of_nonneg hscaled_tail_nonneg] at hNzero

/-- Variable-codimension branch laws inherit total-variation convergence from
one integrable geometric field.  The `CountableStratifiedData` retains each
branch's normal codimension; `cell` must be the literal allocated atlas, and
the local bound must come from the actual normal chart.  Thus this wrapper
eliminates only the spurious *summable-majorant premise* of the law assembly;
it does not pretend to construct traces, incidence estimates, or COV. -/
theorem posteriorWeight_totalVariation_tendsto_zero_of_intrinsicGq
    {A : Type*} {l : Filter A} [NeBot l]
    (data : CountableStratifiedData ℕ)
    (contribution : A → ℕ → ℝ)
    (mu : Measure X) (gq : X → ℝ) (cell : ℕ → Set X)
    (hcell_measurable : ∀ i, MeasurableSet (cell i))
    (hcell_disjoint : Pairwise (Function.onFun Disjoint cell))
    (hgq_integrable : Integrable gq mu)
    (constant : ℝ)
    (hbranch : ∀ i, Tendsto (fun a => contribution a i) l
      (𝓝 (tanneryBranchLimit data i)))
    (hchart_domination : ∀ᶠ a in l, ∀ i,
      ‖contribution a i‖ ≤ constant * intrinsicGqCellMass mu gq cell i) :
    Tendsto
      (fun a => branchTotalVariation
        (posteriorWeight contribution a) (selectedWeight data)) l (𝓝 0) := by
  let majorant : ℕ → ℝ := fun i => constant * intrinsicGqCellMass mu gq cell i
  have hmajorant_summable : Summable majorant := by
    exact (summable_intrinsicGqCellMass mu gq cell
      hcell_measurable hcell_disjoint hgq_integrable).mul_left constant
  apply posteriorWeight_totalVariation_tendsto_zero_of_tannery
    data contribution majorant hmajorant_summable hbranch
  simpa [majorant] using hchart_domination

end

end VPSP.P1GqIntrinsicCellTail

namespace VPSP.P1GqIntrinsicCellTail

#print axioms hasSum_intrinsicGqCellMass
#print axioms summable_intrinsicGqCellMass
#print axioms tendsto_intrinsicGqCellMass_tail_zero
#print axioms intrinsicGqCellMass_tail_eventually_small
#print axioms uniformTail_of_intrinsicGqCellMass_bound
#print axioms posteriorWeight_totalVariation_tendsto_zero_of_intrinsicGq

end VPSP.P1GqIntrinsicCellTail
