import Research.NoiseSelectedRectification.P1GqIntrinsicCellTail

/-!
# Normalized posterior tails from physical exact reassembly and an intrinsic budget

This is a reusable analytic transport atom.  A literal countable physical
allocation is represented by measurable pairwise-disjoint cells.  A single
integrable nonnegative geometric field supplies their owner charges.  If the
unnormalized posterior mass on each cell is bounded by one fixed multiple of
that charge, then the shifted union has vanishing unnormalized mass.  A
pointwise normalization identity transfers this to the normalized posterior.

The theorem deliberately makes the only geometric bridge explicit: callers
must prove the local posterior-to-owner-charge bound (normally from a normal
Gaussian envelope) and identify their physical allocation with `cell` or its
union.  It does not assert that an ambient NSR-S rectangle is an actual
zero-slice image.
-/

namespace VPSP.P2NSRSNormalizedPosteriorTailTransport

open Filter MeasureTheory Set Topology
open scoped BigOperators
open VPSP.P1GqIntrinsicCellTail

noncomputable section

variable {X : Type*} [MeasurableSpace X]

/-- A shifted disjoint physical allocation remains pairwise disjoint. -/
theorem pairwiseDisjoint_shifted_cell {Y : Type*}
    (cell : ℕ → Set Y)
    (hcell_disjoint : Pairwise (Function.onFun Disjoint cell)) (N : ℕ) :
    Pairwise (Function.onFun Disjoint fun i : ℕ => cell (i + N)) := by
  intro i j hij
  apply hcell_disjoint
  intro h
  exact hij (Nat.add_right_cancel h)

/-- The unnormalized posterior mass on a shifted literal physical allocation
vanishes whenever a fixed Gaussian-envelope constant bounds each owned cell
by the restriction of one integrable geometric field. -/
theorem tendsto_density_iUnion_shifted_cell_mass_zero_of_intrinsicGq
    (mu : Measure X) (density gq : X → ℝ) (cell : ℕ → Set X)
    (hcell_measurable : ∀ i, MeasurableSet (cell i))
    (hcell_disjoint : Pairwise (Function.onFun Disjoint cell))
    (hdensity_integrable : Integrable density mu)
    (hdensity_nonneg : ∀ x, 0 ≤ density x)
    (hgq_integrable : Integrable gq mu)
    (constant : ℝ)
    (hcell_bound : ∀ i, ∫ x in cell i, density x ∂mu ≤
      constant * intrinsicGqCellMass mu gq cell i) :
    Tendsto (fun N : ℕ => ∫ x in (⋃ i : ℕ, cell (i + N)), density x ∂mu)
      atTop (𝓝 0) := by
  let mass : ℕ → ℝ := intrinsicGqCellMass mu gq cell
  have hmass : Summable mass :=
    summable_intrinsicGqCellMass mu gq cell hcell_measurable hcell_disjoint hgq_integrable
  have htail : Tendsto (fun N : ℕ => ∑' i : ℕ, mass (i + N)) atTop (𝓝 0) :=
    tendsto_intrinsicGqCellMass_tail_zero mu gq cell
      hcell_measurable hcell_disjoint hgq_integrable
  have hupper : ∀ N : ℕ, ∫ x in (⋃ i : ℕ, cell (i + N)), density x ∂mu ≤
      constant * ∑' i : ℕ, mass (i + N) := by
    intro N
    have hshift_sum : Summable (fun i : ℕ => ∫ x in cell (i + N), density x ∂mu) := by
      have hmajorant : Summable (fun i : ℕ => constant * mass (i + N)) :=
        ((summable_nat_add_iff N).2 hmass).mul_left constant
      exact hmajorant.of_nonneg_of_le
        (fun i => integral_nonneg fun x => hdensity_nonneg x)
        (fun i => hcell_bound (i + N))
    rw [integral_iUnion (fun i => hcell_measurable (i + N))
      (pairwiseDisjoint_shifted_cell cell hcell_disjoint N) hdensity_integrable.integrableOn]
    calc
      ∑' i : ℕ, ∫ x in cell (i + N), density x ∂mu ≤
          ∑' i : ℕ, constant * mass (i + N) :=
        hshift_sum.tsum_le_tsum (fun i => hcell_bound (i + N))
          (((summable_nat_add_iff N).2 hmass).mul_left constant)
      _ = constant * ∑' i : ℕ, mass (i + N) :=
        ((summable_nat_add_iff N).2 hmass).tsum_mul_left constant
  have hlim : Tendsto (fun N : ℕ => constant * ∑' i : ℕ, mass (i + N))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul htail
  apply squeeze_zero' ?_ (Filter.Eventually.of_forall hupper) hlim
  exact Filter.Eventually.of_forall fun N => integral_nonneg fun x => hdensity_nonneg x

/-- Pointwise positive normalization transports the preceding physical tail to
an actual normalized posterior tail.  The sole extra datum is the displayed
normalization identity, so no asymptotic lower bound is hidden in this step. -/
theorem tendsto_normalized_iUnion_shifted_cell_mass_zero_of_intrinsicGq
    (mu : Measure X) (density posterior gq : X → ℝ) (cell : ℕ → Set X)
    (hcell_measurable : ∀ i, MeasurableSet (cell i))
    (hcell_disjoint : Pairwise (Function.onFun Disjoint cell))
    (hdensity_integrable : Integrable density mu)
    (hdensity_nonneg : ∀ x, 0 ≤ density x)
    (hgq_integrable : Integrable gq mu)
    (constant : ℝ)
    (hcell_bound : ∀ i, ∫ x in cell i, density x ∂mu ≤
      constant * intrinsicGqCellMass mu gq cell i)
    (normalizer : ℝ) (hnormalized : ∀ x, posterior x = density x / normalizer) :
    Tendsto (fun N : ℕ => ∫ x in (⋃ i : ℕ, cell (i + N)), posterior x ∂mu)
      atTop (𝓝 0) := by
  have hdensity_tail := tendsto_density_iUnion_shifted_cell_mass_zero_of_intrinsicGq
    mu density gq cell hcell_measurable hcell_disjoint hdensity_integrable hdensity_nonneg
    hgq_integrable constant hcell_bound
  have hdiv : Tendsto (fun N : ℕ =>
      (∫ x in (⋃ i : ℕ, cell (i + N)), density x ∂mu) / normalizer) atTop (𝓝 0) := by
    simpa using hdensity_tail.div_const normalizer
  apply hdiv.congr'
  filter_upwards with N
  simp_rw [hnormalized]
  rw [integral_div]

/-- The previous theorem accepts a separately named physical tail once exact
physical-base reassembly identifies it with the shifted allocated union.  This
is the direct interface for NSR-S allocations: exact reassembly, the local
Gaussian-envelope bound, and the normalization identity are all explicit. -/
theorem tendsto_normalized_physicalTail_mass_zero_of_exact_reassembly
    (mu : Measure X) (density posterior gq : X → ℝ) (cell : ℕ → Set X)
    (physicalTail : ℕ → Set X)
    (hphysical_reassembly : ∀ N, physicalTail N = ⋃ i : ℕ, cell (i + N))
    (hcell_measurable : ∀ i, MeasurableSet (cell i))
    (hcell_disjoint : Pairwise (Function.onFun Disjoint cell))
    (hdensity_integrable : Integrable density mu)
    (hdensity_nonneg : ∀ x, 0 ≤ density x)
    (hgq_integrable : Integrable gq mu)
    (constant : ℝ)
    (hcell_bound : ∀ i, ∫ x in cell i, density x ∂mu ≤
      constant * intrinsicGqCellMass mu gq cell i)
    (normalizer : ℝ) (hnormalized : ∀ x, posterior x = density x / normalizer) :
    Tendsto (fun N : ℕ => ∫ x in physicalTail N, posterior x ∂mu) atTop (𝓝 0) := by
  have htail := tendsto_normalized_iUnion_shifted_cell_mass_zero_of_intrinsicGq
    mu density posterior gq cell hcell_measurable hcell_disjoint hdensity_integrable
    hdensity_nonneg hgq_integrable constant hcell_bound
    normalizer hnormalized
  apply htail.congr'
  filter_upwards with N
  rw [hphysical_reassembly N]

end
end VPSP.P2NSRSNormalizedPosteriorTailTransport

#print axioms VPSP.P2NSRSNormalizedPosteriorTailTransport.pairwiseDisjoint_shifted_cell
#print axioms VPSP.P2NSRSNormalizedPosteriorTailTransport.tendsto_density_iUnion_shifted_cell_mass_zero_of_intrinsicGq
#print axioms VPSP.P2NSRSNormalizedPosteriorTailTransport.tendsto_normalized_iUnion_shifted_cell_mass_zero_of_intrinsicGq
#print axioms VPSP.P2NSRSNormalizedPosteriorTailTransport.tendsto_normalized_physicalTail_mass_zero_of_exact_reassembly
