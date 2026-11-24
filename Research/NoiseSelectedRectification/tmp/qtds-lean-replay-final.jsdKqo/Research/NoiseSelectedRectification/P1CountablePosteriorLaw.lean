import Research.NoiseSelectedRectification.P1IntrinsicTubeBudget

/-!
# Countable posterior-law metric for P1

The previous selector formalization proves coordinatewise branch-weight limits
and Banach barycentres.  This module isolates the stronger countable-law
statement needed by P1: under one *derived* simultaneous tail bound, the
normalized branch laws converge in total variation, hence against every
bounded (in particular bounded-Lipschitz on the discrete branch space)
observable.  It is a law statement, not a posterior-mean substitute.

It does not claim that the tube certificate has been constructed for every
nonlinear map.  `P1IntrinsicTubeBudget` is the source of the kind of geometric
control that must eventually discharge `weight_domination` for the actual
normalized posterior.
-/

namespace VPSP.P1CountablePosteriorLaw

open Filter Topology
open scoped BigOperators
open VPSP.CountableStratifiedGaussianPosteriorSelection

noncomputable section

variable {A : Type*} {l : Filter A}

/-- The branchwise limit entering the countable Tannery selector. Keeping it
as a named function lets the law-level argument state exactly which
normalization is controlled. -/
def tanneryBranchLimit {ι : Type*} [Countable ι]
    (data : VPSP.CountableStratifiedGaussianPosteriorSelection.CountableStratifiedData ι)
    (i : ι) : ℝ :=
  if data.codimension i = data.minimumCodimension then data.coefficient i else 0

/-- Twice total variation for a countable signed branch law.  When both
arguments are probability masses it is exactly the usual `ℓ¹` distance. -/
def branchLawL1 {ι : Type*} [Countable ι] (weight limitWeight : ι → ℝ) : ℝ :=
  ∑' i, ‖weight i - limitWeight i‖

/-- Countable branch weights converge in `ℓ¹` if their coordinatewise limits
have one simultaneous summable domination.  This is the posterior-law upgrade
that branchwise convergence alone cannot provide. -/
theorem branchLawL1_tendsto_zero_of_dominated
    {ι : Type*} [Countable ι]
    (weight : A → ι → ℝ) (limitWeight majorant : ι → ℝ)
    (hsummable : Summable majorant)
    (weight_tendsto : ∀ i, Tendsto (fun a ↦ weight a i) l (𝓝 (limitWeight i)))
    (weight_domination : ∀ᶠ a in l, ∀ i,
      ‖weight a i - limitWeight i‖ ≤ majorant i) :
    Tendsto (fun a ↦ branchLawL1 (weight a) limitWeight) l (𝓝 0) := by
  have hpointwise : ∀ i, Tendsto
      (fun a ↦ ‖weight a i - limitWeight i‖) l (𝓝 (0 : ℝ)) := by
    intro i
    have hsub : Tendsto (fun a ↦ weight a i - limitWeight i) l (𝓝 (0 : ℝ)) := by
      simpa using (weight_tendsto i).sub
        (tendsto_const_nhds : Tendsto (fun _ : A ↦ limitWeight i) l
          (𝓝 (limitWeight i)))
    simpa using hsub.norm
  have htendsto := tendsto_tsum_of_dominated_convergence hsummable hpointwise
    (by
      filter_upwards [weight_domination] with a ha
      intro i
      simpa only [norm_norm] using ha i)
  simpa [branchLawL1] using htendsto

/-- The actual total-variation distance (for probability masses) inherits the
same convergence.  Defining it separately makes the factor `1/2` explicit. -/
def branchTotalVariation {ι : Type*} [Countable ι] (weight limitWeight : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * branchLawL1 weight limitWeight

theorem branchTotalVariation_tendsto_zero_of_dominated
    {ι : Type*} [Countable ι]
    (weight : A → ι → ℝ) (limitWeight majorant : ι → ℝ)
    (hsummable : Summable majorant)
    (weight_tendsto : ∀ i, Tendsto (fun a ↦ weight a i) l (𝓝 (limitWeight i)))
    (weight_domination : ∀ᶠ a in l, ∀ i,
      ‖weight a i - limitWeight i‖ ≤ majorant i) :
    Tendsto (fun a ↦ branchTotalVariation (weight a) limitWeight) l (𝓝 0) := by
  unfold branchTotalVariation
  simpa using tendsto_const_nhds.mul
    (branchLawL1_tendsto_zero_of_dominated weight limitWeight majorant
      hsummable weight_tendsto weight_domination)

/-- A Tannery majorant for unnormalized branch contributions also controls
the normalized posterior weights in total variation.  The proof exposes the
otherwise easy-to-miss denominator step: once the total converges to the
strictly positive leading coefficient, its eventual lower bound turns the
unnormalized summable envelope into a normalized one. -/
theorem posteriorWeight_domination_of_tannery
    {ι : Type*} [Countable ι] {l : Filter A} [NeBot l]
    (data : VPSP.CountableStratifiedGaussianPosteriorSelection.CountableStratifiedData ι)
    (contribution : A → ι → ℝ) (majorant : ι → ℝ)
    (hmajorant : Summable majorant)
    (hbranch : ∀ i, Tendsto (fun a => contribution a i) l
      (𝓝 (tanneryBranchLimit data i)))
    (hdom : ∀ᶠ a in l, ∀ i, ‖contribution a i‖ ≤ majorant i) :
    ∀ᶠ a in l, ∀ i,
      ‖VPSP.CountableStratifiedGaussianPosteriorSelection.posteriorWeight contribution a i -
        VPSP.CountableStratifiedGaussianPosteriorSelection.selectedWeight data i‖ ≤
        (3 / VPSP.CountableStratifiedGaussianPosteriorSelection.leadingCoefficient data) *
          majorant i := by
  have hL : 0 < leadingCoefficient data := leadingCoefficient_pos data
  have htotal : Tendsto (fun a => ∑' i, contribution a i) l (𝓝 (leadingCoefficient data)) := by
    simpa [leadingCoefficient, tanneryBranchLimit] using
      tendsto_tsum_of_dominated_convergence hmajorant hbranch hdom
  have hden : ∀ᶠ a in l, leadingCoefficient data / 2 < ∑' i, contribution a i :=
    (tendsto_order.mp htotal).1 _ (by linarith)
  have hlimit : ∀ i, ‖tanneryBranchLimit data i‖ ≤ majorant i := by
    intro i
    have hnorm := (hbranch i).norm
    have hclosed : IsClosed {z : ℝ | z ≤ majorant i} := isClosed_Iic
    apply hclosed.mem_of_tendsto hnorm
    filter_upwards [hdom] with a ha
    exact ha i
  filter_upwards [hdom, hden] with a ha hdena i
  have htotalpos : 0 < ∑' j, contribution a j := by linarith [hL]
  have hmaj : 0 ≤ majorant i := (norm_nonneg _).trans (ha i)
  have hweight : ‖posteriorWeight contribution a i‖ ≤
      (2 / leadingCoefficient data) * majorant i := by
    simp only [posteriorWeight, norm_div, Real.norm_eq_abs, abs_of_pos htotalpos]
    calc
      ‖contribution a i‖ / ∑' j, contribution a j ≤
          majorant i / ∑' j, contribution a j :=
        div_le_div_of_nonneg_right (ha i) htotalpos.le
      _ ≤ majorant i / (leadingCoefficient data / 2) :=
        div_le_div_of_nonneg_left hmaj (by positivity) hdena.le
      _ = (2 / leadingCoefficient data) * majorant i := by field_simp
  have hselected : selectedWeight data i =
      tanneryBranchLimit data i / leadingCoefficient data := by
    unfold selectedWeight tanneryBranchLimit
    split_ifs <;> simp
  have hselectedNorm : ‖selectedWeight data i‖ ≤
      (1 / leadingCoefficient data) * majorant i := by
    simp only [hselected, norm_div, Real.norm_eq_abs, abs_of_pos hL]
    calc
      ‖tanneryBranchLimit data i‖ / leadingCoefficient data ≤
          majorant i / leadingCoefficient data :=
        div_le_div_of_nonneg_right (hlimit i) hL.le
      _ = (1 / leadingCoefficient data) * majorant i := by ring
  calc
    ‖posteriorWeight contribution a i - selectedWeight data i‖ ≤
        ‖posteriorWeight contribution a i‖ + ‖selectedWeight data i‖ := norm_sub_le _ _
    _ ≤ (2 / leadingCoefficient data) * majorant i +
        (1 / leadingCoefficient data) * majorant i := add_le_add hweight hselectedNorm
    _ = (3 / leadingCoefficient data) * majorant i := by ring

/-- Law-level form of the Tannery selector: the normalized countable branch
posterior converges in total variation, not only coordinatewise. -/
theorem posteriorWeight_totalVariation_tendsto_zero_of_tannery
    {ι : Type*} [Countable ι] {l : Filter A} [NeBot l]
    (data : VPSP.CountableStratifiedGaussianPosteriorSelection.CountableStratifiedData ι)
    (contribution : A → ι → ℝ) (majorant : ι → ℝ)
    (hmajorant : Summable majorant)
    (hbranch : ∀ i, Tendsto (fun a => contribution a i) l
      (𝓝 (tanneryBranchLimit data i)))
    (hdom : ∀ᶠ a in l, ∀ i, ‖contribution a i‖ ≤ majorant i) :
    Tendsto
      (fun a => branchTotalVariation
        (VPSP.CountableStratifiedGaussianPosteriorSelection.posteriorWeight contribution a)
        (VPSP.CountableStratifiedGaussianPosteriorSelection.selectedWeight data)) l (𝓝 0) := by
  let normalizedMajorant : ι → ℝ := fun i =>
    (3 / leadingCoefficient data) * majorant i
  have hnormalizedSummable : Summable normalizedMajorant :=
    hmajorant.mul_left _
  apply branchTotalVariation_tendsto_zero_of_dominated
    (VPSP.CountableStratifiedGaussianPosteriorSelection.posteriorWeight contribution)
    (selectedWeight data) normalizedMajorant hnormalizedSummable
  · intro i
    exact posteriorWeight_tendsto_selectedWeight_of_tannery data contribution majorant
      hmajorant (by simpa [tanneryBranchLimit] using hbranch) hdom i
  · simpa [normalizedMajorant] using
      posteriorWeight_domination_of_tannery data contribution majorant hmajorant hbranch hdom

/-- Every bounded branch observable has convergent posterior expectations under
the same law-level domination.  On a discrete branch space this covers every
bounded-Lipschitz test function. -/
theorem boundedObservableDifference_tendsto_zero_of_dominated
    {ι : Type*} [Countable ι]
    (weight : A → ι → ℝ) (limitWeight majorant observable : ι → ℝ)
    (bound : ℝ)
    (observable_bound : ∀ i, ‖observable i‖ ≤ bound)
    (hsummable : Summable majorant)
    (weight_tendsto : ∀ i, Tendsto (fun a ↦ weight a i) l (𝓝 (limitWeight i)))
    (weight_domination : ∀ᶠ a in l, ∀ i,
      ‖weight a i - limitWeight i‖ ≤ majorant i) :
    Tendsto (fun a ↦ ∑' i, (weight a i - limitWeight i) * observable i) l (𝓝 0) := by
  have hpointwise : ∀ i, Tendsto
      (fun a ↦ (weight a i - limitWeight i) * observable i) l (𝓝 (0 : ℝ)) := by
    intro i
    have hsub : Tendsto (fun a ↦ weight a i - limitWeight i) l (𝓝 (0 : ℝ)) := by
      simpa using (weight_tendsto i).sub
        (tendsto_const_nhds : Tendsto (fun _ : A ↦ limitWeight i) l
          (𝓝 (limitWeight i)))
    simpa using hsub.mul
      (tendsto_const_nhds : Tendsto (fun _ : A ↦ observable i) l (𝓝 (observable i)))
  have hmajorant : Summable (fun i ↦ bound * majorant i) :=
    hsummable.mul_left bound
  have hdom : ∀ᶠ a in l, ∀ i,
      ‖(weight a i - limitWeight i) * observable i‖ ≤ bound * majorant i := by
    filter_upwards [weight_domination] with a ha
    intro i
    calc
      ‖(weight a i - limitWeight i) * observable i‖ =
          ‖weight a i - limitWeight i‖ * ‖observable i‖ := norm_mul _ _
      _ ≤ majorant i * bound :=
        mul_le_mul (ha i) (observable_bound i) (norm_nonneg _)
          ((norm_nonneg _).trans (ha i))
      _ = bound * majorant i := mul_comm _ _
  simpa using tendsto_tsum_of_dominated_convergence hmajorant hpointwise hdom

end

end VPSP.P1CountablePosteriorLaw

#print axioms VPSP.P1CountablePosteriorLaw.branchLawL1_tendsto_zero_of_dominated
#print axioms VPSP.P1CountablePosteriorLaw.branchTotalVariation_tendsto_zero_of_dominated
#print axioms VPSP.P1CountablePosteriorLaw.posteriorWeight_domination_of_tannery
#print axioms VPSP.P1CountablePosteriorLaw.posteriorWeight_totalVariation_tendsto_zero_of_tannery
#print axioms VPSP.P1CountablePosteriorLaw.boundedObservableDifference_tendsto_zero_of_dominated
