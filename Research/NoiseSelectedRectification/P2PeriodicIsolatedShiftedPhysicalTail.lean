import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionGaussianTail
import Research.NoiseSelectedRectification.P2PeriodicIsolatedCountableCrossCellRedistribution

/-!
# Shifted actual physical tails for the periodic isolated family

For the explicit periodic isolated witness, the literal physical tubes have
an actual Gaussian posterior-density estimate with the derived branch
coefficient.  This module proves that the coefficients of the shifted literal
family are summable and vanish at infinity, then transfers that fact to the
actual physical density tail at its codimension-two scale.

The result is specific to the periodic isolated tubes and their real Gaussian
prior.  It neither supplies an arbitrary NSR-S cross-cell transport nor
identifies a general allocation with these translation boxes.
-/

namespace VPSP.P2PeriodicIsolatedShiftedPhysicalTail

open Filter MeasureTheory Set Topology
open scoped BigOperators
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P2PeriodicIsolatedCrossCellRedistribution
open VPSP.P2PeriodicIsolatedCountableCrossCellRedistribution

noncomputable section

/-- The literal Gaussian branch charge for a shifted isolated tube, including
its actual prior-envelope constant. -/
def periodicIsolatedShiftedBaseCharge (N i : ℕ) : ℝ :=
  Real.exp (1 / 32 : ℝ) * periodicIsolatedGaussianBudget (i + N)

/-- The real literal Gaussian charges of every shifted physical family are
summable. -/
theorem summable_periodicIsolatedShiftedBaseCharge (N : ℕ) :
    Summable (periodicIsolatedShiftedBaseCharge N) := by
  unfold periodicIsolatedShiftedBaseCharge
  exact (summable_nat_add_iff N).2 summable_periodicIsolatedGaussianBudget |>.mul_left _

/-- The real total literal Gaussian charge outside a moving finite head tends
to zero. -/
theorem tendsto_tsum_periodicIsolatedShiftedBaseCharge_zero :
    Tendsto (fun N : ℕ => ∑' i : ℕ, periodicIsolatedShiftedBaseCharge N i)
      atTop (𝓝 0) := by
  have htail : Tendsto (fun N : ℕ => ∑' i : ℕ,
      periodicIsolatedGaussianBudget (i + N)) atTop (𝓝 0) := by
    have hpartial : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N,
        periodicIsolatedGaussianBudget i) atTop
        (𝓝 (∑' i : ℕ, periodicIsolatedGaussianBudget i)) :=
      summable_periodicIsolatedGaussianBudget.hasSum.tendsto_sum_nat
    have hconstant : Tendsto (fun _ : ℕ =>
        ∑' i : ℕ, periodicIsolatedGaussianBudget i) atTop
        (𝓝 (∑' i : ℕ, periodicIsolatedGaussianBudget i)) := tendsto_const_nhds
    have hdifference : Tendsto (fun N : ℕ =>
        (∑' i : ℕ, periodicIsolatedGaussianBudget i) -
          ∑ i ∈ Finset.range N, periodicIsolatedGaussianBudget i) atTop (𝓝 0) := by
      simpa using hconstant.sub hpartial
    apply hdifference.congr'
    filter_upwards with N
    linarith [summable_periodicIsolatedGaussianBudget.sum_add_tsum_nat_add N]
  have hcharge_eq : ∀ N : ℕ, (∑' i : ℕ, periodicIsolatedShiftedBaseCharge N i) =
      Real.exp (1 / 32 : ℝ) * ∑' i : ℕ, periodicIsolatedGaussianBudget (i + N) := by
    intro N
    exact ((summable_nat_add_iff N).2 summable_periodicIsolatedGaussianBudget).tsum_mul_left _
  have hmul : Tendsto (fun N : ℕ => Real.exp (1 / 32 : ℝ) *
      ∑' i : ℕ, periodicIsolatedGaussianBudget (i + N)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul htail)
  apply hmul.congr'
  filter_upwards with N
  exact (hcharge_eq N).symm

/-- The shifted literal isolated tubes stay pairwise disjoint. -/
theorem periodicIsolatedShiftedTube_pairwise_disjoint (N : ℕ) :
    Pairwise (Function.onFun Disjoint (fun i : ℕ =>
      periodicIsolatedTube (periodicIsolatedIndex (i + N)))) := by
  intro i j hij
  apply periodicIsolatedTube_pairwise_disjoint
  intro h
  exact hij (Nat.add_right_cancel h)

/-- The actual unnormalised posterior density on a shifted literal family is
controlled by the shifted real Gaussian base charges at exact
`epsilon^2` scale. -/
theorem periodicPosteriorDensity_iUnion_shifted_isolatedTubes_mass_le
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (N : ℕ) :
    ∫ x in (⋃ i : ℕ, periodicIsolatedTube (periodicIsolatedIndex (i + N))),
      periodicPosteriorDensity epsilon x ∂volume ≤
      (∑' i : ℕ, periodicIsolatedShiftedBaseCharge N i) *
        (4 * Real.pi * epsilon ^ 2) := by
  have hbudget : Summable (fun i : ℕ =>
      periodicIsolatedShiftedBaseCharge N i * (4 * Real.pi * epsilon ^ 2)) :=
    (summable_periodicIsolatedShiftedBaseCharge N).mul_right _
  have hmass : Summable (fun i : ℕ =>
      ∫ x in periodicIsolatedTube (periodicIsolatedIndex (i + N)),
        periodicPosteriorDensity epsilon x ∂volume) :=
    hbudget.of_nonneg_of_le
      (fun i => integral_nonneg fun x => periodicPosteriorDensity_nonneg epsilon x)
      (fun i => by
        simpa [periodicIsolatedShiftedBaseCharge] using
          periodicPosteriorDensity_isolatedTube_mass_le hepsilon (i + N))
  rw [integral_iUnion
    (fun i => measurableSet_periodicIsolatedTube (periodicIsolatedIndex (i + N)))
    (periodicIsolatedShiftedTube_pairwise_disjoint N)
    (integrable_periodicPosteriorDensity epsilon).integrableOn]
  calc
    ∑' i : ℕ, ∫ x in periodicIsolatedTube (periodicIsolatedIndex (i + N)),
        periodicPosteriorDensity epsilon x ∂volume ≤
        ∑' i : ℕ, periodicIsolatedShiftedBaseCharge N i *
          (4 * Real.pi * epsilon ^ 2) :=
      hmass.tsum_le_tsum
        (fun i => by
          simpa [periodicIsolatedShiftedBaseCharge] using
            periodicPosteriorDensity_isolatedTube_mass_le hepsilon (i + N))
        hbudget
    _ = (∑' i : ℕ, periodicIsolatedShiftedBaseCharge N i) *
        (4 * Real.pi * epsilon ^ 2) :=
      (summable_periodicIsolatedShiftedBaseCharge N).tsum_mul_right _

/-- At each fixed positive noise level, the actual literal physical tail
outside a moving finite head vanishes.  This is an ambient posterior-density
statement for the explicit periodic family. -/
theorem tendsto_periodicPosteriorDensity_iUnion_shifted_isolatedTubes_mass_zero
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Tendsto (fun N : ℕ =>
      ∫ x in (⋃ i : ℕ, periodicIsolatedTube (periodicIsolatedIndex (i + N))),
        periodicPosteriorDensity epsilon x ∂volume) atTop (𝓝 0) := by
  have hnonneg : ∀ N : ℕ, 0 ≤ ∫ x in
      (⋃ i : ℕ, periodicIsolatedTube (periodicIsolatedIndex (i + N))),
        periodicPosteriorDensity epsilon x ∂volume :=
    fun N => integral_nonneg fun x => periodicPosteriorDensity_nonneg epsilon x
  have hupper : ∀ N : ℕ, ∫ x in
      (⋃ i : ℕ, periodicIsolatedTube (periodicIsolatedIndex (i + N))),
        periodicPosteriorDensity epsilon x ∂volume ≤
      (∑' i : ℕ, periodicIsolatedShiftedBaseCharge N i) *
        (4 * Real.pi * epsilon ^ 2) :=
    fun N => periodicPosteriorDensity_iUnion_shifted_isolatedTubes_mass_le hepsilon N
  have hlim : Tendsto (fun N : ℕ =>
      (∑' i : ℕ, periodicIsolatedShiftedBaseCharge N i) *
        (4 * Real.pi * epsilon ^ 2)) atTop (𝓝 0) := by
    have h := tendsto_tsum_periodicIsolatedShiftedBaseCharge_zero.const_mul
      (4 * Real.pi * epsilon ^ 2)
    have hzero : Tendsto (fun N : ℕ =>
        (4 * Real.pi * epsilon ^ 2) *
          ∑' i : ℕ, periodicIsolatedShiftedBaseCharge N i) atTop (𝓝 0) := by
      simpa using h
    apply hzero.congr'
    filter_upwards with N
    ring
  exact squeeze_zero' (Filter.Eventually.of_forall hnonneg)
    (Filter.Eventually.of_forall hupper) hlim

/-- At fixed positive noise, normalization preserves vanishing of the literal
shifted physical tail.  This is the actual normalized posterior of the
periodic witness. -/
theorem tendsto_periodicPosteriorWeight_iUnion_shifted_isolatedTubes_mass_zero
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Tendsto (fun N : ℕ =>
      ∫ x in (⋃ i : ℕ, periodicIsolatedTube (periodicIsolatedIndex (i + N))),
        periodicPosteriorWeight epsilon x ∂volume) atTop (𝓝 0) := by
  have hdensity :=
    tendsto_periodicPosteriorDensity_iUnion_shifted_isolatedTubes_mass_zero hepsilon
  have hdiv : Tendsto (fun N : ℕ =>
      (∫ x in (⋃ i : ℕ, periodicIsolatedTube (periodicIsolatedIndex (i + N))),
        periodicPosteriorDensity epsilon x ∂volume) / periodicEvidence epsilon)
      atTop (𝓝 0) := by
    simpa using hdensity.div_const (periodicEvidence epsilon)
  apply hdiv.congr'
  filter_upwards with N
  unfold periodicPosteriorWeight
  rw [integral_div]

end
end VPSP.P2PeriodicIsolatedShiftedPhysicalTail

#print axioms VPSP.P2PeriodicIsolatedShiftedPhysicalTail.summable_periodicIsolatedShiftedBaseCharge
#print axioms VPSP.P2PeriodicIsolatedShiftedPhysicalTail.tendsto_tsum_periodicIsolatedShiftedBaseCharge_zero
#print axioms VPSP.P2PeriodicIsolatedShiftedPhysicalTail.periodicPosteriorDensity_iUnion_shifted_isolatedTubes_mass_le
#print axioms VPSP.P2PeriodicIsolatedShiftedPhysicalTail.tendsto_periodicPosteriorDensity_iUnion_shifted_isolatedTubes_mass_zero
#print axioms VPSP.P2PeriodicIsolatedShiftedPhysicalTail.tendsto_periodicPosteriorWeight_iUnion_shifted_isolatedTubes_mass_zero
