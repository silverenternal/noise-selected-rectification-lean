import Research.NoiseSelectedRectification.N3CellComplementFiniteHead20260926

/-!
# N3 finite-head assembly bridge

This module records the exact finite-support specialization of the actual
countable allocation reassembly.  It is only a middleware theorem: the
support hypothesis is explicit and no cross-cell tail estimate is inferred.
-/
namespace VPSP.N3FiniteHeadBLAssembly20260926

open Set MeasureTheory
open Filter Topology
open VPSP.P1StratifiedActualPosteriorLaw
open VPSP.P1StratifiedTaggedPosteriorLaw

variable {Source X : Type*} [MeasurableSpace Source]
  {baseMeasure : Measure Source}
  [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]

 theorem fullTubeNumerator_eq_finset_allocated_add_cemetery
    (allocation : PhysicalTubeAllocation Source)
    (kernel : NormalizedPosteriorKernel baseMeasure)
    (transport : ℝ → Source → X)
    (htransport : ∀ epsilon, Measurable (transport epsilon))
    (test : X → ℝ) (htest : IsUnitBoundedLipschitz test)
    (epsilon : ℝ) (s : Finset ℕ)
    (hzero : ∀ i : ℕ, i ∉ s → allocation.cell epsilon i = (∅ : Set Source)) :
    fullTubeNumerator kernel transport test epsilon =
      (∑ i ∈ s, allocatedTubeNumerator allocation kernel transport test epsilon i) +
        cemeteryTubeNumerator allocation kernel transport test epsilon := by
  rw [fullTubeNumerator_eq_tsum_allocated_add_cemetery allocation kernel transport
    htransport test htest epsilon]
  have hvanish : ∀ i : ℕ, i ∉ s →
      allocatedTubeNumerator allocation kernel transport test epsilon i = 0 := by
    intro i hi
    simp [allocatedTubeNumerator, hzero i hi]
  rw [tsum_eq_sum hvanish]

theorem tendsto_cemetery_of_eventually_finset_reassembly
    {full cemetery : ℝ → ℝ} (cell : ℕ → ℝ → ℝ) (s : Finset ℕ)
    (hidentity : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      full epsilon = (∑ i ∈ s, cell i epsilon) + cemetery epsilon)
    {fullLimit : ℝ} (hfull : Tendsto full (𝓝[>] (0 : ℝ)) (𝓝 fullLimit))
    {cellLimit : ℕ → ℝ}
    (hcell : ∀ i, i ∈ s → Tendsto (cell i) (𝓝[>] (0 : ℝ)) (𝓝 (cellLimit i))) :
    Tendsto cemetery (𝓝[>] (0 : ℝ))
      (𝓝 (fullLimit - ∑ i ∈ s, cellLimit i)) := by
  have hsum : Tendsto (fun epsilon : ℝ => ∑ i ∈ s, cell i epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ i ∈ s, cellLimit i)) := by
    exact tendsto_finsetSum s (fun i hi => hcell i hi)
  have hdiff := hfull.sub hsum
  have hcem : Tendsto (fun epsilon : ℝ =>
      full epsilon - ∑ i ∈ s, cell i epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 (fullLimit - ∑ i ∈ s, cellLimit i)) := hdiff
  apply hcem.congr'
  filter_upwards [hidentity] with epsilon heq
  rw [heq]
  ring

end VPSP.N3FiniteHeadBLAssembly20260926

#print axioms VPSP.N3FiniteHeadBLAssembly20260926.fullTubeNumerator_eq_finset_allocated_add_cemetery
