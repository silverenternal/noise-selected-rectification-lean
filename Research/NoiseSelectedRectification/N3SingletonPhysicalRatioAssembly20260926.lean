import Research.NoiseSelectedRectification.N3SingleCellRatioCaller20260926
import Research.NoiseSelectedRectification.N3FiniteHeadBLAssembly20260926

/-!
# N3 singleton physical observable assembly

A genuinely finite allocation special case: if all cells except one are
empty on an eventual positive-noise neighborhood, the literal posterior
observable has a two-term numerator/denominator decomposition.  The theorem
keeps the cell and cemetery limits explicit; it does not infer their limits.
-/
namespace VPSP.N3SingletonPhysicalRatioAssembly20260926

open Set MeasureTheory Filter Topology
open VPSP.P1StratifiedActualPosteriorLaw
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.N3SingleCellRatioCaller20260926
open VPSP.N3FiniteHeadBLAssembly20260926

noncomputable section

variable {Source X : Type*} [MeasurableSpace Source]
  {baseMeasure : Measure Source}
  [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]

private def cellMass (allocation : PhysicalTubeAllocation Source)
    (kernel : NormalizedPosteriorKernel baseMeasure) (epsilon : ℝ) (i : ℕ) : ℝ :=
  ∫ x in allocation.cell epsilon i, kernel.density epsilon x ∂baseMeasure

private def cemeteryMass (allocation : PhysicalTubeAllocation Source)
    (kernel : NormalizedPosteriorKernel baseMeasure) (epsilon : ℝ) : ℝ :=
  ∫ x in allocation.cemetery epsilon, kernel.density epsilon x ∂baseMeasure

/-- Exact singleton finite-support ratio assembly for the literal physical
posterior.  The two numerator limits and two mass limits are caller inputs;
only the reassembly and quotient algebra are proved here. -/
theorem tendsto_singleton_pushed_observable_of_eventual_singleton_support
    (allocation : PhysicalTubeAllocation Source)
    (kernel : NormalizedPosteriorKernel baseMeasure)
    (transport : ℝ → Source → X)
    (htransport : ∀ epsilon, Measurable (transport epsilon))
    (test : X → ℝ) (htest : IsUnitBoundedLipschitz test)
    (n : ℕ)
    {cellNumLimit cellMassLimit cemeteryNumLimit cemeteryMassLimit : ℝ}
    (hsupport : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ),
      ∀ m : ℕ, m ≠ n → allocation.cell e m = (∅ : Set Source))
    (hcellNum : Tendsto
      (fun e => allocatedTubeNumerator allocation kernel transport test e n)
      (𝓝[>] (0 : ℝ)) (𝓝 cellNumLimit))
    (hcellMass : Tendsto
      (fun e => cellMass allocation kernel e n)
      (𝓝[>] (0 : ℝ)) (𝓝 cellMassLimit))
    (hcemNum : Tendsto
      (fun e => cemeteryTubeNumerator allocation kernel transport test e)
      (𝓝[>] (0 : ℝ)) (𝓝 cemeteryNumLimit))
    (hcemMass : Tendsto
      (fun e => cemeteryMass allocation kernel e)
      (𝓝[>] (0 : ℝ)) (𝓝 cemeteryMassLimit))
    (hden_ne : cellMassLimit + cemeteryMassLimit ≠ 0) :
    Tendsto
      (fun e =>
        (∫ z, test z ∂pushedPosteriorLaw kernel transport e))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((cellNumLimit + cemeteryNumLimit) /
        (cellMassLimit + cemeteryMassLimit))) := by
  have hnum : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ),
      fullTubeNumerator kernel transport test e =
        allocatedTubeNumerator allocation kernel transport test e n +
          cemeteryTubeNumerator allocation kernel transport test e := by
    filter_upwards [hsupport] with e he
    simpa using (fullTubeNumerator_eq_finset_allocated_add_cemetery
      allocation kernel transport htransport test htest e {n} (by
        intro m hm
        by_cases hmn : m = n
        · subst m; simp at hm
        · exact he m hmn))
  have hden : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ),
      kernel.evidence e = cellMass allocation kernel e n +
        cemeteryMass allocation kernel e := by
    filter_upwards [hsupport] with e he
    rw [kernel.evidence_eq_integral e]
    have hf := kernel.density_integrable e
    have hu := allocation.union_measurable e
    have hs := (integral_add_compl hu hf).symm
    rw [hs]
    have hi := integral_iUnion (allocation.cell_measurable e)
      (allocation.cell_pairwise_disjoint e) hf.integrableOn
    rw [hi]
    change (∑' i, cellMass allocation kernel e i) + _ = _
    have hsum : (∑' i, cellMass allocation kernel e i) =
        cellMass allocation kernel e n := by
      apply tsum_eq_single n
      intro i hi'
      unfold cellMass
      rw [he i (by intro h; subst i; exact hi' rfl)]
      simp
    rw [hsum]
    unfold cemeteryMass
    rw [allocation.cemetery_eq_compl_iUnion e]
  let cN : ℕ → ℝ → ℝ := fun i e => allocatedTubeNumerator allocation kernel transport test e i
  let cD : ℕ → ℝ → ℝ := fun i e => cellMass allocation kernel e i
  have hcellNum' : Tendsto (cN n) (𝓝[>] (0 : ℝ)) (𝓝 ((fun _ : ℕ => cellNumLimit) n)) := by simpa [cN] using hcellNum
  have hcellMass' : Tendsto (cD n) (𝓝[>] (0 : ℝ)) (𝓝 ((fun _ : ℕ => cellMassLimit) n)) := by simpa [cD] using hcellMass
  have hratio := tendsto_single_cell_ratio_of_cemetery_limits
    (fun e => fullTubeNumerator kernel transport test e)
    (fun e => kernel.evidence e)
    (fun e => cemeteryTubeNumerator allocation kernel transport test e)
    (fun e => cemeteryMass allocation kernel e)
    cN cD
    n (fun _ : ℕ => cellNumLimit) (fun _ : ℕ => cellMassLimit) cemeteryNumLimit cemeteryMassLimit
    hnum hden hcellNum' hcellMass' hcemNum hcemMass hden_ne
  apply hratio.congr'
  filter_upwards [Filter.Eventually.of_forall (fun e =>
      integral_test_pushedPosteriorLaw_eq_normalized_fullNumerator
        kernel transport htransport test htest e)] with e he
  exact he.symm

end
end VPSP.N3SingletonPhysicalRatioAssembly20260926
