import Research.NoiseSelectedRectification.N2SelectedCellCurvedImageFubini20260926

/-!
# Pointwise normal stability of the literal selected-cell indicator

The exact curved-image Fubini formula retains an indicator.  At every
zero-normal point outside the image frontier, this indicator is eventually
constant along each fixed rescaled normal ray.  A fixed-cell DCT would still
need a null-frontier theorem on the zero-normal trace and control of the live
inverse-COV multiplier; neither is asserted here.
-/

namespace VPSP.N3FixedCellIndicatorStability20260926

open Set Filter Topology

noncomputable section

variable {A T : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup T]

omit [NormedSpace ℝ A] in
/-- Membership of a continuous path is eventually fixed at every point away
from the frontier.  This applies equally to interior and exterior points. -/
theorem eventually_mem_iff_of_not_mem_frontier
    (C : Set (A × T)) {p : A × T} (hp : p ∉ frontier C)
    {l : Filter ℝ} {f : ℝ → A × T} (hf : Tendsto f l (𝓝 p)) :
    ∀ᶠ epsilon in l, (f epsilon ∈ C ↔ p ∈ C) := by
  by_cases hC : p ∈ C
  · have hi : p ∈ interior C := (mem_interior_iff_notMem_frontier hC).2 hp
    filter_upwards [hf.eventually (IsOpen.mem_nhds isOpen_interior hi)] with epsilon he
    exact iff_of_true (interior_subset he) hC
  · have hpc : p ∈ Cᶜ := hC
    have hfc : p ∉ frontier Cᶜ := by simpa only [frontier_compl] using hp
    have hi : p ∈ interior Cᶜ := (mem_interior_iff_notMem_frontier hpc).2 hfc
    filter_upwards [hf.eventually (IsOpen.mem_nhds isOpen_interior hi)] with epsilon he
    exact iff_of_false (fun h => (interior_subset he) h) hC

/-- A fixed normal ray through a zero-section point has stable membership
in any product-coordinate cell when the zero point avoids its frontier. -/
theorem eventually_normalRay_mem_iff_zero_mem
    (C : Set (A × T)) (a0 : A) (t : T) (u : A)
    (hfrontier : (a0, t) ∉ frontier C) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ((a0 + epsilon • u, t) ∈ C ↔ (a0, t) ∈ C) := by
  have hid : Tendsto (fun epsilon : ℝ => epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hpath : Tendsto (fun epsilon : ℝ => (a0 + epsilon • u, t))
      (𝓝[>] (0 : ℝ)) (𝓝 (a0, t)) := by
    simpa only [zero_smul, add_zero] using
      (tendsto_const_nhds.add (hid.smul_const u)).prodMk_nhds
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 t))
  exact eventually_mem_iff_of_not_mem_frontier C hfrontier hpath

end

open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.N2SelectedCellGapGeometry20260926

/-- Specialization to the *actual* curved image of a promoted selected cell.
The only remaining premise is that the chosen zero-section point is outside
that image's frontier.  This is a pointwise assertion, not a claim that the
exceptional tangent set is null. -/
theorem actual_selectedCell_normalRay_membership_stable
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    let L := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)
    let C := L '' selectedCellChartImage data hclean howner hnonescape hne n
    let a0 := derivativeRangeProjection (fderiv ℝ data.forward x) data.target
    ∀ (u : (fderiv ℝ data.forward x).toLinearMap.range)
      (t : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker),
      (a0, t) ∉ frontier C →
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        ((a0 + epsilon • u, t) ∈ C ↔ (a0, t) ∈ C) := by
  dsimp only
  intro u t hfrontier
  exact eventually_normalRay_mem_iff_zero_mem _ _ _ _ hfrontier

/-- At a boundary point the trace can be empty while every positive-noise
normal ray enters the cell.  Thus a zero-section area identity alone cannot
justify replacing the rescaled finite-noise indicator by its zero trace. -/
theorem positive_halfspace_boundary_ray_differs_from_zero_trace
    (t : ℝ) (u : ℝ) (hu : 0 < u) :
    (0, t) ∉ ({p : ℝ × ℝ | 0 < p.1} : Set (ℝ × ℝ)) ∧
      ∀ epsilon : ℝ, 0 < epsilon →
        (epsilon * u, t) ∈ ({p : ℝ × ℝ | 0 < p.1} : Set (ℝ × ℝ)) := by
  constructor
  · simp
  · intro epsilon hepsilon
    exact mul_pos hepsilon hu

end VPSP.N3FixedCellIndicatorStability20260926

#print axioms VPSP.N3FixedCellIndicatorStability20260926.eventually_mem_iff_of_not_mem_frontier
#print axioms VPSP.N3FixedCellIndicatorStability20260926.eventually_normalRay_mem_iff_zero_mem
#print axioms VPSP.N3FixedCellIndicatorStability20260926.actual_selectedCell_normalRay_membership_stable
#print axioms VPSP.N3FixedCellIndicatorStability20260926.positive_halfspace_boundary_ray_differs_from_zero_trace
