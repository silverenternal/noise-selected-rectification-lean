import Research.NoiseSelectedRectification.N2SelectedCellGapGeometry20260926
import Research.NoiseSelectedRectification.P2NSRSCompactAmbientResidualGap
import Research.NoiseSelectedRectification.P2NSRSCanonicalComplementSuppression

/-! A quantitative F-side occupancy statement for one actual selected cell.
The limiting trace is the zero fibre in the *closure* of the physical cell;
canonical disjointification does not identify it with the allocated zero cell.
-/

namespace VPSP.N2SelectedCellClosureTraceOccupancy20260927

open Set Topology
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCanonicalCellCover VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.N2SelectedCellGapGeometry20260926
open VPSP.P2NSRSCompactAmbientResidualGap

noncomputable section

/-- For a fixed actual selected cell, every open neighborhood of its
closure zero trace contains all sufficiently low-residual physical points of
that cell. The threshold depends on the cell and the neighborhood. -/
theorem exists_pos_actualSelectedCell_lowResidual_subset_open_closureTrace
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    (U : Set (NSRSAmbient d)) (hU : IsOpen U)
    (htrace : data.zeroFibre ∩
      closure (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n) ⊆ U) :
    ∃ level : ℝ, 0 < level ∧
      nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ∩
        residualNearLevelSet data level ⊆ U := by
  let cell := nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n
  have hbounded : Bornology.IsBounded cell := by
    have hsource := nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex
      data hclean howner hnonescape hne n
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let r : ℝ := 1 / ((reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner
      (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n)
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n) : ℝ) + 1)
    have hball : cell ⊆ Metric.ball x r := by
      simpa only [cell, x, r, canonicalSourceOfIndex,
        reciprocalGridCanonicalOwnedCOVCellSource, localCOVCellSource,
        nearLevelCanonicalAllocationIndex, nearLevelCanonicalAllocationLabel,
        nearLevelCanonicalAllocationBase] using hsource
    exact (isCompact_closedBall x r).isBounded.subset
      (hball.trans Metric.ball_subset_closedBall)
  have hcompact : IsCompact (closure cell) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbounded.closure
  have hcontinuous : Continuous data.residual := by
    unfold NSRSFibreSkeleton.residual
    exact hclean.1.continuous.sub continuous_const
  have hzero : data.zeroFibre ∩ closure cell ⊆ interior U := by
    simpa only [hU.interior_eq] using htrace
  exact exists_pos_inter_residualNearLevelSet_subset_of_compact_ambient
    data cell (closure cell) U subset_closure hcompact hzero hcontinuous

/-- On the part of one actual selected physical cell outside any open
neighborhood of its closure zero trace, the finite-noise likelihood has a
uniform exponential bound. This is a fixed-cell bound: the level may shrink
with the selected index. -/
theorem exists_pos_actualSelectedCell_off_closureTrace_gaussian_bound
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    (U : Set (NSRSAmbient d)) (hU : IsOpen U)
    (htrace : data.zeroFibre ∩
      closure (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n) ⊆ U) :
    ∃ level : ℝ, 0 < level ∧
      ∀ epsilon : ℝ, 0 < epsilon → ∀ z ∈
        nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n \ U,
        residualGaussianLikelihood data epsilon z ≤
          Real.exp (-(level ^ 2 / (2 * epsilon ^ 2))) := by
  obtain ⟨level, hlevel, hnear⟩ :=
    exists_pos_actualSelectedCell_lowResidual_subset_open_closureTrace
      data hclean howner hnonescape hne n U hU htrace
  refine ⟨level, hlevel, ?_⟩
  intro epsilon hepsilon z hz
  have hres : level ≤ ‖data.residual z‖ := by
    by_contra hbound
    have hzNear : z ∈ residualNearLevelSet data level := by
      change ‖data.residual z‖ < level
      exact lt_of_not_ge hbound
    exact hz.2 (hnear ⟨hz.1, hzNear⟩)
  have hsq : level ^ 2 ≤ ‖data.residual z‖ ^ 2 :=
    (sq_le_sq₀ hlevel.le (norm_nonneg _)).mpr hres
  have hden : 0 < 2 * epsilon ^ 2 := by positivity
  have hquot : level ^ 2 / (2 * epsilon ^ 2) ≤
      ‖data.residual z‖ ^ 2 / (2 * epsilon ^ 2) :=
    (div_le_div_iff_of_pos_right hden).2 hsq
  unfold residualGaussianLikelihood
  rw [neg_div]
  exact Real.exp_le_exp.mpr (neg_le_neg hquot)

end
end VPSP.N2SelectedCellClosureTraceOccupancy20260927

#print axioms VPSP.N2SelectedCellClosureTraceOccupancy20260927.exists_pos_actualSelectedCell_lowResidual_subset_open_closureTrace
#print axioms VPSP.N2SelectedCellClosureTraceOccupancy20260927.exists_pos_actualSelectedCell_off_closureTrace_gaussian_bound
