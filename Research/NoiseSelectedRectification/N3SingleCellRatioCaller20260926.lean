import Research.NoiseSelectedRectification.N3CellwiseFiniteHeadRatio20260926

/-!
# N3 single-cell finite-support caller

This is the one-cell specialization of the finite-head ratio middleware.  It
is useful for an affine calibration or for a finite allocation whose support
has already been reduced to one cell.  The cemetery terms and the eventual
decomposition remain explicit; no countable tail or physical image claim is
inferred here.
-/
namespace VPSP.N3SingleCellRatioCaller20260926

open Filter Topology
open VPSP.N3CellwiseFiniteHeadRatio20260926

theorem tendsto_single_cell_ratio_of_cemetery_limits
    {α : Type*} {l : Filter α}
    (fullNum fullDen cemeteryNum cemeteryDen : α → ℝ)
    (cellNum cellDen : ℕ → α → ℝ) (n : ℕ)
    (cellNumLimit cellDenLimit : ℕ → ℝ)
    (cemeteryNumLimit cemeteryDenLimit : ℝ)
    (hnum_id : ∀ᶠ x in l,
      fullNum x = cellNum n x + cemeteryNum x)
    (hden_id : ∀ᶠ x in l,
      fullDen x = cellDen n x + cemeteryDen x)
    (hcellNum : Tendsto (cellNum n) l (𝓝 (cellNumLimit n)))
    (hcellDen : Tendsto (cellDen n) l (𝓝 (cellDenLimit n)))
    (hcemNum : Tendsto cemeteryNum l (𝓝 cemeteryNumLimit))
    (hcemDen : Tendsto cemeteryDen l (𝓝 cemeteryDenLimit))
    (hden_ne : cellDenLimit n + cemeteryDenLimit ≠ 0) :
    Tendsto (fun x => fullNum x / fullDen x) l
      (𝓝 ((cellNumLimit n + cemeteryNumLimit) /
        (cellDenLimit n + cemeteryDenLimit))) := by
  have h := tendsto_ratio_of_finite_head_cellwise_limits
    fullNum fullDen cemeteryNum cemeteryDen cellNum cellDen ({n} : Finset ℕ)
    cellNumLimit cellDenLimit cemeteryNumLimit cemeteryDenLimit
    (by simpa using hnum_id) (by simpa using hden_id)
    (fun i hi => by
      have hi' : i = n := by simpa using hi
      simpa [hi'] using hcellNum)
    (fun i hi => by
      have hi' : i = n := by simpa using hi
      simpa [hi'] using hcellDen)
    hcemNum hcemDen (by simpa using hden_ne)
  simpa using h

end VPSP.N3SingleCellRatioCaller20260926

#print axioms VPSP.N3SingleCellRatioCaller20260926.tendsto_single_cell_ratio_of_cemetery_limits
