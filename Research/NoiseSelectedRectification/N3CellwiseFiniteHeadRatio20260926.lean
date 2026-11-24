import Research.NoiseSelectedRectification.N3FiniteHeadBLAssembly20260926

/-!
# N3 finite-head cellwise ratio middleware

This file closes the strictly finite-support posterior ratio interface.  It
combines finite-head cell limits and cemetery limits before taking the ratio;
no countable tail estimate or physical transport statement is inferred.
-/
namespace VPSP.N3CellwiseFiniteHeadRatio20260926

open Set MeasureTheory
open Filter Topology

/-- A finite-head numerator/denominator decomposition has the expected
ratio limit once every finite cell and cemetery term has a limit and the
limiting denominator is nonzero.  The two eventual identities are explicit;
thus this theorem cannot silently promote a countable allocation or discard a
cross-cell tail. -/
theorem tendsto_ratio_of_finite_head_cellwise_limits
    {α : Type*} {l : Filter α}
    (fullNum fullDen cemeteryNum cemeteryDen : α → ℝ)
    (cellNum cellDen : ℕ → α → ℝ) (s : Finset ℕ)
    (cellNumLimit cellDenLimit : ℕ → ℝ)
    (cemeteryNumLimit cemeteryDenLimit : ℝ)
    (hnum_id : ∀ᶠ x in l,
      fullNum x = (∑ i ∈ s, cellNum i x) + cemeteryNum x)
    (hden_id : ∀ᶠ x in l,
      fullDen x = (∑ i ∈ s, cellDen i x) + cemeteryDen x)
    (hcellNum : ∀ i, i ∈ s →
      Tendsto (cellNum i) l (𝓝 (cellNumLimit i)))
    (hcellDen : ∀ i, i ∈ s →
      Tendsto (cellDen i) l (𝓝 (cellDenLimit i)))
    (hcemNum : Tendsto cemeteryNum l (𝓝 cemeteryNumLimit))
    (hcemDen : Tendsto cemeteryDen l (𝓝 cemeteryDenLimit))
    (hden_ne : (∑ i ∈ s, cellDenLimit i) + cemeteryDenLimit ≠ 0) :
    Tendsto (fun x => fullNum x / fullDen x) l
      (𝓝 (((∑ i ∈ s, cellNumLimit i) + cemeteryNumLimit) /
        ((∑ i ∈ s, cellDenLimit i) + cemeteryDenLimit))) := by
  have hsumNum : Tendsto (fun x => ∑ i ∈ s, cellNum i x) l
      (𝓝 (∑ i ∈ s, cellNumLimit i)) := by
    exact tendsto_finsetSum s (fun i hi => hcellNum i hi)
  have hsumDen : Tendsto (fun x => ∑ i ∈ s, cellDen i x) l
      (𝓝 (∑ i ∈ s, cellDenLimit i)) := by
    exact tendsto_finsetSum s (fun i hi => hcellDen i hi)
  have hfullNum : Tendsto fullNum l
      (𝓝 ((∑ i ∈ s, cellNumLimit i) + cemeteryNumLimit)) := by
    apply (hsumNum.add hcemNum).congr'
    filter_upwards [hnum_id] with x hx
    exact hx.symm
  have hfullDen : Tendsto fullDen l
      (𝓝 ((∑ i ∈ s, cellDenLimit i) + cemeteryDenLimit)) := by
    apply (hsumDen.add hcemDen).congr'
    filter_upwards [hden_id] with x hx
    exact hx.symm
  exact hfullNum.div hfullDen hden_ne

end VPSP.N3CellwiseFiniteHeadRatio20260926

#print axioms VPSP.N3CellwiseFiniteHeadRatio20260926.tendsto_ratio_of_finite_head_cellwise_limits
