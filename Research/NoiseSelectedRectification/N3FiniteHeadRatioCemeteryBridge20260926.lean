import Research.NoiseSelectedRectification.N3CellwiseFiniteHeadRatio20260926
import Research.NoiseSelectedRectification.N3CemeteryObservableSqueeze20260926

/-!
# N3 finite-head ratio/cemetery bridge

This packages the final order-theoretic connection: a cemetery numerator
controlled by a vanishing omitted observable can be fed directly into the
finite-head ratio theorem.  All cell limits, decomposition identities and the
nonzero denominator remain caller hypotheses.
-/
namespace VPSP.N3FiniteHeadRatioCemeteryBridge20260926

open Filter Topology
open VPSP.N3CellwiseFiniteHeadRatio20260926
open VPSP.N3CemeteryObservableSqueeze20260926

 theorem tendsto_ratio_of_finite_head_with_dominated_cemetery_numerator
    {α : Type*} {l : Filter α}
    (fullNum fullDen cemeteryNum cemeteryDen : α → ℝ)
    (cellNum cellDen : ℕ → α → ℝ) (s : Finset ℕ)
    (cellNumLimit cellDenLimit : ℕ → ℝ)
    (cemeteryDenLimit : ℝ)
    (hnum_id : ∀ᶠ x in l,
      fullNum x = (∑ i ∈ s, cellNum i x) + cemeteryNum x)
    (hden_id : ∀ᶠ x in l,
      fullDen x = (∑ i ∈ s, cellDen i x) + cemeteryDen x)
    (hcellNum : ∀ i, i ∈ s → Tendsto (cellNum i) l (𝓝 (cellNumLimit i)))
    (hcellDen : ∀ i, i ∈ s → Tendsto (cellDen i) l (𝓝 (cellDenLimit i)))
    (omitted : α → ℝ)
    (homitted : Tendsto omitted l (𝓝 (0 : ℝ)))
    (hcemdom : ∀ᶠ x in l, 0 ≤ cemeteryNum x ∧ cemeteryNum x ≤ omitted x)
    (hcemDen : Tendsto cemeteryDen l (𝓝 cemeteryDenLimit))
    (hden_ne : (∑ i ∈ s, cellDenLimit i) + cemeteryDenLimit ≠ 0) :
    Tendsto (fun x => fullNum x / fullDen x) l
      (𝓝 (((∑ i ∈ s, cellNumLimit i) + 0) /
        ((∑ i ∈ s, cellDenLimit i) + cemeteryDenLimit))) := by
  have hcem : Tendsto cemeteryNum l (𝓝 (0 : ℝ)) := by
    apply squeeze_zero' (hcemdom.mono (fun x h => h.1))
      (hcemdom.mono (fun x h => h.2))
    exact homitted
  simpa using tendsto_ratio_of_finite_head_cellwise_limits
    fullNum fullDen cemeteryNum cemeteryDen cellNum cellDen s
    cellNumLimit cellDenLimit 0 cemeteryDenLimit hnum_id hden_id
    hcellNum hcellDen hcem hcemDen hden_ne

end VPSP.N3FiniteHeadRatioCemeteryBridge20260926

#print axioms VPSP.N3FiniteHeadRatioCemeteryBridge20260926.tendsto_ratio_of_finite_head_with_dominated_cemetery_numerator
