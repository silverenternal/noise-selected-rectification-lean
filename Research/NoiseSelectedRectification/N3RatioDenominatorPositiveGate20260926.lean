import Research.NoiseSelectedRectification.N3CellwiseFiniteHeadRatio20260926

/-!
# N3 ratio denominator positivity gate

A finite-head ratio limit is only meaningful as a normalized posterior after the
actual denominator is eventually positive.  This file records the elementary
but useful gate separately: a denominator tending to a strictly positive
assembled limit is eventually bounded below by half that limit.  The ratio
assembly theorem is then available together with this positivity certificate.
No cell image, tail, or physical transport statement is inferred.
-/
namespace VPSP.N3RatioDenominatorPositiveGate20260926

open Filter Topology
open VPSP.N3CellwiseFiniteHeadRatio20260926

/-- A strictly positive denominator limit gives an eventual half-limit floor. -/
theorem eventually_denominator_ge_half_of_tendsto_pos
    {α : Type*} {l : Filter α} (den : α → ℝ) (D : ℝ)
    (hden : Tendsto den l (𝓝 D)) (hD : 0 < D) :
    ∀ᶠ x in l, D / 2 < den x := by
  have hhalf : D / 2 < D := by linarith
  exact (tendsto_order.mp hden).1 (D / 2) hhalf

/-- A positive finite-head cell and nonnegative remaining contributions force a
strictly positive assembled denominator limit. -/
theorem assembled_denominator_pos_of_nonnegative_head
    (s : Finset ℕ) (cellDenLimit : ℕ → ℝ) (cemeteryDenLimit : ℝ)
    (hcell_nonneg : ∀ i, i ∈ s → 0 ≤ cellDenLimit i)
    (hcem_nonneg : 0 ≤ cemeteryDenLimit)
    (hpositive : ∃ i, i ∈ s ∧ 0 < cellDenLimit i) :
    0 < (∑ i ∈ s, cellDenLimit i) + cemeteryDenLimit := by
  have hsum : 0 < ∑ i ∈ s, cellDenLimit i :=
    Finset.sum_pos' hcell_nonneg hpositive
  linarith

/-- Finite-head ratio convergence paired with the eventual positivity gate.
The decomposition and all cell/cemetery limits remain explicit callers. -/
theorem ratio_tendsto_with_eventual_denominator_floor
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
    (hden_ne : (∑ i ∈ s, cellDenLimit i) + cemeteryDenLimit ≠ 0)
    (hden_pos : 0 < (∑ i ∈ s, cellDenLimit i) + cemeteryDenLimit) :
    Tendsto (fun x => fullNum x / fullDen x) l
      (𝓝 (((∑ i ∈ s, cellNumLimit i) + cemeteryNumLimit) /
        ((∑ i ∈ s, cellDenLimit i) + cemeteryDenLimit))) ∧
      (∀ᶠ x in l,
        ((∑ i ∈ s, cellDenLimit i) + cemeteryDenLimit) / 2 < fullDen x) := by
  have hratio := tendsto_ratio_of_finite_head_cellwise_limits
    fullNum fullDen cemeteryNum cemeteryDen cellNum cellDen s
    cellNumLimit cellDenLimit cemeteryNumLimit cemeteryDenLimit
    hnum_id hden_id hcellNum hcellDen hcemNum hcemDen hden_ne
  have hden : Tendsto fullDen l
      (𝓝 ((∑ i ∈ s, cellDenLimit i) + cemeteryDenLimit)) := by
    have hsumDen : Tendsto (fun x => ∑ i ∈ s, cellDen i x) l
        (𝓝 (∑ i ∈ s, cellDenLimit i)) := by
      exact tendsto_finsetSum s (fun i hi => hcellDen i hi)
    apply (hsumDen.add hcemDen).congr'
    filter_upwards [hden_id] with x hx
    exact hx.symm
  refine ⟨hratio, ?_⟩
  exact eventually_denominator_ge_half_of_tendsto_pos fullDen
    ((∑ i ∈ s, cellDenLimit i) + cemeteryDenLimit) hden hden_pos

end VPSP.N3RatioDenominatorPositiveGate20260926

#print axioms VPSP.N3RatioDenominatorPositiveGate20260926.eventually_denominator_ge_half_of_tendsto_pos
#print axioms VPSP.N3RatioDenominatorPositiveGate20260926.ratio_tendsto_with_eventual_denominator_floor
#print axioms VPSP.N3RatioDenominatorPositiveGate20260926.assembled_denominator_pos_of_nonnegative_head
