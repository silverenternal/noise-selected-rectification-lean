import Research.NoiseSelectedRectification.N2FiniteCompactHeadUniformTail20260926

/-!
# Compactness is not supplied by the physical `Spec` API

`Spec` records measurability, disjointness, coverage, and analytic majorants,
but deliberately does not require compact cells.  This file gives a tiny
countermodel: a valid one-cell `Spec` on `ℝ` whose only cell is `univ`.
Consequently the compact-head specialization cannot be applied to a generic
`Spec` without an additional compact-cell certificate from geometry.
-/
namespace VPSP.N2PhysicalSpecCompactnessObstruction20260926

open Set MeasureTheory
open scoped ENNReal BigOperators
open VPSP.P2NSRSPhysicalMajorant

noncomputable section

/-- A valid `Spec` can have a noncompact allocation cell. -/
def univSpec :
    Spec (0 : Measure ℝ) (Set.univ : Set ℝ)
      (fun _ _ : ℝ => 0) (fun _ : Unit => 0) (fun _ : ℝ => 1) where
  epsilonMax := 1
  epsilonMax_pos := by norm_num
  scale_pos := by intro ε hε hsmall; norm_num
  scale_finite := by intro ε hε hsmall; norm_num
  cell := fun _ => Set.univ
  majorant := fun _ _ => 0
  measurable_cell := by intro i; exact MeasurableSet.univ
  measurable_majorant := by intro i; fun_prop
  pairwise_disjoint := by
    intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  covers := by
    ext x
    simp [Set.mem_iUnion]
  measurable_g := by intro ε hε hsmall i; fun_prop
  dominates := by
    intro ε hε hsmall i
    filter_upwards with x
    norm_num
  summable := by simp
  cellBound := by
    intro ε hε hsmall i
    simp

/-- The generic `Spec` fields do not imply compactness of cells. -/
theorem exists_spec_with_noncompact_cell :
    ∃ (P : Spec (0 : Measure ℝ) (Set.univ : Set ℝ)
      (fun _ _ : ℝ => 0) (fun _ : Unit => 0) (fun _ : ℝ => 1)),
      ¬ IsCompact (P.cell ()) := by
  refine ⟨univSpec, ?_⟩
  intro hcompact
  change IsCompact (Set.univ : Set ℝ) at hcompact
  letI : CompactSpace ℝ := ⟨hcompact⟩
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ)) inferInstance

end
end VPSP.N2PhysicalSpecCompactnessObstruction20260926

#print axioms VPSP.N2PhysicalSpecCompactnessObstruction20260926.exists_spec_with_noncompact_cell
