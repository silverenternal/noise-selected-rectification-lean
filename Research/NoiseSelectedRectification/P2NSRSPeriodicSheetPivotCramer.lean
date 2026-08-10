import Research.NoiseSelectedRectification.P2NSRSPeriodicSheetDerivative

/-!
# Live rank-one Cramer algebra on the periodic sheet

The Borel pivot partition does not expose which residual coordinate is live at
a sheet point.  This file therefore works with an arbitrary live cell and its
one-element subtype.  It reduces the project's literal adjugate-over-
determinant left inverse to the scalar rank-one formula before any numerical
bound is taken.
-/

namespace VPSP.P2NSRSPeriodicSheetPivotCramer

open VPSP.P1CleanStratumBorelPivotAtlas
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P2NSRSPivotNormalScale
open VPSP.P2NSRSPeriodicSheetDerivative
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSPositiveWitnessOwnership

noncomputable section

/-- A live pivot index type on the periodic sheet is singleton.  Installing
the local `Unique` instance is a proof-local reindexing device only: it does
not select a preferred ambient residual coordinate. -/
private theorem periodicSheet_livePivot_unique (s : ℝ) (I : Finset (Fin 2))
    (hx : pairToPlane (periodicSheetPoint s) ∈ normalPivotCell periodicPlaneForward I) :
    Nonempty (Unique {i : Fin 2 // i ∈ I}) := by
  exact Fintype.card_eq_one_iff_nonempty_unique.mp
    (periodicSheet_pivotCard_eq_one s I hx)

/-- On any live sheet pivot cell, the finite Gram determinant is the squared
norm of its sole derivative-image vector.  This is a statement about the
actual Borel frame and the literal Gram, not a hand-selected Jacobian minor. -/
theorem periodicSheet_pivotGram_det_eq_norm_sq (s : ℝ) (I : Finset (Fin 2))
    (hx : pairToPlane (periodicSheetPoint s) ∈ normalPivotCell periodicPlaneForward I)
    (i : {j : Fin 2 // j ∈ I}) :
    (pivotDerivativeGram periodicPlaneForward I
      (pairToPlane (periodicSheetPoint s))).det =
      ‖pivotDerivativeCoordinate periodicPlaneForward I i
        (pairToPlane (periodicSheetPoint s))‖ ^ 2 := by
  rcases periodicSheet_livePivot_unique s I hx with ⟨hunique⟩
  letI : Unique {j : Fin 2 // j ∈ I} := hunique
  rw [Matrix.det_unique]
  change inner ℝ
    (pivotDerivativeCoordinate periodicPlaneForward I default
      (pairToPlane (periodicSheetPoint s)))
    (pivotDerivativeCoordinate periodicPlaneForward I default
      (pairToPlane (periodicSheetPoint s))) = _
  rw [real_inner_self_eq_norm_sq]
  congr 1
  simp [Unique.eq_default i]

/-- The literal adjugate-over-determinant entry reduces to the scalar inverse
of the live image norm square on a rank-one sheet cell.  The reduction keeps
the project's total, Borel inverse definition intact and uses positivity only
on the actual pivot cell. -/
theorem periodicSheet_pivotGramInverseEntry_eq_inv_norm_sq (s : ℝ)
    (I : Finset (Fin 2))
    (hx : pairToPlane (periodicSheetPoint s) ∈ normalPivotCell periodicPlaneForward I)
    (i j : {k : Fin 2 // k ∈ I}) :
    pivotDerivativeGramInverseEntry periodicPlaneForward I i j
      (pairToPlane (periodicSheetPoint s)) =
      (‖pivotDerivativeCoordinate periodicPlaneForward I i
        (pairToPlane (periodicSheetPoint s))‖ ^ 2)⁻¹ := by
  rcases periodicSheet_livePivot_unique s I hx with ⟨hunique⟩
  letI : Unique {k : Fin 2 // k ∈ I} := hunique
  let x := pairToPlane (periodicSheetPoint s)
  have hpositive : 0 < ‖pivotDerivativeCoordinate periodicPlaneForward I i x‖ ^ 2 := by
    have h := one_le_norm_pivotDerivativeCoordinate_on_periodicSheet s I hx i
    positivity
  have hdet : (pivotDerivativeGram periodicPlaneForward I x).det ≠ 0 := by
    rw [periodicSheet_pivotGram_det_eq_norm_sq s I hx i]
    exact ne_of_gt hpositive
  rw [pivotDerivativeGramInverseEntry, if_neg hdet]
  change (pivotDerivativeGram periodicPlaneForward I x).adjugate i j /
      (pivotDerivativeGram periodicPlaneForward I x).det = _
  rw [Matrix.adjugate_subsingleton, periodicSheet_pivotGram_det_eq_norm_sq s I hx i]
  have hdj : default = j := (Unique.eq_default j).symm
  simp [Matrix.one_apply, hdj, Unique.eq_default i, div_eq_mul_inv]

/-- The project-defined Cramer row has the scalar rank-one form
`w_k / ‖w‖²` on every actual periodic-sheet pivot cell. -/
theorem periodicSheet_leftInverseEntry_eq_coordinate_div_norm_sq (s : ℝ)
    (I : Finset (Fin 2))
    (hx : pairToPlane (periodicSheetPoint s) ∈ normalPivotCell periodicPlaneForward I)
    (i : {j : Fin 2 // j ∈ I}) (k : Fin 2) :
    pivotDerivativeLeftInverseEntry periodicPlaneForward I i k
      (pairToPlane (periodicSheetPoint s)) =
      (‖pivotDerivativeCoordinate periodicPlaneForward I i
        (pairToPlane (periodicSheetPoint s))‖ ^ 2)⁻¹ *
        pivotDerivativeOutputCoordinate periodicPlaneForward I i k
          (pairToPlane (periodicSheetPoint s)) := by
  rcases periodicSheet_livePivot_unique s I hx with ⟨hunique⟩
  letI : Unique {j : Fin 2 // j ∈ I} := hunique
  unfold pivotDerivativeLeftInverseEntry
  rw [Fintype.sum_unique]
  rw [periodicSheet_pivotGramInverseEntry_eq_inv_norm_sq s I hx i default]
  simp [Unique.eq_default i]

/-- Every literal coordinate of the live rank-one Cramer row is bounded by
one.  The proof uses the actual Borel frame image, not a coordinate minor:
`|w_k|≤‖w‖≤‖w‖²` follows from the certified unit normal lower bound. -/
theorem abs_periodicSheet_leftInverseEntry_le_one (s : ℝ)
    (I : Finset (Fin 2))
    (hx : pairToPlane (periodicSheetPoint s) ∈ normalPivotCell periodicPlaneForward I)
    (i : {j : Fin 2 // j ∈ I}) (k : Fin 2) :
    |pivotDerivativeLeftInverseEntry periodicPlaneForward I i k
      (pairToPlane (periodicSheetPoint s))| ≤ 1 := by
  rw [periodicSheet_leftInverseEntry_eq_coordinate_div_norm_sq s I hx i k, abs_mul]
  let w := pivotDerivativeCoordinate periodicPlaneForward I i
    (pairToPlane (periodicSheetPoint s))
  have hone : 1 ≤ ‖w‖ := by
    simpa [w] using one_le_norm_pivotDerivativeCoordinate_on_periodicSheet s I hx i
  have hpositive : 0 < ‖w‖ ^ 2 := by positivity
  have hcoordinate : |pivotDerivativeOutputCoordinate periodicPlaneForward I i k
      (pairToPlane (periodicSheetPoint s))| ≤ ‖w‖ := by
    simpa [w] using abs_pivotDerivativeOutputCoordinate_le_norm periodicPlaneForward I i k
      (pairToPlane (periodicSheetPoint s))
  have hnorm_sq : ‖w‖ ≤ ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  rw [abs_inv]
  rw [abs_of_nonneg (sq_nonneg ‖w‖)]
  exact (inv_mul_le_one₀ hpositive).2 (hcoordinate.trans hnorm_sq)

/-- The full entry mass of the *selected* rank-one Cramer inverse is at most
two: there is one live pivot row and two residual coordinates.  This is the
uniform lower-scale certificate that was absent from the sheet budget. -/
theorem periodicSheet_leftInverseEntryMass_le_two (s : ℝ)
    (I : Finset (Fin 2))
    (hx : pairToPlane (periodicSheetPoint s) ∈ normalPivotCell periodicPlaneForward I) :
    pivotDerivativeLeftInverseEntryMass periodicPlaneForward I
      (pairToPlane (periodicSheetPoint s)) ≤ 2 := by
  rcases periodicSheet_livePivot_unique s I hx with ⟨hunique⟩
  letI : Unique {j : Fin 2 // j ∈ I} := hunique
  unfold pivotDerivativeLeftInverseEntryMass
  rw [Fintype.sum_unique]
  calc
    (∑ k : Fin 2, |pivotDerivativeLeftInverseEntry periodicPlaneForward I default k
      (pairToPlane (periodicSheetPoint s))|) ≤ ∑ _k : Fin 2, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro k _
        exact abs_periodicSheet_leftInverseEntry_le_one s I hx default k
    _ = 2 := by norm_num

/-- Consequently the project’s globally glued Borel Cramer scale is at least
`1/3` on every periodic-sheet pivot cell, with no assumption that the live
pivot label is periodic. -/
theorem one_third_le_periodicSheet_gluedCramerScale (s : ℝ)
    (I : Finset (Fin 2))
    (hx : pairToPlane (periodicSheetPoint s) ∈ normalPivotCell periodicPlaneForward I) :
    (3 : ℝ)⁻¹ ≤ gluedPivotDerivativeCramerScale periodicPlaneForward
      (pairToPlane (periodicSheetPoint s)) := by
  rw [gluedPivotDerivativeCramerScale_eq_on_cell periodicPlaneForward I
    (pairToPlane (periodicSheetPoint s)) hx]
  have hmass := periodicSheet_leftInverseEntryMass_le_two s I hx
  have hmass_nonneg := pivotDerivativeLeftInverseEntryMass_nonneg periodicPlaneForward I
    (pairToPlane (periodicSheetPoint s))
  rw [show (3 : ℝ) = 1 + 2 by norm_num]
  exact (inv_le_inv₀ (by norm_num) (by linarith)).2 (by linarith)

/-- The rank-one Cramer lower scale is a global sheet statement: the Borel
partition supplies some live cell, while the preceding theorem is uniform in
its label.  No measurable choice of that label is exported. -/
theorem one_third_le_periodicSheet_gluedCramerScale_global (s : ℝ) :
    (3 : ℝ)⁻¹ ≤ gluedPivotDerivativeCramerScale periodicPlaneForward
      (pairToPlane (periodicSheetPoint s)) := by
  have hcover : pairToPlane (periodicSheetPoint s) ∈
      ⋃ I : Finset (Fin 2), normalPivotCell periodicPlaneForward I := by
    rw [iUnion_normalPivotCell_eq_univ]
    trivial
  rcases Set.mem_iUnion.mp hcover with ⟨I, hI⟩
  exact one_third_le_periodicSheet_gluedCramerScale s I hI

end

end VPSP.P2NSRSPeriodicSheetPivotCramer

#print axioms VPSP.P2NSRSPeriodicSheetPivotCramer.periodicSheet_pivotGram_det_eq_norm_sq
#print axioms VPSP.P2NSRSPeriodicSheetPivotCramer.periodicSheet_pivotGramInverseEntry_eq_inv_norm_sq
#print axioms VPSP.P2NSRSPeriodicSheetPivotCramer.periodicSheet_leftInverseEntry_eq_coordinate_div_norm_sq
#print axioms VPSP.P2NSRSPeriodicSheetPivotCramer.abs_periodicSheet_leftInverseEntry_le_one
#print axioms VPSP.P2NSRSPeriodicSheetPivotCramer.periodicSheet_leftInverseEntryMass_le_two
#print axioms VPSP.P2NSRSPeriodicSheetPivotCramer.one_third_le_periodicSheet_gluedCramerScale
#print axioms VPSP.P2NSRSPeriodicSheetPivotCramer.one_third_le_periodicSheet_gluedCramerScale_global
