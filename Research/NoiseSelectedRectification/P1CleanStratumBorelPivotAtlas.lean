import Research.NoiseSelectedRectification.P1CleanStratumLocalGeometry

/-!
# Borel pivot-pattern normal frames on fixed-rank clean strata

`P1GeneralBorelOrthonormalNormalFrame` constructs one *total* Borel
Gram--Schmidt family.  At variable rank its active index type changes with the
base point, so it must not be differentiated or silently treated as a smooth
vector bundle frame.

This module makes the measurable part of the clean-stratum construction
precise.  It partitions the Euclidean source into finitely many Borel cells
according to the active Gram--Schmidt pivot pattern.  On each cell, the
corresponding fixed finite index subtype carries an orthonormal frame of the
actual derivative normal space.  The result is intentionally a **Borel
selection** result only.  A local normal tube must instead be built from a
separately supplied smooth local frame (or an IFT product chart); no
differentiability of this Borel frame is claimed.
-/

namespace VPSP.P1CleanStratumBorelPivotAtlas

open Filter Topology Set
open VPSP.P1GeneralBorelOrthonormalNormalFrame
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1RectangularNormalGram

noncomputable section

/-- The active Gram--Schmidt labels at one base point.  This definition is
total, including at critical points; fixed-rank statements are obtained only
after restricting to a pivot cell. -/
def activeNormalPivotSet {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) : Finset (Fin m) :=
  Finset.univ.filter (fun i => borelOrthonormalNormalFrame f x i ≠ 0)

/-- The Borel cell on which the active labels are exactly `I`.  There are
only finitely many such cells because `Fin m` is finite. -/
def normalPivotCell {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (I : Finset (Fin m)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | activeNormalPivotSet f x = I}

/-- The normal vectors indexed by a fixed pivot pattern.  This is merely an
ambient Borel family until the point is known to lie in the corresponding
cell. -/
def pivotNormalFrame {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (I : Finset (Fin m)) (x : EuclideanSpace ℝ (Fin d)) :
    {i : Fin m // i ∈ I} → EuclideanSpace ℝ (Fin d) :=
  fun i => borelOrthonormalNormalFrame f x i

theorem mem_activeNormalPivotSet_iff {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    i ∈ activeNormalPivotSet f x ↔ borelOrthonormalNormalFrame f x i ≠ 0 := by
  simp [activeNormalPivotSet]

/-- Each fixed ambient normal-frame coordinate is Borel. -/
theorem measurable_borelNormalFrame_coordinate {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (hf : ContDiff ℝ 1 f) (i : Fin m) :
    Measurable (fun x => borelOrthonormalNormalFrame f x i) := by
  exact (measurable_pi_iff.mp (measurable_borelOrthonormalNormalFrame f hf)) i

/-- The event that a given Gram--Schmidt pivot is active is Borel. -/
theorem measurableSet_activeNormalPivot {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (hf : ContDiff ℝ 1 f) (i : Fin m) :
    MeasurableSet {x | i ∈ activeNormalPivotSet f x} := by
  rw [show {x | i ∈ activeNormalPivotSet f x} =
      {x | borelOrthonormalNormalFrame f x i ≠ 0} by
        ext x
        exact mem_activeNormalPivotSet_iff f x i]
  have hzero : MeasurableSet {x | borelOrthonormalNormalFrame f x i = 0} :=
    (measurableSet_singleton 0).preimage
      (measurable_borelNormalFrame_coordinate f hf i)
  rw [show {x | borelOrthonormalNormalFrame f x i ≠ 0} =
      {x | borelOrthonormalNormalFrame f x i = 0}ᶜ by
        ext x
        simp]
  exact hzero.compl

/-- Every prescribed finite pivot pattern is a Borel cell.  This is the
finite measurable-pivot decomposition required before any countable atlas
allocation; it is not a smooth stratification theorem. -/
theorem measurableSet_normalPivotCell {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (hf : ContDiff ℝ 1 f) (I : Finset (Fin m)) :
    MeasurableSet (normalPivotCell f I) := by
  have hcell : normalPivotCell f I = ⋂ i : Fin m,
      if i ∈ I then {x | i ∈ activeNormalPivotSet f x}
      else {x | i ∉ activeNormalPivotSet f x} := by
    ext x
    simp only [normalPivotCell, Set.mem_setOf_eq, Set.mem_iInter, Finset.ext_iff]
    constructor
    · intro hx i
      by_cases hi : i ∈ I
      · simp [hi, hx]
      · simp [hi, hx]
    · intro hx i
      by_cases hi : i ∈ I
      · have := hx i
        simpa [hi] using this
      · have := hx i
        simpa [hi] using this
  rw [hcell]
  apply MeasurableSet.iInter
  intro i
  by_cases hi : i ∈ I
  · simpa [hi] using measurableSet_activeNormalPivot f hf i
  · rw [show {x | i ∉ activeNormalPivotSet f x} =
      {x | i ∈ activeNormalPivotSet f x}ᶜ by
        ext x
        simp]
    simpa [hi] using (measurableSet_activeNormalPivot f hf i).compl

/-- The finitely many Borel pivot cells cover the whole source. -/
theorem iUnion_normalPivotCell_eq_univ {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) :
    (⋃ I : Finset (Fin m), normalPivotCell f I) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  exact Set.mem_iUnion.mpr ⟨activeNormalPivotSet f x, rfl⟩

/-- Distinct pivot cells are disjoint.  This gives a literal measurable
partition, not just an overlapping chart cover. -/
theorem normalPivotCell_pairwiseDisjoint {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) :
    Set.univ.PairwiseDisjoint (normalPivotCell f) := by
  rw [Set.pairwiseDisjoint_iff]
  intro I _ J _ hnonempty
  rcases hnonempty with ⟨x, hxI, hxJ⟩
  exact hxI.symm.trans hxJ

/-- A fixed pivot label becomes an actual active label on its own cell. -/
def pivotIndexToActive {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (I : Finset (Fin m)) (x : EuclideanSpace ℝ (Fin d))
    (hx : x ∈ normalPivotCell f I) :
    {i : Fin m // borelOrthonormalNormalFrame f x i ≠ 0} →
      {i : Fin m // i ∈ I} :=
  fun i => ⟨i, by
    have hmem : i.1 ∈ activeNormalPivotSet f x :=
      (mem_activeNormalPivotSet_iff f x i.1).mpr i.2
    have hEq : activeNormalPivotSet f x = I := hx
    rw [hEq] at hmem
    exact hmem⟩

/-- The inverse direction is the useful one for restricting the global
active frame to a pivot cell. -/
def pivotIndexFromActive {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (I : Finset (Fin m)) (x : EuclideanSpace ℝ (Fin d))
    (hx : x ∈ normalPivotCell f I) :
    {i : Fin m // i ∈ I} →
      {i : Fin m // borelOrthonormalNormalFrame f x i ≠ 0} :=
  fun i => ⟨i, by
    apply (mem_activeNormalPivotSet_iff f x i.1).mp
    have hEq : activeNormalPivotSet f x = I := hx
    rw [hEq]
    exact i.2⟩

theorem pivotIndexFromActive_injective {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (I : Finset (Fin m)) (x : EuclideanSpace ℝ (Fin d))
    (hx : x ∈ normalPivotCell f I) :
    Function.Injective (pivotIndexFromActive f I x hx) := by
  intro a b hab
  apply Subtype.ext
  exact congrArg (fun k : {i : Fin m | borelOrthonormalNormalFrame f x i ≠ 0} => k.1) hab

/-- On its Borel pivot cell the fixed-index family is orthonormal.  This is
the measurable-frame conclusion used for allocation and coefficient fields;
it supplies no derivatives of the frame. -/
theorem pivotNormalFrame_orthonormal_on_cell {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (I : Finset (Fin m)) (x : EuclideanSpace ℝ (Fin d))
    (hx : x ∈ normalPivotCell f I) :
    Orthonormal ℝ (pivotNormalFrame f I x) := by
  let e := pivotIndexFromActive f I x hx
  have h := active_borelOrthonormalNormalFrame_orthonormal f x
  have he : Function.Injective e := pivotIndexFromActive_injective f I x hx
  have hcomp := h.comp e he
  change Orthonormal ℝ (fun i : {i : Fin m // i ∈ I} =>
    borelOrthonormalNormalFrame f x i.1)
  simpa [e, pivotIndexFromActive, Function.comp_def] using hcomp

/-- On its Borel pivot cell the fixed-index frame spans the actual normal
space `(ker DF(x))^perp`. -/
theorem span_pivotNormalFrame_eq_submersionNormalSpace_on_cell {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (I : Finset (Fin m)) (x : EuclideanSpace ℝ (Fin d))
    (hx : x ∈ normalPivotCell f I) :
    Submodule.span ℝ (Set.range (pivotNormalFrame f I x)) =
      submersionNormalSpace f x := by
  rw [← span_active_borelOrthonormalNormalFrame_eq_submersionNormalSpace f x]
  apply le_antisymm
  · apply Submodule.span_mono
    rintro z ⟨i, rfl⟩
    let e := pivotIndexFromActive f I x hx
    exact ⟨e i, rfl⟩
  · rw [Submodule.span_le]
    rintro z ⟨i, rfl⟩
    let j : {i : Fin m // i ∈ I} := pivotIndexToActive f I x hx i
    exact Submodule.subset_span ⟨j, rfl⟩

/-- The fixed pivot index type has exactly the intrinsic normal dimension.
Consequently, on a clean rank-`r` stratum (where that normal dimension is
`r`), every nonempty pivot cell has a genuine fixed `r`-element frame index
type.  This is a cardinality theorem for the Borel selection; it does not
claim a smooth trivialization of the normal bundle. -/
theorem finrank_submersionNormalSpace_eq_pivotCard_on_cell {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (I : Finset (Fin m)) (x : EuclideanSpace ℝ (Fin d))
    (hx : x ∈ normalPivotCell f I) :
    Module.finrank ℝ (submersionNormalSpace f x) =
      Fintype.card {i : Fin m // i ∈ I} := by
  rw [← span_pivotNormalFrame_eq_submersionNormalSpace_on_cell f I x hx]
  exact finrank_span_eq_card
    (pivotNormalFrame_orthonormal_on_cell f I x hx).linearIndependent

theorem pivotCard_eq_of_normalFinrank_eq {d m r : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (I : Finset (Fin m)) (x : EuclideanSpace ℝ (Fin d))
    (hx : x ∈ normalPivotCell f I)
    (hrank : Module.finrank ℝ (submersionNormalSpace f x) = r) :
    Fintype.card {i : Fin m // i ∈ I} = r := by
  rw [← hrank]
  exact (finrank_submersionNormalSpace_eq_pivotCard_on_cell f I x hx).symm

/-- The two legitimate local ingredients now meet at one point: the pivot
cell provides a measurable orthonormal normal frame, while the independent
rank-selected IFT calculation provides the unchanged rectangular Gram
coefficient.  It is deliberately not a normal-tube/coarea theorem. -/
theorem pivotCell_localNormalGeometry_certificate {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (_hf : ContDiff ℝ 1 f) (I : Finset (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ normalPivotCell f I) :
    Orthonormal ℝ (pivotNormalFrame f I x) ∧
      Submodule.span ℝ (Set.range (pivotNormalFrame f I x)) =
        submersionNormalSpace f x ∧
      normalGramFactor (rankSelectedNormalRestriction f x) =
        normalGramFactor (submersionNormalRestriction f x) := by
  exact ⟨pivotNormalFrame_orthonormal_on_cell f I x hx,
    span_pivotNormalFrame_eq_submersionNormalSpace_on_cell f I x hx,
    normalGramFactor_rankSelectedNormalRestriction_eq f x⟩

end

end VPSP.P1CleanStratumBorelPivotAtlas

#print axioms VPSP.P1CleanStratumBorelPivotAtlas.measurableSet_normalPivotCell
#print axioms VPSP.P1CleanStratumBorelPivotAtlas.iUnion_normalPivotCell_eq_univ
#print axioms VPSP.P1CleanStratumBorelPivotAtlas.normalPivotCell_pairwiseDisjoint
#print axioms VPSP.P1CleanStratumBorelPivotAtlas.pivotNormalFrame_orthonormal_on_cell
#print axioms VPSP.P1CleanStratumBorelPivotAtlas.span_pivotNormalFrame_eq_submersionNormalSpace_on_cell
#print axioms VPSP.P1CleanStratumBorelPivotAtlas.finrank_submersionNormalSpace_eq_pivotCard_on_cell
#print axioms VPSP.P1CleanStratumBorelPivotAtlas.pivotCard_eq_of_normalFinrank_eq
#print axioms VPSP.P1CleanStratumBorelPivotAtlas.pivotCell_localNormalGeometry_certificate
