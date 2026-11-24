import Research.NoiseSelectedRectification.N1AffinePairFibrewiseParentContainment20260924
import Research.NoiseSelectedRectification.G2_2AffineC1HalfRadiusCompactSandwich20260924

/-!
# Countable all-pair C1 refinement cover obstruction

Setwise restriction of a pairwise-disjoint measurable family preserves
disjointness, while the half-radius affine refinement is a strict restriction
of every positive square.  Consequently a pairwise-disjoint parent cover
cannot retain exact coverage after one parent is replaced by its half-radius
cell and every other refined cell remains inside its own parent.

This isolates the assembly datum missing from the present per-cell C1 route:
an exact cover certificate for the refined carriers.  It does not assert that
the existing label-zero `AffineC1AlignedFirstNormalTubeCell` is already
pair-indexed.
-/

namespace VPSP.N1AffineCountableC1RefinementCoverObstruction20260924

open Set MeasureTheory
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineSelectedGlobalCoordinateRectangle20260924
open VPSP.G2_2AffineSelectedSquareRawFrozenCOV20260924

noncomputable section

abbrev AffinePlane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- Subfamilies of a pairwise-disjoint family remain pairwise disjoint. -/
theorem pairwiseDisjoint_refined_of_subset
    {ι X : Type*} (parent refined : ι → Set X)
    (hparent : Pairwise (Function.onFun Disjoint parent))
    (hsubset : ∀ i, refined i ⊆ parent i) :
    Pairwise (Function.onFun Disjoint refined) := by
  intro i j hij
  exact (hparent hij).mono (hsubset i) (hsubset j)

/-- Pointwise refinement always gives only the forward union inclusion. -/
theorem iUnion_refined_subset_iUnion_parent
    {ι X : Type*} (parent refined : ι → Set X)
    (hsubset : ∀ i, refined i ⊆ parent i) :
    (⋃ i, refined i) ⊆ ⋃ i, parent i := by
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
  exact Set.mem_iUnion.mpr ⟨i, hsubset i hxi⟩

/-- If one point is deleted from one member of a pairwise-disjoint parent
family, no refinement contained in another parent can recover it. -/
theorem iUnion_refined_ne_iUnion_parent_of_missing
    {ι X : Type*} (parent refined : ι → Set X)
    (hparent : Pairwise (Function.onFun Disjoint parent))
    (hsubset : ∀ i, refined i ⊆ parent i)
    (i : ι) (x : X) (hxparent : x ∈ parent i)
    (hxmissing : x ∉ refined i) :
    (⋃ j, refined j) ≠ ⋃ j, parent j := by
  intro heq
  have hxUnionParent : x ∈ ⋃ j, parent j :=
    Set.mem_iUnion.mpr ⟨i, hxparent⟩
  have hxUnionRefined : x ∈ ⋃ j, refined j := by
    rw [heq]
    exact hxUnionParent
  rcases Set.mem_iUnion.mp hxUnionRefined with ⟨j, hxj⟩
  by_cases hji : j = i
  · exact hxmissing (hji ▸ hxj)
  · have hdisjoint := hparent hji
    exact Set.disjoint_left.mp hdisjoint (hsubset j hxj) hxparent

/-- Every positive affine square contains a point which its concentric
half-radius square omits. -/
theorem exists_mem_affineSquareAmbientPullback_not_mem_half
    (x : AffinePlane) {delta : ℝ} (hdelta : 0 < delta) :
    ∃ z : AffinePlane,
      z ∈ affineSquareAmbientPullback
        (affineSheetGlobalProductCoordinate x) delta ∧
      z ∉ affineSquareAmbientPullback
        (affineSheetGlobalProductCoordinate x) (delta / 2) := by
  let c := affineSheetGlobalProductCoordinate x
  let u : ℝ × ℝ := (c.1 + 3 * delta / 4, c.2)
  let z : AffinePlane := affineSheetGlobalProductCoordinateInv u
  have hcoord : affineSheetGlobalProductCoordinate z = u := by
    exact affineSheetGlobalProductCoordinate_right_inv u
  refine ⟨z, ?_, ?_⟩
  · change affineSheetGlobalProductCoordinate z ∈ affineCoordinateSquare c delta
    rw [hcoord]
    simp only [affineCoordinateSquare, mem_prod, mem_Ioo]
    dsimp only [u]
    constructor
    · constructor <;> linarith
    · constructor <;> linarith
  · intro hz
    change affineSheetGlobalProductCoordinate z ∈
      affineCoordinateSquare c (delta / 2) at hz
    rw [hcoord] at hz
    simp only [affineCoordinateSquare, mem_prod, mem_Ioo] at hz
    dsimp only [u] at hz
    linarith [hz.1.2]

/-- Thus half-radius refinement is genuinely strict, even before any
countable assembly issue is considered. -/
theorem affineSquareAmbientPullback_half_ne
    (x : AffinePlane) {delta : ℝ} (hdelta : 0 < delta) :
    affineSquareAmbientPullback
        (affineSheetGlobalProductCoordinate x) (delta / 2) ≠
      affineSquareAmbientPullback
        (affineSheetGlobalProductCoordinate x) delta := by
  obtain ⟨z, hzparent, hzhalf⟩ :=
    exists_mem_affineSquareAmbientPullback_not_mem_half x hdelta
  intro heq
  exact hzhalf (heq.symm ▸ hzparent)

/-- Minimal assembly certificate required after any future pair-indexed local
C1/live producer.  The exact refined-cover equality is independent data; it
does not follow from measurability, disjointness, or parent containment. -/
structure CountableRefinedCellCoverCertificate
    {ι X : Type*} [MeasurableSpace X]
    (parent refined : ι → Set X) (target : Set X) : Prop where
  refined_measurable : ∀ i, MeasurableSet (refined i)
  refined_pairwise_disjoint : Pairwise (Function.onFun Disjoint refined)
  refined_subset_parent : ∀ i, refined i ⊆ parent i
  refined_cover : (⋃ i, refined i) = target

/-- A single point lost by a parent-contained refinement rules out the exact
cover certificate with target equal to the parent union.  This is the
Lean-facing obstruction consumed by the countable measure-COV caller audit:
measurability and disjointness cannot repair the missing cover field. -/
theorem no_countableRefinedCellCoverCertificate_of_missing
    {ι X : Type*} [MeasurableSpace X]
    (parent refined : ι → Set X)
    (hparent : Pairwise (Function.onFun Disjoint parent))
    (hsubset : ∀ i, refined i ⊆ parent i)
    (i : ι) (x : X) (hxparent : x ∈ parent i)
    (hxmissing : x ∉ refined i) :
    ¬ CountableRefinedCellCoverCertificate
        parent refined (⋃ j, parent j) := by
  intro hcertificate
  exact iUnion_refined_ne_iUnion_parent_of_missing
    parent refined hparent hsubset i x hxparent hxmissing
    hcertificate.refined_cover

end
end VPSP.N1AffineCountableC1RefinementCoverObstruction20260924

#print axioms VPSP.N1AffineCountableC1RefinementCoverObstruction20260924.pairwiseDisjoint_refined_of_subset
#print axioms VPSP.N1AffineCountableC1RefinementCoverObstruction20260924.iUnion_refined_subset_iUnion_parent
#print axioms VPSP.N1AffineCountableC1RefinementCoverObstruction20260924.iUnion_refined_ne_iUnion_parent_of_missing
#print axioms VPSP.N1AffineCountableC1RefinementCoverObstruction20260924.exists_mem_affineSquareAmbientPullback_not_mem_half
#print axioms VPSP.N1AffineCountableC1RefinementCoverObstruction20260924.affineSquareAmbientPullback_half_ne
#print axioms VPSP.N1AffineCountableC1RefinementCoverObstruction20260924.no_countableRefinedCellCoverCertificate_of_missing
