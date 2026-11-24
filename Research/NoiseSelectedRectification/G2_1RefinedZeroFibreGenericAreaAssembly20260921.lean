import Mathlib.MeasureTheory.Measure.Restrict
import Research.NoiseSelectedRectification.P2NSRSFibreSkeleton

/-!
# Generic countable area assembly on the literal zero fibre

This adapter is intentionally independent of the legacy near-level allocation.
It assembles arbitrary Borel, pairwise-disjoint cells which cover and are
contained in the literal zero fibre.  Thus a refined ambient-window allocation
may be used only after its cells have been restricted to `zeroFibre`; no
identification with `nearLevelAllocatedRectanglePiece` is made here.
-/

namespace VPSP.G2_1RefinedZeroFibreGenericAreaAssembly20260921

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Exact countable additivity for an arbitrary Borel partition of a set.
The hypotheses state both directions of the set identity explicitly through
containment and cover, so the conclusion cannot charge off-set points. -/
theorem measure_eq_tsum_of_borel_disjoint_cover
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (S : Set X)
    (cell : ℕ → Set X)
    (hcell : ∀ i, MeasurableSet (cell i))
    (hdisjoint : Pairwise (Function.onFun Disjoint cell))
    (hsub : ∀ i, cell i ⊆ S)
    (hcover : S ⊆ ⋃ i, cell i) :
    μ S = ∑' i, μ (cell i) := by
  have hEq : S = ⋃ i, cell i := by
    apply Set.Subset.antisymm hcover
    intro z hz
    rcases Set.mem_iUnion.mp hz with ⟨i, hzi⟩
    exact hsub i hzi
  rw [hEq]
  exact measure_iUnion hdisjoint hcell

/-- A local area identity on arbitrary Borel cells reassembles into the area
of their union.  This is the measure-theoretic G2-1 adapter; chart, image,
and normal-Gram arguments belong exclusively in `hlocal_area`. -/
theorem measure_eq_tsum_of_borel_disjoint_cover_with_local_area
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (S : Set X)
    (cell : ℕ → Set X) (localArea : ℕ → ℝ≥0∞)
    (hcell : ∀ i, MeasurableSet (cell i))
    (hdisjoint : Pairwise (Function.onFun Disjoint cell))
    (hsub : ∀ i, cell i ⊆ S)
    (hcover : S ⊆ ⋃ i, cell i)
    (hlocal_area : ∀ i, μ (cell i) = localArea i) :
    μ S = ∑' i, localArea i := by
  rw [measure_eq_tsum_of_borel_disjoint_cover μ S cell hcell hdisjoint hsub hcover]
  simp_rw [hlocal_area]

/-- Hausdorff-area specialization for a literal zero-fibre partition.  It
requires exact coverage of `data.zeroFibre` and never references the older
near-level physical allocation. -/
theorem euclideanHausdorffMeasure_zeroFibre_eq_tsum_of_refined_cells
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : VPSP.P2NSRSFibreSkeleton.NSRSFibreSkeleton d m ι)
    (n : ℕ) (cell : ℕ → Set (VPSP.P2NSRSFibreSkeleton.NSRSAmbient d))
    (localArea : ℕ → ℝ≥0∞)
    (hcell : ∀ i, MeasurableSet (cell i))
    (hdisjoint : Pairwise (Function.onFun Disjoint cell))
    (hsub : ∀ i, cell i ⊆ data.zeroFibre)
    (hcover : data.zeroFibre ⊆ ⋃ i, cell i)
    (hlocal_area : ∀ i,
      Measure.euclideanHausdorffMeasure n (cell i) = localArea i) :
    Measure.euclideanHausdorffMeasure n data.zeroFibre = ∑' i, localArea i := by
  exact measure_eq_tsum_of_borel_disjoint_cover_with_local_area
    (Measure.euclideanHausdorffMeasure n) data.zeroFibre cell localArea
    hcell hdisjoint hsub hcover hlocal_area

end
end VPSP.G2_1RefinedZeroFibreGenericAreaAssembly20260921

#print axioms VPSP.G2_1RefinedZeroFibreGenericAreaAssembly20260921.measure_eq_tsum_of_borel_disjoint_cover
#print axioms VPSP.G2_1RefinedZeroFibreGenericAreaAssembly20260921.euclideanHausdorffMeasure_zeroFibre_eq_tsum_of_refined_cells
