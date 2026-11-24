import Research.NoiseSelectedRectification.N1AffineCountableMeasureCOVAssembly20260924

/-!
# Countable piecewise-map COV assembly

This file closes the map-shape gap between cell-dependent local COV data and
the common-map interface of `N1AffineCountableMeasureCOVAssembly20260924`.
For pairwise-disjoint measurable source cells and globally measurable local
maps into one common codomain, it chooses the unique active local map on the
union and a supplied measurable fallback off the union.
-/

namespace VPSP.N1AffineCountablePiecewiseMapCOVAssembly20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.N1AffineCountableMeasureCOVAssembly20260924
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924
open VPSP.N1AffineNormalizeMeasureProbabilityMiddleware20260924

noncomputable section
open Classical

variable {I X Y : Type*} [Countable I]
variable [MeasurableSpace X] [MeasurableSpace Y]

/-- Glue a countable family of maps along source cells.  Pairwise
disjointness is not part of the definition, but makes the chosen branch equal
to the prescribed branch on every cell.  `fallback` supplies the value off
the cell union without requiring an inhabitant of the codomain. -/
noncomputable def countablePiecewiseMap
    (cell : I → Set X) (localMap : I → X → Y) (fallback : X → Y) : X → Y :=
  fun x => if hx : ∃ i, x ∈ cell i
    then localMap (Classical.choose hx) x
    else fallback x

/-- On a disjoint source cell the glued map is literally the corresponding
local map. -/
theorem countablePiecewiseMap_eq_on_cell
    (cell : I → Set X) (hdisjoint : Pairwise (Function.onFun Disjoint cell))
    (localMap : I → X → Y) (fallback : X → Y) (i : I) {x : X}
    (hx : x ∈ cell i) :
    countablePiecewiseMap cell localMap fallback x = localMap i x := by
  have hex : ∃ j, x ∈ cell j := ⟨i, hx⟩
  rw [countablePiecewiseMap, dif_pos hex]
  have hchosen : Classical.choose hex = i := by
    by_contra hne
    exact Set.disjoint_left.1 (hdisjoint hne)
      (Classical.choose_spec hex) hx
  rw [hchosen]

/-- Countable measurable gluing.  The proof expands every measurable
preimage into the fallback part and the countable union of local parts; no
separate measurable owner-index construction is needed. -/
theorem measurable_countablePiecewiseMap
    (cell : I → Set X) (hcell : ∀ i, MeasurableSet (cell i))
    (hdisjoint : Pairwise (Function.onFun Disjoint cell))
    (localMap : I → X → Y) (hlocal : ∀ i, Measurable (localMap i))
    (fallback : X → Y) (hfallback : Measurable fallback) :
    Measurable (countablePiecewiseMap cell localMap fallback) := by
  intro s hs
  have hpre : countablePiecewiseMap cell localMap fallback ⁻¹' s =
      ((⋃ i, cell i)ᶜ ∩ fallback ⁻¹' s) ∪
        ⋃ i, cell i ∩ localMap i ⁻¹' s := by
    ext x
    constructor
    · intro hx
      by_cases hex : ∃ i, x ∈ cell i
      · let i := Classical.choose hex
        right
        refine Set.mem_iUnion.2 ⟨i, ?_⟩
        refine ⟨Classical.choose_spec hex, ?_⟩
        simpa [countablePiecewiseMap, hex, i] using hx
      · left
        refine ⟨?_, ?_⟩
        · simpa only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] using hex
        · simpa [countablePiecewiseMap, hex] using hx
    · intro hx
      rcases hx with hx | hx
      · have hex : ¬ ∃ i, x ∈ cell i := by
          simpa only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] using hx.1
        simpa [countablePiecewiseMap, hex] using hx.2
      · rcases Set.mem_iUnion.1 hx with ⟨i, hxi⟩
        change countablePiecewiseMap cell localMap fallback x ∈ s
        rw [countablePiecewiseMap_eq_on_cell cell hdisjoint localMap fallback i hxi.1]
        exact hxi.2
  rw [hpre]
  exact ((MeasurableSet.iUnion hcell).compl.inter (hfallback hs)).union
    (MeasurableSet.iUnion fun i => (hcell i).inter (hlocal i hs))

/-- A component measure supported on its source cell sees the glued map and
its own local map as the same pushforward. -/
theorem map_countablePiecewiseMap_eq_localMap
    (cell : I → Set X) (hdisjoint : Pairwise (Function.onFun Disjoint cell))
    (localMap : I → X → Y) (fallback : X → Y)
    (mu : I → Measure X) (hsourceSupport : ∀ i, mu i (cell i)ᶜ = 0)
    (i : I) :
    Measure.map (countablePiecewiseMap cell localMap fallback) (mu i) =
      Measure.map (localMap i) (mu i) := by
  apply Measure.map_congr
  have hmem : ∀ᵐ x ∂mu i, x ∈ cell i := by
    exact mem_ae_iff.2 (hsourceSupport i)
  filter_upwards [hmem] with x hx
  exact countablePiecewiseMap_eq_on_cell cell hdisjoint localMap fallback i hx

/-- Global caller for cell-dependent COV maps.  Source support turns every
local COV identity into a COV identity for the common measurable glued map,
after which the existing countable normalization package applies unchanged. -/
theorem countable_piecewise_normalized_probability_COV_package
    (cell : I → Set X) (localMap : I → X → Y) (fallback : X → Y)
    (mu : I → Measure X) (nu : I → Measure Y)
    (targetSupport : I → Set Y)
    (hcell : ∀ i, MeasurableSet (cell i))
    (hsourceDisjoint : Pairwise (Function.onFun Disjoint cell))
    (hlocal : ∀ i, Measurable (localMap i))
    (hfallback : Measurable fallback)
    (hCOV : ∀ i, Measure.map (localMap i) (mu i) = nu i)
    (hsourceSupport : ∀ i, mu i (cell i)ᶜ = 0)
    (htargetSupport : ∀ i, nu i (targetSupport i)ᶜ = 0)
    (htargetDisjoint : Pairwise (Function.onFun Disjoint targetSupport))
    (hpos : ∃ i, 0 < mu i Set.univ)
    (hfinite : (∑' i, mu i Set.univ) ≠ ∞) :
    (Pairwise fun i j => Measure.MutuallySingular (mu i) (mu j)) ∧
    (Pairwise fun i j => Measure.MutuallySingular (nu i) (nu j)) ∧
    IsProbabilityMeasure (affineNormalizeMeasure (Measure.sum mu)) ∧
    IsProbabilityMeasure (affineNormalizeMeasure (Measure.sum nu)) ∧
    Measure.map (countablePiecewiseMap cell localMap fallback)
        (affineNormalizeMeasure (Measure.sum mu)) =
      affineNormalizeMeasure (Measure.sum nu) := by
  have hglued := measurable_countablePiecewiseMap cell hcell hsourceDisjoint
    localMap hlocal fallback hfallback
  have hgluedCOV : ∀ i,
      Measure.map (countablePiecewiseMap cell localMap fallback) (mu i) = nu i := by
    intro i
    rw [map_countablePiecewiseMap_eq_localMap cell hsourceDisjoint localMap
      fallback mu hsourceSupport i]
    exact hCOV i
  exact countable_normalized_probability_COV_package
    (countablePiecewiseMap cell localMap fallback) mu nu cell targetSupport
    hglued hgluedCOV hsourceSupport htargetSupport hsourceDisjoint
    htargetDisjoint hpos hfinite

end
end VPSP.N1AffineCountablePiecewiseMapCOVAssembly20260924

#print axioms VPSP.N1AffineCountablePiecewiseMapCOVAssembly20260924.countablePiecewiseMap_eq_on_cell
#print axioms VPSP.N1AffineCountablePiecewiseMapCOVAssembly20260924.measurable_countablePiecewiseMap
#print axioms VPSP.N1AffineCountablePiecewiseMapCOVAssembly20260924.map_countablePiecewiseMap_eq_localMap
#print axioms VPSP.N1AffineCountablePiecewiseMapCOVAssembly20260924.countable_piecewise_normalized_probability_COV_package
