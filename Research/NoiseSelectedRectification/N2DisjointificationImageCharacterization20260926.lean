import Research.NoiseSelectedRectification.P2NSRSCountableOwnershipCover
import Research.NoiseSelectedRectification.N2DisjointOwnerFiberMeasureBudget20260926

/-!
# N2 disjointification/image characterization middleware

Disjointifying source cells is not, by itself, an inverse-chart image
operation.  This file isolates the exact condition under which it is: a
single globally injective chart/map on the covered source.  Under that
condition, disjointification commutes with image and the image pieces
reassemble exactly.  Without injectivity the corresponding statement is not
claimed; the existing promoted-allocation obstruction remains in force.
-/

namespace VPSP.N2DisjointificationImageCharacterization20260926

open Set
open MeasureTheory
open scoped BigOperators ENNReal
open VPSP.P2NSRSCountableOwnershipCover

noncomputable section

/-- A globally injective map transports the canonical finite-prefix
    disjointification exactly. -/
theorem image_disjointifyCover_eq
    {X Y : Type*} (f : X → Y) (hf : Function.Injective f)
    (U : ℕ → Set X) (n : ℕ) :
    f '' disjointifyCover U n =
      disjointifyCover (fun k => f '' U k) n := by
  unfold disjointifyCover
  rw [Set.image_sdiff hf]
  rw [Set.image_iUnion]
  simp only [Set.image_iUnion]

/-- Global injectivity is stronger than necessary: injectivity on the union of
    the source cover already makes disjointification commute with image. -/
theorem image_disjointifyCover_eq_of_injOn
    {X Y : Type*} (f : X → Y) (U : ℕ → Set X)
    (hf : (⋃ k, U k).InjOn f) (n : ℕ) :
    f '' disjointifyCover U n =
      disjointifyCover (fun k => f '' U k) n := by
  unfold disjointifyCover
  apply Set.ext
  intro y
  constructor
  · rintro ⟨x, ⟨hxU, hxT⟩, rfl⟩
    refine ⟨⟨x, hxU, rfl⟩, ?_⟩
    intro hy
    rcases Set.mem_iUnion.1 hy with ⟨k, hy⟩
    rcases Set.mem_iUnion.1 hy with ⟨hk, hy⟩
    rcases hy with ⟨z, hzT, hzf⟩
    have hxUnion : x ∈ ⋃ k, U k := Set.mem_iUnion.2 ⟨n, hxU⟩
    have hzUnion : z ∈ ⋃ k, U k := Set.mem_iUnion.2 ⟨k, hzT⟩
    have hxz : x = z := hf hxUnion hzUnion (by simpa using hzf.symm)
    exact hxT (Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨hk, hxz ▸ hzT⟩⟩)
  · rintro ⟨⟨x, hxU, hxy⟩, hy⟩
    refine ⟨x, ⟨hxU, ?_⟩, hxy⟩
    · intro hxT
      apply hy
      rcases Set.mem_iUnion.1 hxT with ⟨k, hxT⟩
      rcases Set.mem_iUnion.1 hxT with ⟨hk, hxT⟩
      exact Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨hk, ⟨x, hxT, hxy⟩⟩⟩

/-- The same restricted injectivity also transports pairwise disjointness of
    the source disjointification to the image pieces. -/
theorem pairwiseDisjoint_image_disjointifyCover_of_injOn
    {X Y : Type*} (f : X → Y) (U : ℕ → Set X)
    (hf : (⋃ k, U k).InjOn f) :
    Pairwise (Function.onFun Disjoint (fun n => f '' disjointifyCover U n)) := by
  intro n m hnm
  refine Set.disjoint_left.2 ?_
  intro y hyn hym
  rcases hyn with ⟨x, hx, hxy⟩
  rcases hym with ⟨z, hz, hzy⟩
  have hxUnion : x ∈ ⋃ k, U k := by
    exact Set.mem_iUnion.2 ⟨n, hx.1⟩
  have hzUnion : z ∈ ⋃ k, U k := by
    exact Set.mem_iUnion.2 ⟨m, hz.1⟩
  have hxz : x = z := hf hxUnion hzUnion (hxy.trans hzy.symm)
  subst z
  exact Set.disjoint_left.1 (pairwiseDisjoint_disjointifyCover U hnm) hx hz

/-- Composing the preceding image disjointness with owner containment gives
    the repeated-label fibre measure budget for transported pieces. -/
theorem tsum_measure_image_disjointifyCover_fiber_le_owner_region
    {α Y ι : Type*} [MeasurableSpace α] [MeasurableSpace Y] [Countable ι]
    (μ : Measure Y) (f : α → Y) (U : ℕ → Set α)
    (label : ℕ → ι) (ownerRegion : ι → Set Y)
    (hf : (⋃ k, U k).InjOn f)
    (hmeas : ∀ n, MeasurableSet (f '' disjointifyCover U n))
    (hsub : ∀ n, f '' disjointifyCover U n ⊆ ownerRegion (label n)) :
    ∀ a, (∑' b : (label ⁻¹' ({a} : Set ι)),
      μ (f '' disjointifyCover U b)) ≤ μ (ownerRegion a) := by
  apply N2DisjointOwnerFiberMeasureBudget20260926.tsum_measure_fiber_le_owner_region
    μ (fun n => f '' disjointifyCover U n) label ownerRegion hmeas
    (pairwiseDisjoint_image_disjointifyCover_of_injOn f U hf) hsub

/-- The transported disjointified pieces cover exactly the image of the
    original cover.  This is an image-side reassembly theorem, not a claim
    that arbitrary physical disjointifications have chart-image form. -/
theorem iUnion_image_disjointifyCover_eq
    {X Y : Type*} (f : X → Y) (U : ℕ → Set X) :
    (⋃ n, f '' disjointifyCover U n) = f '' (⋃ n, U n) := by
  rw [← Set.image_iUnion]
  rw [iUnion_disjointifyCover_eq U]

/-- If the source cover is already an exact source partition and `f` is
    injective, each transported piece is the corresponding image-side
    disjointification and the image union is exact. -/
theorem image_disjointifyCover_eq_image_side_partition
    {X Y : Type*} (f : X → Y) (hf : Function.Injective f)
    (U : ℕ → Set X) (n : ℕ) :
    f '' disjointifyCover U n =
      (f '' U n) \ ⋃ k ∈ (Finset.range n : Set ℕ), f '' U k := by
  exact image_disjointifyCover_eq f hf U n

end
end VPSP.N2DisjointificationImageCharacterization20260926

#print axioms VPSP.N2DisjointificationImageCharacterization20260926.image_disjointifyCover_eq
#print axioms VPSP.N2DisjointificationImageCharacterization20260926.iUnion_image_disjointifyCover_eq
#print axioms VPSP.N2DisjointificationImageCharacterization20260926.image_disjointifyCover_eq_of_injOn
#print axioms VPSP.N2DisjointificationImageCharacterization20260926.pairwiseDisjoint_image_disjointifyCover_of_injOn
#print axioms VPSP.N2DisjointificationImageCharacterization20260926.tsum_measure_image_disjointifyCover_fiber_le_owner_region
