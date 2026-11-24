import Research.NoiseSelectedRectification.N2DisjointificationImageCharacterization20260926

/-!
# N2 obstruction: disjointification is not an inverse-chart image operation

The promoted near-level allocation is obtained by disjointifying ambient source
cells.  This file gives a finite, axiom-free countermodel showing that image
and disjointification do not commute without a globally injective chart.  Thus
the square-COV results for the allocated source subcells cannot by themselves
identify their images with a disjointified family of physical chart images.
-/

namespace VPSP.N2DisjointificationImageObstruction20260926

open Set
open VPSP.N2DisjointificationImageCharacterization20260926
open VPSP.P2NSRSCountableOwnershipCover

noncomputable section

/-- A constant chart collapses two disjoint source cells.  At index `1`, the
image of the source disjointification is nonempty, while disjointifying the
image-side family deletes it because the index-`0` image has already occupied
the whole target. -/
theorem exists_noninjective_image_disjointifyCover_neq :
    ∃ (f : Fin 2 → Unit) (U : ℕ → Set (Fin 2)),
      f '' disjointifyCover U 1 ≠
        disjointifyCover (fun k => f '' U k) 1 := by
  let f : Fin 2 → Unit := fun _ => ()
  let U : ℕ → Set (Fin 2) := fun k =>
    if k = 0 then ({(0 : Fin 2)} : Set (Fin 2))
    else if k = 1 then ({(1 : Fin 2)} : Set (Fin 2)) else ∅
  refine ⟨f, U, ?_⟩
  simp [disjointifyCover, U, f]

/-- Any proposed promoted-cell image identification must therefore provide an
explicit injectivity/zero-fibre transport hypothesis (or an equivalent image
certificate); it cannot be inferred from source disjointification alone. -/
theorem image_disjointifyCover_eq_of_injective
    {X Y : Type*} (f : X → Y) (hf : Function.Injective f)
    (U : ℕ → Set X) (n : ℕ) :
    f '' disjointifyCover U n =
      disjointifyCover (fun k => f '' U k) n :=
  image_disjointifyCover_eq f hf U n

end
end VPSP.N2DisjointificationImageObstruction20260926

#print axioms VPSP.N2DisjointificationImageObstruction20260926.exists_noninjective_image_disjointifyCover_neq
#print axioms VPSP.N2DisjointificationImageObstruction20260926.image_disjointifyCover_eq_of_injective
