import Mathlib

/-!
The common-frame summable-charge producer needs disjoint tangent bases.
Disjointness of ambient physical cells cannot supply it when two cell points
have the same tangent projection.  This is a set-theoretic necessity theorem
plus the two-disc disjointification witness.  It makes no claim about the
project's noncomputably selected canonical source balls.
-/

namespace VPSP.N1CommonTangentBaseOverlapObstruction20260927

open Set

theorem projected_collision_forbids_disjoint_bases
    {A T ι : Type*} (C : ι → Set (A × T))
    (i j : ι) (hij : i ≠ j)
    (p q : A × T) (hp : p ∈ C i) (hq : q ∈ C j)
    (ht : p.2 = q.2) :
    ¬ ∃ B : ι → Set T,
      (∀ k, Prod.snd '' C k ⊆ B k) ∧
        Pairwise (Function.onFun Disjoint B) := by
  rintro ⟨B, hbase, hdisj⟩
  have hpi : p.2 ∈ B i := hbase i ⟨p, hp, rfl⟩
  have hqj : q.2 ∈ B j := hbase j ⟨q, hq, rfl⟩
  exact (Set.disjoint_left.mp (hdisj hij)) hpi (ht ▸ hqj)

private def firstDisc : Set (ℝ × ℝ) :=
  {p | (p.1 + (1 / 2 : ℝ)) ^ 2 + p.2 ^ 2 < 1}

private def secondDisc : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2 ^ 2 < 1}

private def laterCell : Set (ℝ × ℝ) := secondDisc \ firstDisc

/-- The earlier disc contains the zero-fibre point at tangent coordinate
zero, while the later disjointified disc retains an off-fibre point directly
above it. Both physical cells are disjoint, but their tangent projections
overlap. Here tangent is the first coordinate, as in the affine example. -/
theorem two_disjoint_disc_cells_have_same_tangent_projection :
    Disjoint firstDisc laterCell ∧
      (0 : ℝ) ∈ Prod.fst '' firstDisc ∩ Prod.fst '' laterCell := by
  constructor
  · exact disjoint_sdiff_right
  · constructor
    · exact ⟨(0, (0 : ℝ)), by norm_num [firstDisc], rfl⟩
    · exact ⟨(0, (9 / 10 : ℝ)), by norm_num [laterCell, secondDisc, firstDisc], rfl⟩

/-- After swapping the normal/tangent product order, the two-disc witness
directly violates the disjoint-base prerequisite of the common-frame
producer even though its ambient cells are disjoint. -/
theorem two_disc_common_tangent_bases_impossible :
    ¬ ∃ B : Bool → Set ℝ,
      (∀ k, Prod.snd '' (if k then Prod.swap '' firstDisc else Prod.swap '' laterCell) ⊆ B k) ∧
        Pairwise (Function.onFun Disjoint B) := by
  apply projected_collision_forbids_disjoint_bases
    (fun k : Bool => if k then Prod.swap '' firstDisc else Prod.swap '' laterCell)
    true false (by decide)
    ((0, (0 : ℝ))) (((9 / 10 : ℝ), (0 : ℝ)))
  · simp only [if_true]
    exact ⟨(0, (0 : ℝ)), by norm_num [firstDisc], rfl⟩
  · exact ⟨(0, (9 / 10 : ℝ)), by norm_num [laterCell, secondDisc, firstDisc], rfl⟩
  · rfl

end VPSP.N1CommonTangentBaseOverlapObstruction20260927

#print axioms VPSP.N1CommonTangentBaseOverlapObstruction20260927.projected_collision_forbids_disjoint_bases
#print axioms VPSP.N1CommonTangentBaseOverlapObstruction20260927.two_disc_common_tangent_bases_impossible
