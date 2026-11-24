import Research.NoiseSelectedRectification.P2NSRSCountableOwnershipCover

/-!
# Disjointification can destroy local ambient interior

The least-index Borel allocation used by the canonical and refined NSR-S
covers is not an open allocation.  This elementary concrete example isolates
the exact issue: a point can belong to its disjointified child while every
ambient ball about it meets an earlier parent source and hence leaves that
child.
-/

namespace VPSP.G2_2DisjointificationInteriorObstruction20260923

open Filter Metric Set Topology
open VPSP.P2NSRSCountableOwnershipCover

noncomputable section

/-- Two open intervals already make the second least-index child contain its
right-hand boundary point without containing any neighbourhood there. -/
def overlappingOpenCover : ℕ → Set ℝ
  | 0 => Set.Ioo (-1) 1
  | 1 => Set.Ioo 0 2
  | _ + 2 => ∅

/-- The boundary point `1` belongs to the second disjointified child. -/
theorem one_mem_second_disjointifiedChild :
    (1 : ℝ) ∈ disjointifyCover overlappingOpenCover 1 := by
  constructor
  · change (1 : ℝ) ∈ Set.Ioo 0 2
    norm_num
  · intro h
    rcases Set.mem_iUnion.mp h with ⟨k, hk⟩
    rcases Set.mem_iUnion.mp hk with ⟨hklt, hkU⟩
    have hk : k = 0 := by
      simpa using (Finset.mem_range.mp hklt)
    subst k
    norm_num [overlappingOpenCover] at hkU

/-- Despite membership, no positive ambient ball about `1` is contained in
that second child.  Thus openness of the parent cover and pointwise coverage
do not provide the interior hypothesis required by the positive-charge route.
-/
theorem no_ball_subset_second_disjointifiedChild_at_one :
    ¬ ∃ r : ℝ, 0 < r ∧
      Metric.ball (1 : ℝ) r ⊆ disjointifyCover overlappingOpenCover 1 := by
  rintro ⟨r, hr, hsub⟩
  let y : ℝ := 1 - min (r / 2) (1 / 2)
  have hminpos : 0 < min (r / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  have hminle : min (r / 2) (1 / 2) ≤ r / 2 := min_le_left _ _
  have hminhalf : min (r / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hyball : y ∈ Metric.ball (1 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq]
    dsimp [y]
    rw [abs_of_nonpos]
    · linarith
    · linarith
  have hyfirst : y ∈ overlappingOpenCover 0 := by
    change (-1 : ℝ) < y ∧ y < 1
    dsimp [y]
    constructor <;> linarith
  have hysecond : y ∈ overlappingOpenCover 1 := by
    change (0 : ℝ) < y ∧ y < 2
    dsimp [y]
    constructor <;> linarith
  have hychild := hsub hyball
  exact hychild.2 (by
    refine Set.mem_iUnion.2 ⟨0, ?_⟩
    refine Set.mem_iUnion.2 ⟨by simp, hyfirst⟩)

end
end VPSP.G2_2DisjointificationInteriorObstruction20260923

#print axioms VPSP.G2_2DisjointificationInteriorObstruction20260923.one_mem_second_disjointifiedChild
#print axioms VPSP.G2_2DisjointificationInteriorObstruction20260923.no_ball_subset_second_disjointifiedChild_at_one
