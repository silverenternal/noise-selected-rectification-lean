import Research.NoiseSelectedRectification.R4BranchAdaptedCanonicalGeometryAtom

/-!
# Coalescing-contact Voronoi half-space atom

For a positive separation, the nearest-contact selector has an exact affine
description: the zero contact owns the half-space `y ≤ l/2`, while the second
contact owns its strict complement.  This is a pointwise scalar identity only;
it does not assert any integral, asymptotic, or posterior statement.
-/

namespace VPSP.R4CoalescingVoronoiHalfspaceAtom

open VPSP.R4BranchAdaptedCanonicalGeometryAtom

noncomputable section

theorem left_branch_iff_halfspace {l y : ℝ} (hl : 0 < l) :
    |y| ≤ |y - l| ↔ y ≤ l / 2 := by
  constructor
  · intro h
    have hs : y ^ 2 ≤ (y - l) ^ 2 := by
      have := (sq_le_sq₀ (abs_nonneg y) (abs_nonneg (y - l))).mpr h
      simpa [sq_abs] using this
    nlinarith
  · intro h
    have hs : y ^ 2 ≤ (y - l) ^ 2 := by
      nlinarith
    have habs : |y| ≤ |y - l| := by
      have := (sq_le_sq₀ (abs_nonneg y) (abs_nonneg (y - l))).mp
        (by simpa [sq_abs] using hs)
      exact this
    exact habs

theorem right_branch_iff_halfspace {l y : ℝ} (hl : 0 < l) :
    |y - l| < |y| ↔ l / 2 < y := by
  constructor
  · intro h
    have hn : ¬ |y| ≤ |y - l| := not_le.mpr h
    have hn' : ¬ y ≤ l / 2 := by
      intro hy
      exact hn ((left_branch_iff_halfspace hl).mpr hy)
    exact lt_of_not_ge hn'
  · intro h
    have hn : ¬ y ≤ l / 2 := not_le.mpr h
    have hn' : ¬ |y| ≤ |y - l| := by
      intro hy
      exact hn ((left_branch_iff_halfspace hl).mp hy)
    exact lt_of_not_ge hn'

theorem nearestContact_eq_zero_iff_halfspace {l y : ℝ} (hl : 0 < l) :
    nearestContact l y = 0 ↔ y ≤ l / 2 := by
  unfold nearestContact
  split_ifs with h
  · constructor
    · intro _
      exact (left_branch_iff_halfspace hl).mp h
    · intro _
      rfl
  · constructor
    · intro heq
      exfalso
      apply (ne_of_gt hl)
      exact heq
    · intro hy
      exact False.elim (h ((left_branch_iff_halfspace hl).mpr hy))

theorem nearestContact_eq_second_iff_halfspace {l y : ℝ} (hl : 0 < l) :
    nearestContact l y = l ↔ l / 2 < y := by
  unfold nearestContact
  split_ifs with h
  · constructor
    · intro heq
      exfalso
      apply (ne_of_gt hl)
      exact heq.symm
    · intro hy
      exact False.elim ((not_lt_of_ge h) ((right_branch_iff_halfspace hl).mpr hy))
  · constructor
    · intro _
      exact (right_branch_iff_halfspace hl).mp (lt_of_not_ge h)
    · intro _
      rfl

end
end VPSP.R4CoalescingVoronoiHalfspaceAtom

#print axioms VPSP.R4CoalescingVoronoiHalfspaceAtom.left_branch_iff_halfspace
#print axioms VPSP.R4CoalescingVoronoiHalfspaceAtom.right_branch_iff_halfspace
#print axioms VPSP.R4CoalescingVoronoiHalfspaceAtom.nearestContact_eq_zero_iff_halfspace
#print axioms VPSP.R4CoalescingVoronoiHalfspaceAtom.nearestContact_eq_second_iff_halfspace
