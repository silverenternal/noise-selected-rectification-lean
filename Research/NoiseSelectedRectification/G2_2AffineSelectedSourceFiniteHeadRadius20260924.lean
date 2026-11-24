import Research.NoiseSelectedRectification.G2_2AffineSelectedSourceLocalBall20260924

/-!
# Finite-head radius for affine selected strict-IFT sources

A finite family of literal affine-sheet centres admits one positive lower
radius for the actual strict-IFT source selected at each member.  This is a
finite-infimum consequence of the verified pointwise local-ball theorem.  It
does not treat the noncompact full sheet as finite or infer any translation
naturality.
-/

namespace VPSP.G2_2AffineSelectedSourceFiniteHeadRadius20260924

open Set Metric Topology
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSelectedSourceLocalBall20260924
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P1CleanStratumLocalGeometry

noncomputable section


private theorem affineSheet_contDiff : ContDiff ℝ 1 affineSheetPlaneForward :=
  affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)

/-- A finite literal sheet head has a common positive radius contained in the
actual selected source at every member.  The source remains centre-dependent;
only the lower radius is shared. -/
theorem exists_affineSheet_selectedSource_common_ball_finset
    (head : Finset ↥(affineSheetPlaneStratum ())) :
    ∃ r : ℝ, 0 < r ∧ ∀ q ∈ head, Metric.ball (q : G2_2AffineSheetSkeleton20260923.Plane) r ⊆
      (rankSelectedOrthogonalProductChart affineSheetPlaneForward
        affineSheet_contDiff (q : G2_2AffineSheetSkeleton20260923.Plane)).source := by
  by_cases hhead : head.Nonempty
  · choose radius hradius hsource using exists_affineSheet_selectedSource_ball
    let r := head.inf' hhead radius
    have hr : 0 < r := by
      exact (Finset.lt_inf'_iff _).mpr fun q _hq => hradius q
    refine ⟨r, hr, ?_⟩
    intro q hq
    exact (ball_subset_ball (Finset.inf'_le _ hq)).trans (hsource q)
  · refine ⟨1, by norm_num, ?_⟩
    intro q hq
    exact False.elim (hhead ⟨q, hq⟩)

end
end VPSP.G2_2AffineSelectedSourceFiniteHeadRadius20260924

#print axioms VPSP.G2_2AffineSelectedSourceFiniteHeadRadius20260924.exists_affineSheet_selectedSource_common_ball_finset
