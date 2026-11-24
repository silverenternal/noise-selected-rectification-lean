import Research.NoiseSelectedRectification.P2NSRSFixedSourceCommonWindow

/-!
# Local fixed-source common-window rewrite

This is the pointwise `Set.piecewise` rewrite used after instantiating a
derived fixed-source common window with its chart inverse and actual zero-slice
equality.  It makes no Borel-pullback, image, area, or whole-fibre claim.
-/

namespace VPSP.P2NSRSFixedSourceWindowBorelPullback

open Set

/-- A local inverse equality at an explicitly witnessed window coordinate
survives extension by `Set.piecewise`.  In the fixed-source common-window
application, `localInverse` is the topological chart inverse and `actual` is
the actual Euclidean zero slice at the same coordinate. -/
theorem fixedSourceWindow_piecewise_localInverse_eq_actual
    {Y X : Type*}
    (C : Set Y) [DecidablePred (fun y => y ∈ C)] (localInverse : Y → X) (fallback : Y → X)
    (q : Y) (ht : q ∈ C) (actual : X)
    (hslice : actual = localInverse q) :
    C.piecewise localInverse fallback q = actual := by
  simp only [Set.piecewise, if_pos ht]
  exact hslice.symm

end VPSP.P2NSRSFixedSourceWindowBorelPullback

#print axioms VPSP.P2NSRSFixedSourceWindowBorelPullback.fixedSourceWindow_piecewise_localInverse_eq_actual
