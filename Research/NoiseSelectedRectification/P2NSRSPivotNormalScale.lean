import Research.NoiseSelectedRectification.P2NSRSDerivedNormalScale
import Research.NoiseSelectedRectification.P1CleanStratumBorelPivotAtlas

/-!
# Borel finite-minor ingredients for the NSR-S normal scale

The legacy normal lower scale is analytically sound but is expressed through
a pointwise inverse equivalence.  This module begins its replacement with
objects that have fixed finite coordinates on every Borel pivot-pattern cell.
It intentionally stops before claiming a variable-rank pseudoinverse is
measurable: the next node must use the positive determinant of the fixed Gram
matrix and an explicit adjugate/determinant formula.
-/

namespace VPSP.P2NSRSPivotNormalScale

open VPSP.P1CleanStratumBorelPivotAtlas
open VPSP.P2NSRSFibreSkeleton

noncomputable section

/-- The derivative applied to one member of a fixed pivot-pattern normal
frame.  The frame is globally Borel, while its geometric normal-frame role is
asserted only on the corresponding pivot cell. -/
def pivotDerivativeCoordinate {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (i : {j : Fin m // j ∈ I}) (x : NSRSAmbient d) : NSRSAmbient m :=
  fderiv ℝ f x (pivotNormalFrame f I x i)

/-- A fixed-coordinate Gram entry for the derivative on a pivot cell. -/
def pivotDerivativeGramEntry {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (i j : {k : Fin m // k ∈ I}) (x : NSRSAmbient d) : ℝ :=
  inner ℝ (pivotDerivativeCoordinate f I i x) (pivotDerivativeCoordinate f I j x)

/-- The coordinate is Borel under the literal `C²` hypothesis.  This is the
first nontrivial finite-minor fact: it is derived from `DF` and the existing
Borel Gram--Schmidt frame, with no choice of a local inverse. -/
theorem measurable_pivotDerivativeCoordinate {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (hf : ContDiff ℝ 2 f)
    (I : Finset (Fin m)) (i : {j : Fin m // j ∈ I}) :
    Measurable (pivotDerivativeCoordinate f I i) := by
  unfold pivotDerivativeCoordinate pivotNormalFrame
  exact (hf.continuous_fderiv_apply (by norm_num)).measurable.comp
    (measurable_id.prodMk
      (measurable_borelNormalFrame_coordinate f (hf.of_le (by norm_num)) i.1))

/-- Every fixed finite Gram entry is Borel.  This is the measurable input to
the forthcoming determinant/adjugate construction on one pivot cell. -/
theorem measurable_pivotDerivativeGramEntry {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (hf : ContDiff ℝ 2 f)
    (I : Finset (Fin m)) (i j : {k : Fin m // k ∈ I}) :
    Measurable (pivotDerivativeGramEntry f I i j) := by
  unfold pivotDerivativeGramEntry
  exact continuous_inner.measurable.comp
    ((measurable_pivotDerivativeCoordinate f hf I i).prodMk
      (measurable_pivotDerivativeCoordinate f hf I j))

end

end VPSP.P2NSRSPivotNormalScale

#print axioms VPSP.P2NSRSPivotNormalScale.measurable_pivotDerivativeGramEntry
