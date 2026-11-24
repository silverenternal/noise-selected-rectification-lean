import Mathlib

/-!
# N1 fixed-slice compact/Borel atom

This file isolates the topological input needed before applying an injective
fixed-slice area formula.  A closed bounded slice domain in a finite
dimensional Euclidean space is compact; its continuous image is compact and
therefore Borel in a finite-dimensional Hausdorff target.  No coarea or
Hausdorff-density statement is encoded here.
-/

open Set Metric

namespace VPSP.P2N1FixedSliceCompactBorelAtom

noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- The image of a closed ball under a continuous fixed-slice parametrisation
is compact and hence Borel.  This is the exact measurable-domain fact used by
the later injective area-formula node. -/
theorem isCompact_image_closedBall_of_continuous
    (f : E → F) (hf : Continuous f) (c : E) (r : ℝ) (hr : 0 ≤ r) :
    IsCompact (f '' closedBall c r) ∧
      MeasurableSet (f '' closedBall c r) := by
  have hball : IsCompact (closedBall c r) := isCompact_closedBall c r
  have himage : IsCompact (f '' closedBall c r) :=
    hball.image hf
  exact ⟨himage, himage.measurableSet⟩

/-- The same conclusion for a positive-radius slice, matching the canonical
cell convention used in the NSR-S chart files. -/
theorem isCompact_image_closedBall_of_positive_radius
    (f : E → F) (hf : Continuous f) (c : E) {r : ℝ} (hr : 0 < r) :
    IsCompact (f '' closedBall c r) ∧
      MeasurableSet (f '' closedBall c r) :=
  isCompact_image_closedBall_of_continuous f hf c r hr.le

end
end VPSP.P2N1FixedSliceCompactBorelAtom

#print axioms VPSP.P2N1FixedSliceCompactBorelAtom.isCompact_image_closedBall_of_continuous
#print axioms VPSP.P2N1FixedSliceCompactBorelAtom.isCompact_image_closedBall_of_positive_radius
