import Mathlib
import Research.NoiseSelectedRectification.R4CompactPositiveSeparationUniformRatio20260924
import Research.NoiseSelectedRectification.R4LargePositiveSeparationUniformRatio20260924

/-!
# Positive-separation uniform ratio assembly for the R4 kernel

This module performs one exact case assembly already supplied by its imports.
It is restricted to `L ≥ 0`: compact separations use the literal compact
nearest-contact envelope, and `L ≥ 2` uses the two-root scale estimate.
It neither transports negative separations nor states manuscript display (13).
-/

namespace VPSP.R4PositiveSeparationUniformRatio20260924

noncomputable section

open MeasureTheory Set
open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924
open VPSP.R4BranchAdaptedCanonicalGeometryAtom
open VPSP.R4BranchAdaptedTwoRootHLowerBoundAtom20260924
open VPSP.R4CompactPositiveSeparationHLowerBound20260924
open VPSP.R4CompactSeparationEnvelopeIntegrability20260924
open VPSP.R4CompactPositiveSeparationUniformRatio20260924
open VPSP.R4LargePositiveSeparationUniformRatio20260924

/-- The fixed compact-separation ratio bound. -/
def compactPositiveUniformConstant (m n : ℕ) (α : ℝ) : ℝ :=
  (∫ y : ℝ, compactEnvelope m n α y) / compactHFloor n

/-- The fixed large-positive-separation ratio bound. -/
def largePositiveUniformConstant (m n : ℕ) (α : ℝ) : ℝ :=
  leftProfileConstant m n α / leftRootConstant n +
    rightProfileConstant m n α / rightRootConstant m

/-- A single uniform bound for every nonnegative separation.  The shared
endpoint `L = 2` is deliberately admitted by either verified case. -/
theorem normalized_twoContactDistance_rpow_mul_h_le_positiveUniformConstant
    {m n : ℕ} {α L : ℝ} (hm : 0 < m) (hn : 0 < n) (hα : 0 ≤ α)
    (hL0 : 0 ≤ L) :
    (∫ y : ℝ, twoContactDistance L y ^ α * h m n L y) / H m n L ≤
      max (compactPositiveUniformConstant m n α)
        (largePositiveUniformConstant m n α) := by
  rcases le_total L 2 with hcompact | hlarge
  · have hratio := normalized_twoContactDistance_rpow_mul_h_le_compactEnvelope_ratio
      (m := m) (n := n) (α := α) (L := L) hm hn hα hL0 hcompact
    exact hratio.trans (le_max_left _ _)
  · have hratio := normalized_weightedMoment_le_largePositiveUniformConstant
      (m := m) (n := n) (α := α) (L := L) hm hn hlarge hα
    exact hratio.trans (le_max_right _ _)

#print axioms normalized_twoContactDistance_rpow_mul_h_le_positiveUniformConstant

end

end VPSP.R4PositiveSeparationUniformRatio20260924
