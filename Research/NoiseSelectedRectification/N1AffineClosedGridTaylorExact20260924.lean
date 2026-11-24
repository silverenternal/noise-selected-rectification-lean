import Research.NoiseSelectedRectification.N1AffineIntrinsicMeasureFinitenessFromBudget20260924

/-!
# Exact affine closed-grid Taylor selector

For the literal horizontal affine sheet, the residual is linear.  This file
therefore evaluates the *canonical* closed-grid Taylor choice itself: index
zero, window one, and remainder one.  It deliberately leaves the independent
finite-pivot Cramer scale and normal-Gram evaluation open.
-/

namespace VPSP.N1AffineClosedGridTaylorExact20260924

open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSDerivedLocalGeometry VPSP.P2NSRSClosedGridTaylor
open VPSP.G2_2AffineSheetSkeleton20260923

noncomputable section

/-- The affine residual has identically zero first-order Taylor error. -/
theorem affineSheet_residualTaylorError_eq_zero (x z : Plane) :
    residualTaylorError affineSheetNSRSSkeleton x z = 0 := by
  unfold residualTaylorError NSRSFibreSkeleton.residual
  change affineSheetPlaneForward z - affineSheetPlaneTarget -
    (affineSheetPlaneForward x - affineSheetPlaneTarget) -
      fderiv ℝ affineSheetPlaneForward x (z - x) = 0
  rw [fderiv_affineSheetPlaneForward]
  rw [← affineSheetPlaneForwardLinear_apply z,
    ← affineSheetPlaneForwardLinear_apply x, map_sub]
  abel

/-- Index zero is an actual closed-ball Taylor certificate, globally. -/
theorem affineSheet_isClosedIntegerTaylorCertificate_zero (x : Plane) :
    IsClosedIntegerTaylorCertificate affineSheetNSRSSkeleton x 0 := by
  intro u _hu
  norm_num
  rw [affineSheet_residualTaylorError_eq_zero]
  simp

/-- The least closed-grid index is exactly zero, rather than merely bounded. -/
theorem affineSheet_canonicalClosedTaylorCertificateIndex_eq_zero (x : Plane) :
    canonicalClosedTaylorCertificateIndex affineSheetNSRSSkeleton
      (hasClosedIntegerTaylorCertificates_of_contDiff affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1) x = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply canonicalClosedTaylorCertificateIndex_le_of_certificate _ _ x 0
  exact affineSheet_isClosedIntegerTaylorCertificate_zero x

/-- Hence the literal canonical Taylor window on the affine sheet is one. -/
theorem affineSheet_canonicalClosedTaylorWindow_eq_one (x : Plane) :
    canonicalClosedTaylorWindow affineSheetNSRSSkeleton
      (hasClosedIntegerTaylorCertificates_of_contDiff affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1) x = 1 := by
  unfold canonicalClosedTaylorWindow
  rw [affineSheet_canonicalClosedTaylorCertificateIndex_eq_zero]
  norm_num

/-- Hence the literal canonical Taylor remainder on the affine sheet is one. -/
theorem affineSheet_canonicalClosedTaylorRemainder_eq_one (x : Plane) :
    canonicalClosedTaylorRemainder affineSheetNSRSSkeleton
      (hasClosedIntegerTaylorCertificates_of_contDiff affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1) x = 1 := by
  unfold canonicalClosedTaylorRemainder
  rw [affineSheet_canonicalClosedTaylorCertificateIndex_eq_zero]
  norm_num

end
end VPSP.N1AffineClosedGridTaylorExact20260924

#print axioms VPSP.N1AffineClosedGridTaylorExact20260924.affineSheet_residualTaylorError_eq_zero
#print axioms VPSP.N1AffineClosedGridTaylorExact20260924.affineSheet_isClosedIntegerTaylorCertificate_zero
#print axioms VPSP.N1AffineClosedGridTaylorExact20260924.affineSheet_canonicalClosedTaylorCertificateIndex_eq_zero
#print axioms VPSP.N1AffineClosedGridTaylorExact20260924.affineSheet_canonicalClosedTaylorWindow_eq_one
#print axioms VPSP.N1AffineClosedGridTaylorExact20260924.affineSheet_canonicalClosedTaylorRemainder_eq_one
