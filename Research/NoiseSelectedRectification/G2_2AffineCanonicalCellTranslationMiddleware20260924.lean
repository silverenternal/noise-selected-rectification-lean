import Research.NoiseSelectedRectification.G2_2AffineSheetCanonicalNonescapeBridge20260923
import Research.NoiseSelectedRectification.G2_2AffineSheetTranslationAtom20260923

/-!
# Affine canonical-cell translation middleware

Every point of the literal horizontal affine sheet is a horizontal translate
of the literal origin.  Consequently, transport of the complete actual
reciprocal-grid canonical-cell predicate at a fixed grid index converts one
origin certificate into the uniform certificate needed by canonical
near-level nonescape.

The transport premise deliberately mentions the complete
`IsReciprocalGridCanonicalOwnedCOVCell` predicate.  Formula equivariance or
selected-source containment alone is not substituted for that predicate.
-/

namespace VPSP.G2_2AffineCanonicalCellTranslationMiddleware20260924

open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetTranslationAtom20260923
open VPSP.G2_2AffineSheetCanonicalNonescapeBridge20260923
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSCleanStratumCompatibility VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalGridCOV VPSP.P2NSRSCanonicalPhysicalRegion

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- The literal origin of the horizontal affine sheet. -/
def affineSheetOrigin : affineSheetPlaneStratum () :=
  ⟨pairToPlane (0, 0), by
    change (planeToPair (pairToPlane (0, 0))).2 = 0
    rw [planeToPair_pairToPlane]⟩

/-- Horizontal translation restricted to the literal affine sheet. -/
def affineSheetStratumTranslation
    (a : ℝ) (q : affineSheetPlaneStratum ()) : affineSheetPlaneStratum () :=
  ⟨affineSheetHorizontalTranslation a (q : Plane),
    (mem_affineSheetPlaneStratum_horizontalTranslation_iff a (q : Plane)).2 q.property⟩

/-- Every literal affine-sheet point is exactly one horizontal translate of
the literal origin. -/
theorem affineSheetStratumTranslation_origin
    (q : affineSheetPlaneStratum ()) :
    affineSheetStratumTranslation (planeToPair (q : Plane)).1 affineSheetOrigin = q := by
  apply Subtype.ext
  apply (Function.LeftInverse.injective pairToPlane_planeToPair)
  rw [show planeToPair
      (affineSheetStratumTranslation (planeToPair (q : Plane)).1 affineSheetOrigin : Plane) =
        ((planeToPair (affineSheetOrigin : Plane)).1 + (planeToPair (q : Plane)).1,
          (planeToPair (affineSheetOrigin : Plane)).2) by
      exact planeToPair_affineSheetHorizontalTranslation _ _]
  rw [show planeToPair (affineSheetOrigin : Plane) = (0, 0) by
    exact planeToPair_pairToPlane (0, 0)]
  change ((0 : ℝ) + (planeToPair (q : Plane)).1, (0 : ℝ)) = planeToPair (q : Plane)
  have hq : (planeToPair (q : Plane)).2 = 0 := q.property
  exact Prod.ext (by simp) hq.symm

/-- The exact missing producer interface: horizontal translation preserves
the complete actual canonical COV certificate without changing its grid
index. -/
def HasAffineReciprocalGridCertificateTransport : Prop :=
  ∀ (n : ℕ) (q : affineSheetPlaneStratum ()) (a : ℝ),
    IsReciprocalGridCanonicalOwnedCOVCell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility () q n →
      IsReciprocalGridCanonicalOwnedCOVCell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility ()
          (affineSheetStratumTranslation a q) n

/-- One pointwise certificate at the origin, transported with its literal
grid index, supplies one uniform certificate over the whole noncompact sheet.
-/
theorem exists_uniform_reciprocalGridCertificate_of_transport
    (htransport : HasAffineReciprocalGridCertificateTransport) :
    ∃ n : ℕ, ∀ q : affineSheetPlaneStratum (),
      IsReciprocalGridCanonicalOwnedCOVCell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility () q n := by
  obtain ⟨n, hn⟩ := exists_reciprocalGridCanonicalOwnedCOVCell
    affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership () affineSheetOrigin
  refine ⟨n, ?_⟩
  intro q
  have hq := htransport n affineSheetOrigin (planeToPair (q : Plane)).1 hn
  rw [affineSheetStratumTranslation_origin q] at hq
  exact hq

/-- Complete horizontal transport of actual reciprocal-grid certificates
closes the actual canonical near-level nonescape predicate. -/
theorem affineSheet_hasCanonicalNearLevelNonescape_of_certificateTransport
    (htransport : HasAffineReciprocalGridCertificateTransport) :
    HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership := by
  obtain ⟨n, hn⟩ := exists_uniform_reciprocalGridCertificate_of_transport htransport
  exact affineSheet_hasCanonicalNearLevelNonescape_of_uniform_grid n hn

end
end VPSP.G2_2AffineCanonicalCellTranslationMiddleware20260924

#print axioms VPSP.G2_2AffineCanonicalCellTranslationMiddleware20260924.affineSheetStratumTranslation_origin
#print axioms VPSP.G2_2AffineCanonicalCellTranslationMiddleware20260924.exists_uniform_reciprocalGridCertificate_of_transport
#print axioms VPSP.G2_2AffineCanonicalCellTranslationMiddleware20260924.affineSheet_hasCanonicalNearLevelNonescape_of_certificateTransport
