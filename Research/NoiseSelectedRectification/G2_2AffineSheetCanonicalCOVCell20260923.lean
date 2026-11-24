import Research.NoiseSelectedRectification.G2_2AffineSheetSkeleton20260923
import Research.NoiseSelectedRectification.P2NSRSCanonicalCellCover

/-!
# Canonical local COV cells on the affine-sheet calibration

This file instantiates the existing canonical owned-cell construction at each
literal point of the Euclidean affine sheet.  It deliberately records only a
local Borel source and its actual source containment.  It contains neither a
global allocation nor a normal-tube/tail estimate.
-/

namespace VPSP.G2_2AffineSheetCanonicalCOVCell20260923

open Set Topology
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSCanonicalCellCover

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- At every literal affine-sheet point, the generic local theorem supplies
an owned COV certificate.  The result is specialized to the affine residual,
so callers no longer need to transport its clean/ownership hypotheses. -/
theorem exists_affineSheet_canonicalOwnedCOVCell
    (x : affineSheetPlaneStratum ()) :
    ∃ r c : ℝ,
      IsCanonicalOwnedCOVCell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility () x r c := by
  exact exists_canonicalOwnedCOVCell affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership () x

/-- A canonical affine-sheet cell can be used itself as a Borel physical
subcell.  This is the minimal source-containment certificate required by
cell-level COV consumers; it does not identify a product-coordinate image. -/
theorem exists_affineSheet_borel_source_subcell
    (x : affineSheetPlaneStratum ()) :
    ∃ r c : ℝ, ∃ cell : Set Plane,
      IsCanonicalOwnedCOVCell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility () x r c ∧
      MeasurableSet cell ∧
      cell ⊆ localCOVCellSource (x : Plane) r ∧
      (x : Plane) ∈ cell := by
  rcases exists_affineSheet_canonicalOwnedCOVCell x with ⟨r, c, hcert⟩
  refine ⟨r, c, localCOVCellSource (x : Plane) r, hcert, ?_, Set.Subset.rfl, ?_⟩
  · exact localCOVCellSource_measurable _ _
  · exact Metric.mem_ball_self hcert.1

/-- The selected source retains the exact literal affine-sheet ownership
equation throughout the cell. -/
theorem affineSheet_borel_source_subcell_recognizes_zeroFibre
    (x : affineSheetPlaneStratum ()) :
    ∃ r c : ℝ, ∃ cell : Set Plane,
      IsCanonicalOwnedCOVCell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility () x r c ∧
      MeasurableSet cell ∧
      cell ⊆ localCOVCellSource (x : Plane) r ∧
      (∀ z ∈ cell,
        affineSheetNSRSSkeleton.forward z = affineSheetNSRSSkeleton.target ↔
          z ∈ affineSheetPlaneStratum ()) := by
  rcases exists_affineSheet_borel_source_subcell x with
    ⟨r, c, cell, hcert, hmeas, hsub, hx⟩
  refine ⟨r, c, cell, hcert, hmeas, hsub, ?_⟩
  intro z hz
  exact hcert.2.2.2.2.2.2.2.2.2.2 z (hsub hz)

end

end VPSP.G2_2AffineSheetCanonicalCOVCell20260923

#print axioms VPSP.G2_2AffineSheetCanonicalCOVCell20260923.exists_affineSheet_canonicalOwnedCOVCell
#print axioms VPSP.G2_2AffineSheetCanonicalCOVCell20260923.exists_affineSheet_borel_source_subcell
#print axioms VPSP.G2_2AffineSheetCanonicalCOVCell20260923.affineSheet_borel_source_subcell_recognizes_zeroFibre
