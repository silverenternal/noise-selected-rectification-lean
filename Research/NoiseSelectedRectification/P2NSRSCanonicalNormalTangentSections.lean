import Research.NoiseSelectedRectification.P2NSRSCanonicalBorelSubcellCOV

/-!
# Borel normal/tangent sections of canonical NSR-S subcells

An allocated canonical cell is an arbitrary Borel subcell of a square COV
source.  This file records the product-measurability information which remains
available after that restriction.  In particular every fixed normal-coordinate
section is Borel in the tangent variable, and the base normal section recognizes
the literal target fibre.  These are prerequisites for relative Fubini; they
are not a coarea formula and do not compare ambient volume with Hausdorff slice
charge.
-/

namespace VPSP.P2NSRSCanonicalNormalTangentSections

open MeasureTheory Set
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSCleanStratumCompatibility VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2NSRSCanonicalCellCover
open VPSP.P2NSRSCanonicalBorelSubcellCOV

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- The actual product-coordinate representative of a Borel subcell.  It is
the pullback of its nonlinear COV image through the canonical ambientization. -/
def canonicalOwnedCoordinateSubcell
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d) (cell : Set (NSRSAmbient d)) :
    Set ((fderiv ℝ data.forward x).toLinearMap.range ×
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) :=
  (canonicalTargetToAmbient data hclean x) ⁻¹'
    (localCOVCellChart data hclean x (canonicalTargetToAmbient data hclean x) '' cell)

/-- The tangent section at one fixed normal coordinate. -/
def canonicalOwnedTangentSection
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (a : (fderiv ℝ data.forward x).toLinearMap.range)
    (cell : Set (NSRSAmbient d)) :
    Set ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) :=
  {t | (a, t) ∈ canonicalOwnedCoordinateSubcell data hclean x cell}

/-- A Borel physical subcell has a Borel representative in the canonical
normal/tangent product. -/
theorem measurableSet_canonicalOwnedCoordinateSubcell
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (x : data.stratum alpha) (r c : ℝ)
    (hcertificate : IsCanonicalOwnedCOVCell data hclean alpha x r c)
    {cell : Set (NSRSAmbient d)}
    (hcell : MeasurableSet cell)
    (hsub : cell ⊆ localCOVCellSource (x : NSRSAmbient d) r) :
    MeasurableSet (canonicalOwnedCoordinateSubcell data hclean (x : NSRSAmbient d) cell) := by
  exact (measurableSet_canonicalOwnedCOVCellChart_image_of_subset
    data hclean howner alpha x r c hcertificate hcell hsub).preimage
      (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)).continuous.measurable

/-- Every fixed normal-coordinate section of a Borel canonical subcell is
Borel in its tangent variable.  This is the measurable-section input needed
before applying a product Fubini theorem. -/
theorem measurableSet_canonicalOwnedTangentSection
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (x : data.stratum alpha) (r c : ℝ)
    (hcertificate : IsCanonicalOwnedCOVCell data hclean alpha x r c)
    (a : (fderiv ℝ data.forward (x : NSRSAmbient d)).toLinearMap.range)
    {cell : Set (NSRSAmbient d)}
    (hcell : MeasurableSet cell)
    (hsub : cell ⊆ localCOVCellSource (x : NSRSAmbient d) r) :
    MeasurableSet (canonicalOwnedTangentSection data hclean (x : NSRSAmbient d) a cell) := by
  exact (measurableSet_canonicalOwnedCoordinateSubcell
    data hclean howner alpha x r c hcertificate hcell hsub).preimage
      (measurable_const.prodMk measurable_id)

/-- Membership in a coordinate subcell is exactly represented by a point in
the original physical subcell. -/
theorem mem_canonicalOwnedCoordinateSubcell_iff
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (cell : Set (NSRSAmbient d))
    (p : (fderiv ℝ data.forward x).toLinearMap.range ×
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) :
    p ∈ canonicalOwnedCoordinateSubcell data hclean x cell ↔
      ∃ z ∈ cell,
        localCOVCellChart data hclean x (canonicalTargetToAmbient data hclean x) z =
          canonicalTargetToAmbient data hclean x p := by
  rfl

/-- On the base normal coordinate, a canonical tangent section has an exact
literal-fibre witness.  The source-subcell hypothesis is essential: ownership
only identifies `forward = target` inside the selected COV source. -/
theorem mem_base_canonicalOwnedTangentSection_iff
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (_howner : HasLocalStratumOwnership data)
    (alpha : ι) (x : data.stratum alpha) (r c : ℝ)
    (hcertificate : IsCanonicalOwnedCOVCell data hclean alpha x r c)
    {cell : Set (NSRSAmbient d)}
    (hsub : cell ⊆ localCOVCellSource (x : NSRSAmbient d) r)
    (t : (fderiv ℝ (derivativeRangeResidual data.forward (x : NSRSAmbient d))
      (x : NSRSAmbient d)).toLinearMap.ker) :
    t ∈ canonicalOwnedTangentSection data hclean (x : NSRSAmbient d)
      (derivativeRangeProjection (fderiv ℝ data.forward (x : NSRSAmbient d))
        (data.forward (x : NSRSAmbient d))) cell ↔
      ∃ z ∈ cell, data.forward z = data.target ∧
        (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)).symm
          (localCOVCellChart data hclean (x : NSRSAmbient d)
            (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)) z) =
          (derivativeRangeProjection (fderiv ℝ data.forward (x : NSRSAmbient d))
            (data.forward (x : NSRSAmbient d)), t) := by
  rcases hcertificate with ⟨_, _, _, _, _, _, _, _, _, hslice, hforward⟩
  constructor
  · rintro h
    rcases h with ⟨z, hzcell, hchart⟩
    refine ⟨z, hzcell, ?_, ?_⟩
    · apply hforward z (hsub hzcell) |>.mpr
      apply hslice z (hsub hzcell) |>.mpr
      have hsymm := congrArg (canonicalTargetToAmbient data hclean
        (x : NSRSAmbient d)).symm hchart
      have hfst :
          (rankSelectedOrthogonalProductChart data.forward
            (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) z).1 =
            derivativeRangeProjection (fderiv ℝ data.forward (x : NSRSAmbient d))
              (data.forward (x : NSRSAmbient d)) := by
        rw [rankSelectedOrthogonalProductChart_fst]
        rw [← canonicalOwnedCellChart_targetCoordinate_fst data hclean alpha x z]
        simpa using congrArg Prod.fst hsymm
      simpa only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true] using hfst
    · have hsymm := congrArg (canonicalTargetToAmbient data hclean
        (x : NSRSAmbient d)).symm hchart
      simpa using hsymm
  · rintro ⟨z, hzcell, _hzforward, hcoord⟩
    exact ⟨z, hzcell, by
      rw [← hcoord]
      exact ((canonicalTargetToAmbient data hclean (x : NSRSAmbient d)).apply_symm_apply _).symm⟩

end
end VPSP.P2NSRSCanonicalNormalTangentSections

#print axioms VPSP.P2NSRSCanonicalNormalTangentSections.measurableSet_canonicalOwnedCoordinateSubcell
#print axioms VPSP.P2NSRSCanonicalNormalTangentSections.measurableSet_canonicalOwnedTangentSection
#print axioms VPSP.P2NSRSCanonicalNormalTangentSections.mem_base_canonicalOwnedTangentSection_iff
