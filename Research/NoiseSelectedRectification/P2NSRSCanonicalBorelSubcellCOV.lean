import Research.NoiseSelectedRectification.P2NSRSCanonicalCellCover
import Research.NoiseSelectedRectification.P1FiniteDimensionalTubeJacobian

/-!
# Borel-subcell square COV for canonical NSR-S cells

The disjoint canonical allocation is a Borel *subcell* of a named local COV
source, rather than that source itself.  This module records exactly what
survives that restriction: its literal nonlinear image is Borel and the
ambient Lebesgue integral obeys the actual square-Jacobian formula.  Neither
statement is a Hausdorff slice formula or a relative coarea comparison.
-/

namespace VPSP.P2NSRSCanonicalBorelSubcellCOV

open MeasureTheory Set
open VPSP.P1FiniteDimensionalTubeJacobian
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSCleanStratumCompatibility VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2NSRSCanonicalCellCover

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- A Borel source subcell of one canonical COV cell has a Borel image under
the actual nonlinear chart.  This applies in particular to an allocated
`disjointifyCover` cell once its named owner source is fixed. -/
theorem measurableSet_canonicalOwnedCOVCellChart_image_of_subset
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (_howner : HasLocalStratumOwnership data)
    (alpha : ι) (x : data.stratum alpha) (r c : ℝ)
    (hcertificate : IsCanonicalOwnedCOVCell data hclean alpha x r c)
    {cell : Set (NSRSAmbient d)}
    (hcell : MeasurableSet cell)
    (hsub : cell ⊆ localCOVCellSource (x : NSRSAmbient d) r) :
    MeasurableSet
      (localCOVCellChart data hclean (x : NSRSAmbient d)
        (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)) '' cell) := by
  have hsource := hcertificate.2.2.1
  exact measurable_image_of_fderivWithin hcell
    (fun z hz => localCOVCell_hasFDerivWithinAt data hclean (x : NSRSAmbient d) z
      (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)) cell)
    (localCOVCellChart_injOn_of_source_subset data hclean (x : NSRSAmbient d)
      (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)) cell
      (hsub.trans hsource))

/-- The actual square change-of-variables formula persists on every Borel
subcell of a canonical owned COV source.  Its determinant remains the ambient
chart determinant; a relative Hausdorff/coarea restriction is still a
separate G2-2 obligation. -/
theorem integralOn_canonicalOwnedCOVCellChart_image_eq_integralOn_actualDerivative_of_subset
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (_howner : HasLocalStratumOwnership data)
    (alpha : ι) (x : data.stratum alpha) (r c : ℝ)
    (hcertificate : IsCanonicalOwnedCOVCell data hclean alpha x r c)
    {cell : Set (NSRSAmbient d)}
    (hcell : MeasurableSet cell)
    (hsub : cell ⊆ localCOVCellSource (x : NSRSAmbient d) r)
    (g : NSRSAmbient d → ℝ) :
    ∫ w in localCOVCellChart data hclean (x : NSRSAmbient d)
        (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)) '' cell, g w =
      ∫ z in cell,
        |(localCOVCellDerivative data hclean (x : NSRSAmbient d)
          (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)) z).det| *
          g (localCOVCellChart data hclean (x : NSRSAmbient d)
            (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)) z) := by
  have hsource := hcertificate.2.2.1
  exact integralOn_image_eq_integralOn_abs_det_fderiv_mul
    (localCOVCellChart data hclean (x : NSRSAmbient d)
      (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)))
    (localCOVCellDerivative data hclean (x : NSRSAmbient d)
      (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)))
    cell hcell
    (fun z hz => localCOVCell_hasFDerivWithinAt data hclean (x : NSRSAmbient d) z
      (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)) cell)
    (localCOVCellChart_injOn_of_source_subset data hclean (x : NSRSAmbient d)
      (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)) cell
      (hsub.trans hsource)) g

end
end VPSP.P2NSRSCanonicalBorelSubcellCOV

#print axioms VPSP.P2NSRSCanonicalBorelSubcellCOV.measurableSet_canonicalOwnedCOVCellChart_image_of_subset
#print axioms VPSP.P2NSRSCanonicalBorelSubcellCOV.integralOn_canonicalOwnedCOVCellChart_image_eq_integralOn_actualDerivative_of_subset
