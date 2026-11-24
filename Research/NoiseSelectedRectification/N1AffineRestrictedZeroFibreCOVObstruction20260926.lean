import Research.NoiseSelectedRectification.N1AffineRelativeBallZeroFibreMeasureObstruction20260926

/-!
# Restricted zero-fibre COV obstruction

A corrected affine cell is an ambient volume-with-density measure on `Plane`.
Consequently every restriction to the canonical zero fibre vanishes.  This
file exposes the restriction statement and its exact COV consequence: a
subsetwise COV identity on a selected set whose physical preimage lies in the
zero fibre can hold only when the corresponding live selected mass vanishes.
The result is intentionally an obstruction; it does not identify the
intrinsic Hausdorff measure with the ambient corrected measure.
-/
namespace VPSP.N1AffineRestrictedZeroFibreCOVObstruction20260926

open Set MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1AffineAllChildLiveMeasureCOV20260924
open VPSP.N1AffineRelativeBallZeroFibreMeasureObstruction20260926
open VPSP.P2NSRSGaussianPriorCompatibility

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- The ambient corrected measure has zero restriction to the canonical fibre. -/
theorem correctedExplicitCellMeasure_restrict_zeroFibre
    {q : ℕ} (P : AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :
    (P.correctedExplicitCellMeasure prior epsilon).restrict
      affineSheetNSRSSkeleton.zeroFibre = 0 := by
  exact Measure.restrict_zero_set
    (correctedExplicitCellMeasure_zeroFibre P prior epsilon)

/-- Any physical subset contained in the zero fibre has zero corrected mass. -/
theorem correctedExplicitCellMeasure_zero_of_subset_zeroFibre
    {q : ℕ} (P : AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) {S : Set P.SelectedProductSpace}
    (hS : P.physicalToSelected ⁻¹' S ⊆ affineSheetNSRSSkeleton.zeroFibre) :
    P.correctedExplicitCellMeasure prior epsilon
      (P.physicalToSelected ⁻¹' S) = 0 := by
  exact Measure.mono_null hS (correctedExplicitCellMeasure_zeroFibre P prior epsilon)

/-- Under exact subsetwise COV, a selected set supported on the zero fibre
has zero live selected mass. -/
theorem liveSelectedCellMeasure_zero_of_cleared_zeroFibre_preimage
    {q : ℕ} (P : AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ)
    (hCOV : HasAffineAllChildMeasurableSubsetCOV P prior epsilon)
    {S : Set P.SelectedProductSpace} (hSmeas : MeasurableSet S)
    (hS : P.physicalToSelected ⁻¹' S ⊆ affineSheetNSRSSkeleton.zeroFibre) :
    P.liveSelectedCellMeasure prior epsilon S = 0 := by
  rw [← hCOV S hSmeas]
  exact correctedExplicitCellMeasure_zero_of_subset_zeroFibre P prior epsilon hS

end
end VPSP.N1AffineRestrictedZeroFibreCOVObstruction20260926

#print axioms VPSP.N1AffineRestrictedZeroFibreCOVObstruction20260926.correctedExplicitCellMeasure_restrict_zeroFibre
#print axioms VPSP.N1AffineRestrictedZeroFibreCOVObstruction20260926.correctedExplicitCellMeasure_zero_of_subset_zeroFibre
#print axioms VPSP.N1AffineRestrictedZeroFibreCOVObstruction20260926.liveSelectedCellMeasure_zero_of_cleared_zeroFibre_preimage
