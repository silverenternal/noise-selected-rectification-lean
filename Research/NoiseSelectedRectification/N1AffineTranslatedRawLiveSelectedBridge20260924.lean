import Research.NoiseSelectedRectification.N1AffineExplicitFibrewiseLocalMass20260924
import Research.NoiseSelectedRectification.G2_2AffineAlignedPhysicalInverseCOV20260924
import Research.NoiseSelectedRectification.P2NSRSCanonicalComplementSuppression
import Research.NoiseSelectedRectification.P2NSRSSourceLocalNormalSectionEstimate

/-!
# Exact boundary between translated raw and live selected affine densities

The global explicit translated weight and the selected strict-IFT inverse-COV
density are different definitions.  This module places them on the exact
aligned cell and records the smallest equality needed to transfer an explicit
mass theorem to the live selected product integral.

The live density here is an unnormalized inverse-COV numerator.  No posterior
normalization is asserted.
-/

namespace VPSP.N1AffineTranslatedRawLiveSelectedBridge20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSSourceLocalNormalSectionEstimate
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineCertifiedNormalTubeChargeClosure20260924
open VPSP.G2_2FrozenHaarGaussianDensityMatch20260923
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineAlignedPhysicalInverseCOV20260924
open VPSP.G2_2AffineExplicitRawCoordinateBridge20260924
open VPSP.N1AffineExplicitFibrewiseLocalMass20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- The exact selected product domain paired with an aligned physical cell. -/
abbrev affineAlignedSelectedProductCell
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :=
  canonicalOwnedCoordinateSubcell affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    (P.R.A.allocation.anchored.center 0 : Plane) P.cell

/-- The exact frozen-Haar pullback of the selected live inverse-COV density. -/
abbrev affineAlignedLiveSelectedProductWeight
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :=
  frozenHaarPulledProductDensity
    (euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward
      (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
      (P.R.A.allocation.anchored.center 0 : Plane))
    (affineAlignedLiveInverseCOVDensity P prior epsilon)

/-- At the identical anchored centre, equality of the two physical weights is
exactly the displayed raw-versus-prior-likelihood scalar equation.  No chart
or Jacobian equality is hidden in this rewrite. -/
theorem affineExplicitWeight_eq_alignedPhysicalWeight_iff
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (z : Plane) :
    affineExplicitFibrewisePhysicalWeight
        (affineAnchoredStratumCenter P.R.A 0) z =
      affineAlignedPhysicalWeight P prior epsilon z ↔
    affineExplicitRawDensity
        (z - (affineAnchoredStratumCenter P.R.A 0 : Plane)) =
      ENNReal.ofReal
        ((prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight z) *
          residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z) := by
  rw [affineExplicitFibrewisePhysicalWeight_eq_translatedRaw]

/-- With the selected inverse-COV equality fixed on the exact same cell and
measures, identifying explicit mass with live selected mass is equivalent to
the sole missing physical-density integral equality. -/
theorem lintegral_explicitWeight_eq_liveSelected_iff_physicalWeight
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ)
    (hCOV :
      (∫⁻ z in P.cell, affineAlignedPhysicalWeight P prior epsilon z ∂volume) =
        ∫⁻ p in affineAlignedSelectedProductCell P,
          affineAlignedLiveSelectedProductWeight P prior epsilon p ∂
            ((volume : Measure (SourceNormal affineSheetNSRSSkeleton
              (P.R.A.allocation.anchored.center 0 : Plane))).prod volume)) :
    ((∫⁻ z in P.cell,
        affineExplicitFibrewisePhysicalWeight
          (affineAnchoredStratumCenter P.R.A 0) z ∂volume) =
      ∫⁻ p in affineAlignedSelectedProductCell P,
        affineAlignedLiveSelectedProductWeight P prior epsilon p ∂
          ((volume : Measure (SourceNormal affineSheetNSRSSkeleton
            (P.R.A.allocation.anchored.center 0 : Plane))).prod volume)) ↔
    ((∫⁻ z in P.cell,
        affineExplicitFibrewisePhysicalWeight
          (affineAnchoredStratumCenter P.R.A 0) z ∂volume) =
      ∫⁻ z in P.cell, affineAlignedPhysicalWeight P prior epsilon z ∂volume) := by
  rw [hCOV]

/-- Pointwise agreement on the identical physical cell is sufficient for the
missing integral equality.  This is the minimal bridge premise; it does not
claim that current definitions establish it. -/
theorem lintegral_explicitWeight_eq_alignedPhysicalWeight_of_pointwise
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ)
    (hweight : ∀ z ∈ P.cell,
      affineExplicitFibrewisePhysicalWeight
          (affineAnchoredStratumCenter P.R.A 0) z =
        affineAlignedPhysicalWeight P prior epsilon z) :
    (∫⁻ z in P.cell,
      affineExplicitFibrewisePhysicalWeight
        (affineAnchoredStratumCenter P.R.A 0) z ∂volume) =
      ∫⁻ z in P.cell, affineAlignedPhysicalWeight P prior epsilon z ∂volume := by
  apply setLIntegral_congr_fun P.cell_measurable
  exact hweight

/-- Composition of the minimal pointwise bridge with the already supplied
same-cell selected inverse-COV identity. -/
theorem lintegral_explicitWeight_eq_liveSelected_of_pointwise
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ)
    (hCOV :
      (∫⁻ z in P.cell, affineAlignedPhysicalWeight P prior epsilon z ∂volume) =
        ∫⁻ p in affineAlignedSelectedProductCell P,
          affineAlignedLiveSelectedProductWeight P prior epsilon p ∂
            ((volume : Measure (SourceNormal affineSheetNSRSSkeleton
              (P.R.A.allocation.anchored.center 0 : Plane))).prod volume))
    (hweight : ∀ z ∈ P.cell,
      affineExplicitFibrewisePhysicalWeight
          (affineAnchoredStratumCenter P.R.A 0) z =
        affineAlignedPhysicalWeight P prior epsilon z) :
    (∫⁻ z in P.cell,
      affineExplicitFibrewisePhysicalWeight
        (affineAnchoredStratumCenter P.R.A 0) z ∂volume) =
      ∫⁻ p in affineAlignedSelectedProductCell P,
        affineAlignedLiveSelectedProductWeight P prior epsilon p ∂
          ((volume : Measure (SourceNormal affineSheetNSRSSkeleton
            (P.R.A.allocation.anchored.center 0 : Plane))).prod volume) := by
  exact (lintegral_explicitWeight_eq_alignedPhysicalWeight_of_pointwise
    P prior epsilon hweight).trans hCOV

end
end VPSP.N1AffineTranslatedRawLiveSelectedBridge20260924

#print axioms VPSP.N1AffineTranslatedRawLiveSelectedBridge20260924.affineExplicitWeight_eq_alignedPhysicalWeight_iff
#print axioms VPSP.N1AffineTranslatedRawLiveSelectedBridge20260924.lintegral_explicitWeight_eq_liveSelected_iff_physicalWeight
#print axioms VPSP.N1AffineTranslatedRawLiveSelectedBridge20260924.lintegral_explicitWeight_eq_liveSelected_of_pointwise
