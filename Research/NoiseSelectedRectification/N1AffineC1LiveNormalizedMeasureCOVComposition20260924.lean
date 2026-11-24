import Research.NoiseSelectedRectification.N1AffineLiveNormalizedMeasureCOVClosure20260924
import Research.NoiseSelectedRectification.N1AffinePhysicalToSelectedProductMeasurability20260924
import Research.NoiseSelectedRectification.G2_2AffineC1HalfRadiusCompactSandwich20260924
import Research.NoiseSelectedRectification.G2_2AffineAlignedLiveProductMeasurable20260924

/-!
# Same-witness C1 live normalized measure-COV composition

A single half-radius refinement supplies the inverse-COV window, both
integrability premises, coordinate-cell measurability, live-product-density
measurability, and selected-map measurability.  The resulting subset COV and
normalized measure identity therefore hold on that one literal refined cell.
-/

namespace VPSP.N1AffineC1LiveNormalizedMeasureCOVComposition20260924

open Set Metric MeasureTheory
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineC1AlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineC1AlignedIntegrabilityMiddleware20260924
open VPSP.G2_2AffineC1HalfRadiusCompactSandwich20260924
open VPSP.G2_2AffineAlignedLiveProductMeasurable20260924
open VPSP.N1AffineTranslatedRawLiveSelectedBridge20260924
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924
open VPSP.N1AffineLiveMeasureCOVSubsetInterface20260924
open VPSP.N1AffineLiveNormalizedMeasureCOVClosure20260924
open VPSP.N1AffinePhysicalToSelectedProductMeasurability20260924

noncomputable section

set_option maxHeartbeats 1600000

abbrev Plane := NSRSAmbient 2

/-- Every C1-aligned affine cell has one same-allocation half-radius
refinement on which the exact measurable-subset COV certificate and normalized
live selected pushforward identity both hold. -/
theorem AffineC1AlignedFirstNormalTubeCell.exists_halfRadius_liveNormalizedMeasureCOV
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (Q : AffineC1AlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ Q' : AffineC1AlignedFirstNormalTubeCell q hnonescape,
      Q'.P.R = Q.P.R ∧
      Q'.P.squareRadius = Q.P.squareRadius / 2 ∧
      Q'.P.cell ⊆ Q.P.cell ∧
      HasAffineAlignedMeasurableSubsetCOV Q'.P prior epsilon ∧
      Measure.map (affineAlignedPhysicalToSelectedProduct Q'.P)
          (affineNormalizeMeasure
            (affineCorrectedExplicitCellMeasure Q'.P prior epsilon)) =
        affineNormalizeMeasure
          (affineLiveSelectedCellMeasure Q'.P prior epsilon) := by
  obtain ⟨Q', hR, hradius, hcell, ⟨S⟩⟩ :=
    AffineC1AlignedFirstNormalTubeCell.exists_halfRadius_compactSandwich Q
  let x : Plane := Q'.P.R.A.allocation.anchored.center 0
  let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
  let q0 := euclideanRankSelectedProductCoordinate
    affineSheetNSRSSkeleton.forward hf x x
  let window := ball q0 Q'.inverseRadius
  have hcovWindow := Q'.inverseCOV_window
  dsimp only at hcovWindow
  rcases hcovWindow with ⟨hwindow, htarget, hagree, hc1⟩
  have hphysical :=
    AffineC1AlignedFirstNormalTubeCell.integrableOn_physicalGaussianLikelihood
      Q' prior epsilon hepsilon
  have hcoordinate :=
    AffineC1AlignedFirstNormalTubeCell.integrableOn_coordinateGaussianCOV_of_compactContainment
      Q' prior epsilon hepsilon S.K S.isCompact_K S.chartImage_subset_K
        S.K_subset_inverseBall
  have hcoordinateCell :=
    AffineC1AlignedFirstNormalTubeCell.measurableSet_coordinatePreimage Q'
  have hproduct :=
    measurable_frozenHaarPulled_affineAlignedLiveInverseCOVDensity
      Q'.P prior epsilon
  have hmap := measurable_affineAlignedPhysicalToSelectedProduct Q'.P
  refine ⟨Q', hR, hradius, hcell, ?_⟩
  exact hasSubsetCOV_and_map_normalized_correctedExplicit_eq_liveSelected
    Q'.P prior window hwindow htarget hagree hc1 epsilon hphysical
      hcoordinate hcoordinateCell hproduct hmap

end
end VPSP.N1AffineC1LiveNormalizedMeasureCOVComposition20260924

#print axioms VPSP.N1AffineC1LiveNormalizedMeasureCOVComposition20260924.AffineC1AlignedFirstNormalTubeCell.exists_halfRadius_liveNormalizedMeasureCOV
