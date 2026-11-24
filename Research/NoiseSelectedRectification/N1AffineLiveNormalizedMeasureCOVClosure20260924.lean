import Research.NoiseSelectedRectification.N1AffineSelectedSubsetCOVProducer20260924
import Research.NoiseSelectedRectification.N1AffineLiveMeasureCOVSubsetInterface20260924

/-!
# Live normalized affine measure-COV closure

The subsetwise inverse-COV identities are converted into values of the exact
corrected and live weighted measures.  Measure extensionality then supplies
the missing pushforward, and the registered normalization theorem gives the
exact normalized selected-law identity.
-/

namespace VPSP.N1AffineLiveNormalizedMeasureCOVClosure20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSCanonicalPhysicalRegion VPSP.P2NSRSCanonicalCellCover
open VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSSourceLocalNormalSectionEstimate
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineAlignedPhysicalInverseCOV20260924
open VPSP.G2_2FrozenHaarGaussianDensityMatch20260923
open VPSP.N1AffineTranslatedRawLiveSelectedBridge20260924
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924
open VPSP.N1AffineLiveMeasureCOVSubsetInterface20260924
open VPSP.N1AffineSelectedSubsetCoordinateIdentity20260924
open VPSP.N1AffineSelectedSubsetCOVProducer20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- Evaluation of the corrected explicit measure on a selected preimage is
the aligned physical integral on the literal selected physical subcell. -/
theorem affineCorrectedExplicitCellMeasure_apply_selectedPreimage
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ)
    (hmap : Measurable (affineAlignedPhysicalToSelectedProduct P))
    {S : Set (AffineAlignedSelectedProductSpace P)} (hS : MeasurableSet S) :
    affineCorrectedExplicitCellMeasure P prior epsilon
        (affineAlignedPhysicalToSelectedProduct P ⁻¹' S) =
      ∫⁻ z in affineAlignedPhysicalSubset P S,
        affineAlignedPhysicalWeight P prior epsilon z ∂volume := by
  rw [affineCorrectedExplicitCellMeasure_eq_alignedPhysical,
    withDensity_apply _ (hS.preimage hmap),
    Measure.restrict_restrict (hS.preimage hmap)]
  simp only [affineAlignedPhysicalSubset, inter_comm]

/-- Evaluation of the live selected measure is its literal density integral
on the exact selected-cell intersection. -/
theorem affineLiveSelectedCellMeasure_apply
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ)
    {S : Set (AffineAlignedSelectedProductSpace P)} (hS : MeasurableSet S) :
    affineLiveSelectedCellMeasure P prior epsilon S =
      ∫⁻ p in affineAlignedSelectedProductCell P ∩ S,
        affineAlignedLiveSelectedProductWeight P prior epsilon p ∂
          ((volume : Measure (SourceNormal affineSheetNSRSSkeleton
            (P.R.A.allocation.anchored.center 0 : Plane))).prod volume) := by
  unfold affineLiveSelectedCellMeasure
  rw [withDensity_apply _ hS, Measure.restrict_restrict hS]
  rw [inter_comm]

/-- Complete conditional live measure-COV closure on the actual aligned cell.
The parent hypotheses are exactly those of the verified subset COV producer. -/
theorem hasSubsetCOV_and_map_normalized_correctedExplicit_eq_liveSelected
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (window : Set (WithLp 2
      ((fderiv ℝ affineSheetNSRSSkeleton.forward
        (P.R.A.allocation.anchored.center 0 : Plane)).toLinearMap.range ×
       (fderiv ℝ (derivativeRangeResidual affineSheetNSRSSkeleton.forward
        (P.R.A.allocation.anchored.center 0 : Plane))
        (P.R.A.allocation.anchored.center 0 : Plane)).toLinearMap.ker)))
    (hwindow : ∀ z ∈ P.cell,
      euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (P.R.A.allocation.anchored.center 0 : Plane) z ∈ window)
    (htarget : window ⊆
      (euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (P.R.A.allocation.anchored.center 0 : Plane)).target)
    (hagree : ∀ z ∈ window,
      euclideanRankSelectedProductCoordinateLocalInverse
        affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (P.R.A.allocation.anchored.center 0 : Plane) z =
      (euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (P.R.A.allocation.anchored.center 0 : Plane)).symm z)
    (hc1 : ∀ z ∈ window, ContDiffAt ℝ 1
      (euclideanRankSelectedProductCoordinateLocalInverse
        affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (P.R.A.allocation.anchored.center 0 : Plane)) z)
    (epsilon : ℝ)
    (hphysical_int : IntegrableOn (fun z =>
      (prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight z) *
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z) P.cell volume)
    (hcoordinate_int :
      let x : Plane := P.R.A.allocation.anchored.center 0
      let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
      let Xi := euclideanRankSelectedProductCoordinateLocalInverse
        affineSheetNSRSSkeleton.forward hf x
      let e := euclideanRankSelectedProductDerivativeEquiv
        affineSheetNSRSSkeleton.forward hf x
      IntegrableOn (fun w => |(fderiv ℝ (fun v => Xi (e v)) w).det| *
        ((prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight (Xi (e w))) *
          residualGaussianLikelihood affineSheetNSRSSkeleton epsilon (Xi (e w))))
        (e ⁻¹' ((euclideanRankSelectedProductChart
          affineSheetNSRSSkeleton.forward hf x) '' P.cell)) volume)
    (hcoordinateCell :
      let x : Plane := P.R.A.allocation.anchored.center 0
      let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
      let e := euclideanRankSelectedProductDerivativeEquiv
        affineSheetNSRSSkeleton.forward hf x
      MeasurableSet (e ⁻¹' ((euclideanRankSelectedProductChart
        affineSheetNSRSSkeleton.forward hf x) '' P.cell)))
    (hproductMeasurable : Measurable
      (affineAlignedLiveSelectedProductWeight P prior epsilon))
    (hmapMeasurable : Measurable (affineAlignedPhysicalToSelectedProduct P)) :
    HasAffineAlignedMeasurableSubsetCOV P prior epsilon ∧
      Measure.map (affineAlignedPhysicalToSelectedProduct P)
          (affineNormalizeMeasure
            (affineCorrectedExplicitCellMeasure P prior epsilon)) =
        affineNormalizeMeasure (affineLiveSelectedCellMeasure P prior epsilon) := by
  have hsubset : HasAffineAlignedMeasurableSubsetCOV P prior epsilon := by
    intro S hS
    rw [affineCorrectedExplicitCellMeasure_apply_selectedPreimage
        P prior epsilon hmapMeasurable hS,
      affineLiveSelectedCellMeasure_apply P prior epsilon hS]
    exact lintegral_affineAlignedPhysicalSubset_eq_liveSelected_inter
      P prior window hwindow htarget hagree hc1 epsilon hphysical_int
      hcoordinate_int hcoordinateCell hproductMeasurable hmapMeasurable S hS
  refine ⟨hsubset, ?_⟩
  exact map_affineNormalize_correctedExplicit_eq_normalized_liveSelected_of_subsetCOV
    P prior epsilon hmapMeasurable hsubset

end
end VPSP.N1AffineLiveNormalizedMeasureCOVClosure20260924

#print axioms VPSP.N1AffineLiveNormalizedMeasureCOVClosure20260924.affineCorrectedExplicitCellMeasure_apply_selectedPreimage
#print axioms VPSP.N1AffineLiveNormalizedMeasureCOVClosure20260924.affineLiveSelectedCellMeasure_apply
#print axioms VPSP.N1AffineLiveNormalizedMeasureCOVClosure20260924.hasSubsetCOV_and_map_normalized_correctedExplicit_eq_liveSelected
