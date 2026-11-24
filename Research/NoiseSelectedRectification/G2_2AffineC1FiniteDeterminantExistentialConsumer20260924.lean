import Research.NoiseSelectedRectification.G2_2AffineC1AlignedDeterminantBound20260924
import Research.NoiseSelectedRectification.G2_2AffineC1DeterminantGaussianNormalTube20260924

/-!
# Existential finite-determinant consumer on a same-allocation C1 refinement

The analytic inputs are bundled only after the refined cell `Q'` is chosen.
This preserves their dependence on its literal physical cell and selected
coordinate image.
-/

namespace VPSP.G2_2AffineC1FiniteDeterminantExistentialConsumer20260924

open MeasureTheory Set
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSCanonicalComplementSuppression VPSP.P2NSRSPhysicalBaseIncidence
open VPSP.P2NSRSSourceLocalNormalSectionEstimate VPSP.P2NSRSCanonicalSliceCharge
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetCanonicalLabelDimension20260924
open VPSP.G2_2FrozenHaarGaussianDensityMatch20260923
open VPSP.G2_2AffineSameCrossImageAreaCertificate20260924
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineAlignedPhysicalInverseCOV20260924
open VPSP.G2_2AffineAlignedCoupledEnvelopeMiddleware20260924
open VPSP.G2_2AffineAlignedNormalWindowIntegral20260924
open VPSP.G2_2AffineC1AlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineAlignedLiveDensityDeterminantEnvelope20260924
open VPSP.G2_2AffineC1AlignedDeterminantBound20260924
open VPSP.G2_2AffineC1DeterminantGaussianNormalTube20260924

noncomputable section

set_option maxHeartbeats 1200000

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- The four analytic obligations left after the C1 geometry, determinant
bound, cylinder, envelope, and charge interfaces have been closed.  Every
field is indexed by the refined `Q` stored in this structure. -/
structure AffineC1DeterminantAnalyticInputs
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (Q : AffineC1AlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) : Prop where
  physical_integrable : IntegrableOn (fun z =>
    (prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight z) *
      residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z) Q.P.cell volume
  coordinate_integrable :
    let x : Plane := Q.P.R.A.allocation.anchored.center 0
    let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse
      affineSheetNSRSSkeleton.forward hf x
    let e := euclideanRankSelectedProductDerivativeEquiv
      affineSheetNSRSSkeleton.forward hf x
    IntegrableOn (fun w => |(fderiv ℝ (fun v => Xi (e v)) w).det| *
      ((prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight (Xi (e w))) *
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon (Xi (e w))))
      (e ⁻¹' ((euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward hf x) ''
        Q.P.cell)) volume
  coordinate_cell_measurable :
    let x : Plane := Q.P.R.A.allocation.anchored.center 0
    let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
    let e := euclideanRankSelectedProductDerivativeEquiv
      affineSheetNSRSSkeleton.forward hf x
    MeasurableSet (e ⁻¹' ((euclideanRankSelectedProductChart
      affineSheetNSRSSkeleton.forward hf x) '' Q.P.cell))
  product_density_measurable : Measurable
    (frozenHaarPulledProductDensity
      (euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (Q.P.R.A.allocation.anchored.center 0 : Plane))
      (affineAlignedLiveInverseCOVDensity Q.P prior epsilon))

/-- Every C1-aligned cell has a same-allocation, same-centre, half-radius
refinement with a finite determinant constant and a finite normal constant.
Only analytic inputs stated for that existential refined cell are consumed. -/
theorem AffineC1AlignedFirstNormalTubeCell.exists_refinement_gaussianPhysical_le_finiteNormalConstant_mul_sliceCharge
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (Q : AffineC1AlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ Q' : AffineC1AlignedFirstNormalTubeCell q hnonescape,
      ∃ H N : ℝ≥0∞,
        Q'.P.R = Q.P.R ∧
        Q'.P.squareRadius = Q.P.squareRadius / 2 ∧
        Q'.P.cell ⊆ Q.P.cell ∧
        Nonempty (AffineSameCrossImageAreaCertificate Q'.P.R.A hnonescape
          affineSheet_zeroFibre_nonempty Q'.P.cell 0 0) ∧
        H ≠ ⊤ ∧ N ≠ ⊤ ∧
        (AffineC1DeterminantAnalyticInputs Q' prior epsilon →
          ∫⁻ y in Q'.P.cell,
              affineAlignedPhysicalWeight Q'.P prior epsilon y ∂volume ≤
            N * sliceCharge q affineSheetNSRSSkeleton
              affineSheetNSRSSkeleton_hasCleanStratumCompatibility
              affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape
              affineSheet_zeroFibre_nonempty affineSheetStratumDim 0) := by
  obtain ⟨Q', H, hR, hradius, hcell, hH, hdet⟩ :=
    VPSP.G2_2AffineC1AlignedDeterminantBound20260924.AffineC1AlignedFirstNormalTubeCell.exists_halfRadius_finite_determinantBound Q
  let N : ℝ≥0∞ :=
    (affineAlignedLiveEnvelopeConstant Q'.P prior H *
      (alignedEnvelopeBaseScale Q'.P)⁻¹) *
        alignedNormalIntegralConstant Q'.P
  have hN : N ≠ ⊤ := by
    exact
      VPSP.G2_2AffineC1DeterminantGaussianNormalTube20260924.AffineC1AlignedFirstNormalTubeCell.determinantNormalConstant_ne_top
        Q' prior H hH
  refine ⟨Q', H, N, hR, hradius, hcell, ⟨Q'.P.areaCertificate⟩,
    hH, hN, ?_⟩
  intro hanalytic
  exact
    VPSP.G2_2AffineC1DeterminantGaussianNormalTube20260924.AffineC1AlignedFirstNormalTubeCell.lintegral_gaussianPhysical_le_determinantConstant_mul_sliceCharge
      Q' prior hepsilon H hH hdet hanalytic.physical_integrable
      hanalytic.coordinate_integrable hanalytic.coordinate_cell_measurable
      hanalytic.product_density_measurable

end
end VPSP.G2_2AffineC1FiniteDeterminantExistentialConsumer20260924

#print axioms VPSP.G2_2AffineC1FiniteDeterminantExistentialConsumer20260924.AffineC1AlignedFirstNormalTubeCell.exists_refinement_gaussianPhysical_le_finiteNormalConstant_mul_sliceCharge
