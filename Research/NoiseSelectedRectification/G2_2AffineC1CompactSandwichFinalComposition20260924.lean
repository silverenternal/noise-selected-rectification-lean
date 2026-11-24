import Research.NoiseSelectedRectification.G2_2AffineC1HalfRadiusCompactSandwich20260924
import Research.NoiseSelectedRectification.G2_2AffineC1DeterminantGaussianNormalTube20260924
import Research.NoiseSelectedRectification.G2_2AffineAlignedLiveProductMeasurable20260924

/-!
# Single-witness compact-sandwich final composition

The compact sandwich returned with the half-radius C1 cell controls both the
coordinate Gaussian-COV integral and the live selected-inverse determinant.
Thus one literal refinement suffices for the direct Gaussian normal-tube
consumer; no independently chosen refinements are identified.
-/

namespace VPSP.G2_2AffineC1CompactSandwichFinalComposition20260924

open Set Metric Topology MeasureTheory
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSSourceLocalNormalSectionEstimate
open VPSP.P2NSRSPhysicalBaseIncidence VPSP.P2NSRSCanonicalSliceCharge
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetCanonicalLabelDimension20260924
open VPSP.G2_2CanonicalEuclideanCoordinateIdentification20260921
open VPSP.G2_2FrozenHaarGaussianDensityMatch20260923
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineAlignedFirstCylinderSaturation20260924
open VPSP.G2_2AffineAlignedPhysicalInverseCOV20260924
open VPSP.G2_2AffineAlignedCoupledEnvelopeMiddleware20260924
open VPSP.G2_2AffineAlignedNormalWindowIntegral20260924
open VPSP.G2_2AffineC1AlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineAlignedLiveDensityDeterminantEnvelope20260924
open VPSP.G2_2AffineC1AlignedIntegrabilityMiddleware20260924
open VPSP.G2_2AffineC1HalfRadiusCompactSandwich20260924
open VPSP.G2_2AffineC1DeterminantGaussianNormalTube20260924
open VPSP.G2_2AffineAlignedLiveProductMeasurable20260924

noncomputable section

set_option maxHeartbeats 1600000

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- The literal compact coordinate sandwich of a C1-aligned cell gives a
finite bound for its exact live selected-inverse determinant. -/
theorem AffineC1AlignedFirstNormalTubeCell.exists_finite_determinantBound_of_compactSandwich
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (Q : AffineC1AlignedFirstNormalTubeCell q hnonescape)
    (S : AffineC1CoordinateCompactSandwich Q) :
    ∃ H : ℝ≥0∞, H ≠ ⊤ ∧
      ∀ p ∈ alignedNormalWindow Q.P ×ˢ
        canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          (Q.P.R.A.allocation.anchored.center 0 : Plane) Q.P.cell,
        affineAlignedLiveInverseDeterminant Q.P
          ((affineAlignedSelectedDerivativeEquiv Q.P).symm
            (WithLp.toLp 2 p)) ≤ H := by
  let x : Plane := Q.P.R.A.allocation.anchored.center 0
  let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
  let chart := euclideanRankSelectedProductChart
    affineSheetNSRSSkeleton.forward hf x
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse
    affineSheetNSRSSkeleton.forward hf x
  let e := euclideanRankSelectedProductDerivativeEquiv
    affineSheetNSRSSkeleton.forward hf x
  let Kdet : Set Plane := e.symm '' S.K
  have hKdet : IsCompact Kdet := S.isCompact_K.image e.symm.continuous
  let phi : Plane → Plane := fun w => Xi (e w)
  have hphi : ∀ w ∈ Kdet, ContDiffAt ℝ 1 phi w := by
    rintro w ⟨y, hy, rfl⟩
    have hXi := (Q.inverse_agreement_c1 y (S.K_subset_inverseBall hy)).2
    have hXi' : ContDiffAt ℝ 1 Xi (e (e.symm y)) := by
      simpa using hXi
    exact hXi'.comp (e.symm y) e.contDiff.contDiffAt
  have hdetContinuous : ContinuousOn
      (fun w : Plane => |(fderiv ℝ phi w).det|) Kdet := by
    intro w hw
    exact (ContinuousLinearMap.continuous_det.continuousAt.comp_continuousWithinAt
      ((hphi w hw).continuousAt_fderiv (by norm_num)).continuousWithinAt).abs
  obtain ⟨B, hB⟩ := hKdet.exists_bound_of_continuousOn hdetContinuous
  let H : ℝ≥0∞ := ENNReal.ofReal (max B 0)
  refine ⟨H, ENNReal.ofReal_ne_top, ?_⟩
  intro p hp
  have htangent : p.2 ∈ alignedTangentWindow Q.P := by
    refine ⟨derivativeRangeProjection
      (fderiv ℝ affineSheetNSRSSkeleton.forward
        (Q.P.R.A.allocation.anchored.center 0 : Plane))
      (affineSheetNSRSSkeleton.forward
        (Q.P.R.A.allocation.anchored.center 0 : Plane)), ?_⟩
    exact hp.2
  have hpcoord : p ∈ alignedCoordinateSubcell Q.P :=
    AffineAlignedFirstNormalTubeCell.hasAlignedCoordinateRectangularMixing
      Q.P p.1 p.2 hp.1 htangent
  rw [alignedCoordinateSubcell,
    canonicalOwnedCoordinateSubcell_eq_rankSelectedChart_image] at hpcoord
  rcases hpcoord with ⟨z, hz, hraw⟩
  have hchart : chart z = WithLp.toLp 2 p := by
    rw [euclideanRankSelectedProductChart_apply]
    exact congrArg (WithLp.toLp 2) hraw
  have hyS : WithLp.toLp 2 p ∈ S.K := by
    rw [← hchart]
    exact S.chartImage_subset_K ⟨z, hz, rfl⟩
  have hwK : e.symm (WithLp.toLp 2 p) ∈ Kdet :=
    ⟨WithLp.toLp 2 p, hyS, rfl⟩
  change ENNReal.ofReal |(fderiv ℝ phi
    (e.symm (WithLp.toLp 2 p))).det| ≤ H
  apply ENNReal.ofReal_le_ofReal
  calc
    |(fderiv ℝ phi (e.symm (WithLp.toLp 2 p))).det| =
        ‖|(fderiv ℝ phi (e.symm (WithLp.toLp 2 p))).det|‖ := by
          symm
          exact Real.norm_of_nonneg (abs_nonneg _)
    _ ≤ B := hB _ hwK
    _ ≤ max B 0 := le_max_left _ _

/-- One half-radius compact-sandwich witness closes every analytic premise of
the direct determinant Gaussian normal-tube estimate and yields a finite
normal constant on that same literal cell. -/
theorem AffineC1AlignedFirstNormalTubeCell.exists_compactSandwich_refinement_gaussianPhysical_le_finiteNormalConstant_mul_sliceCharge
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
        H ≠ ⊤ ∧ N ≠ ⊤ ∧
        ∫⁻ y in Q'.P.cell,
            affineAlignedPhysicalWeight Q'.P prior epsilon y ∂volume ≤
          N * sliceCharge q affineSheetNSRSSkeleton
            affineSheetNSRSSkeleton_hasCleanStratumCompatibility
            affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape
            affineSheet_zeroFibre_nonempty affineSheetStratumDim 0 := by
  obtain ⟨Q', hR, hradius, hcell, ⟨S⟩⟩ :=
    AffineC1AlignedFirstNormalTubeCell.exists_halfRadius_compactSandwich Q
  obtain ⟨H, hH, hdet⟩ :=
    AffineC1AlignedFirstNormalTubeCell.exists_finite_determinantBound_of_compactSandwich
      Q' S
  let N : ℝ≥0∞ :=
    (affineAlignedLiveEnvelopeConstant Q'.P prior H *
      (alignedEnvelopeBaseScale Q'.P)⁻¹) *
        alignedNormalIntegralConstant Q'.P
  have hN : N ≠ ⊤ :=
    VPSP.G2_2AffineC1DeterminantGaussianNormalTube20260924.AffineC1AlignedFirstNormalTubeCell.determinantNormalConstant_ne_top
      Q' prior H hH
  have hphysical :=
    VPSP.G2_2AffineC1AlignedIntegrabilityMiddleware20260924.AffineC1AlignedFirstNormalTubeCell.integrableOn_physicalGaussianLikelihood
      Q' prior epsilon hepsilon
  have hcoordinate :=
    VPSP.G2_2AffineC1AlignedIntegrabilityMiddleware20260924.AffineC1AlignedFirstNormalTubeCell.integrableOn_coordinateGaussianCOV_of_compactContainment
      Q' prior epsilon hepsilon S.K S.isCompact_K S.chartImage_subset_K
        S.K_subset_inverseBall
  have hcoordinateCell :=
    VPSP.G2_2AffineC1AlignedIntegrabilityMiddleware20260924.AffineC1AlignedFirstNormalTubeCell.measurableSet_coordinatePreimage
      Q'
  have hproduct :=
    measurable_frozenHaarPulled_affineAlignedLiveInverseCOVDensity
      Q'.P prior epsilon
  refine ⟨Q', H, N, hR, hradius, hcell, hH, hN, ?_⟩
  exact
    VPSP.G2_2AffineC1DeterminantGaussianNormalTube20260924.AffineC1AlignedFirstNormalTubeCell.lintegral_gaussianPhysical_le_determinantConstant_mul_sliceCharge
      Q' prior hepsilon H hH hdet hphysical hcoordinate hcoordinateCell hproduct

end
end VPSP.G2_2AffineC1CompactSandwichFinalComposition20260924

#print axioms VPSP.G2_2AffineC1CompactSandwichFinalComposition20260924.AffineC1AlignedFirstNormalTubeCell.exists_finite_determinantBound_of_compactSandwich
#print axioms VPSP.G2_2AffineC1CompactSandwichFinalComposition20260924.AffineC1AlignedFirstNormalTubeCell.exists_compactSandwich_refinement_gaussianPhysical_le_finiteNormalConstant_mul_sliceCharge
