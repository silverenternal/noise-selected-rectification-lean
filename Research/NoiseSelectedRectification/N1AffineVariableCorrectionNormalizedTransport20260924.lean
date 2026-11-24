import Research.NoiseSelectedRectification.N1AffineLogMismatchNonconstancy20260924

/-!
# Normalized transport of the variable affine correction

The nonconstant correction is retained inside the explicit physical density.
This file isolates the exact measure-level premise needed to identify its
normalized selected-coordinate pushforward with the normalized live selected
measure.  It also records a counterexample showing that the already available
whole-cell mass equality cannot supply that premise by itself.
-/

namespace VPSP.N1AffineVariableCorrectionNormalizedTransport20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSSourceLocalNormalSectionEstimate
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineCertifiedNormalTubeChargeClosure20260924
open VPSP.G2_2AffineAlignedPhysicalInverseCOV20260924
open VPSP.N1AffineExplicitFibrewiseLocalMass20260924
open VPSP.N1AffineTranslatedRawLiveSelectedBridge20260924
open VPSP.N1AffineLiveScalarNormalizerMiddleware20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- The literal dependent normal-by-tangent product at the aligned centre. -/
abbrev AffineAlignedSelectedProductSpace
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :=
  SourceNormal affineSheetNSRSSkeleton
      (P.R.A.allocation.anchored.center 0 : Plane) ×
    SourceTangent affineSheetNSRSSkeleton
      (P.R.A.allocation.anchored.center 0 : Plane)

/-- The literal selected rank-product coordinate used by the live product
cell. -/
def affineAlignedPhysicalToSelectedProduct
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    Plane → AffineAlignedSelectedProductSpace P :=
  rankSelectedOrthogonalProductChart affineSheetNSRSSkeleton.forward
    (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
    (P.R.A.allocation.anchored.center 0 : Plane)

/-- The variable correction is kept pointwise inside the explicit physical
density and restricted to the exact actual aligned cell. -/
def affineCorrectedExplicitCellMeasure
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) : Measure Plane :=
  ((volume : Measure Plane).restrict P.cell).withDensity fun z =>
    affineAlignedPhysicalCorrection P prior epsilon z *
      affineExplicitFibrewisePhysicalWeight
        (affineAnchoredStratumCenter P.R.A 0) z

/-- The live selected numerator measure on the exact product cell and exact
product Haar reference measure. -/
def affineLiveSelectedCellMeasure
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) : Measure (AffineAlignedSelectedProductSpace P) :=
  (((volume : Measure (SourceNormal affineSheetNSRSSkeleton
      (P.R.A.allocation.anchored.center 0 : Plane))).prod volume).restrict
        (affineAlignedSelectedProductCell P)).withDensity
    (affineAlignedLiveSelectedProductWeight P prior epsilon)

/-- Algebraic normalization.  It is a probability measure only when the
input mass is positive and finite; no such claim is built into this name. -/
def affineNormalizeMeasure {X : Type*} [MeasurableSpace X]
    (mu : Measure X) : Measure X :=
  (mu Set.univ)⁻¹ • mu

/-- The corrected explicit measure is exactly the aligned physical numerator
measure on the same cell. -/
theorem affineCorrectedExplicitCellMeasure_eq_alignedPhysical
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :
    affineCorrectedExplicitCellMeasure P prior epsilon =
      ((volume : Measure Plane).restrict P.cell).withDensity
        (affineAlignedPhysicalWeight P prior epsilon) := by
  unfold affineCorrectedExplicitCellMeasure
  congr 1
  funext z
  exact affineAlignedPhysicalCorrection_mul_explicit P prior epsilon z

/-- Exact normalized-law closure from the earliest missing typed premise.
Every map, cell, density, measure, and normalizer is the literal one in the
definitions above. -/
theorem map_affineNormalize_correctedExplicit_eq_normalized_liveSelected
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ)
    (hmapMeasurable : Measurable (affineAlignedPhysicalToSelectedProduct P))
    (hmeasureCOV :
      Measure.map (affineAlignedPhysicalToSelectedProduct P)
          (affineCorrectedExplicitCellMeasure P prior epsilon) =
        affineLiveSelectedCellMeasure P prior epsilon) :
    Measure.map (affineAlignedPhysicalToSelectedProduct P)
        (affineNormalizeMeasure
          (affineCorrectedExplicitCellMeasure P prior epsilon)) =
      affineNormalizeMeasure (affineLiveSelectedCellMeasure P prior epsilon) := by
  have hmass :
      affineCorrectedExplicitCellMeasure P prior epsilon Set.univ =
        affineLiveSelectedCellMeasure P prior epsilon Set.univ := by
    rw [← hmeasureCOV,
      Measure.map_apply hmapMeasurable MeasurableSet.univ]
    simp
  unfold affineNormalizeMeasure
  rw [Measure.map_smul, hmeasureCOV, hmass]

/-- Equal total mass does not imply equality of measures, even for two finite
probability measures.  Thus a whole-cell inverse-COV integral identity cannot
replace `hmeasureCOV` above. -/
theorem equal_total_mass_does_not_imply_equal_measure :
    ∃ mu nu : Measure ℝ,
      mu Set.univ = nu Set.univ ∧ mu ≠ nu := by
  refine ⟨Measure.dirac 0, Measure.dirac 1, by simp, ?_⟩
  intro h
  have hsingleton := congrArg
    (fun mu : Measure ℝ => mu ({0} : Set ℝ)) h
  simp at hsingleton

end
end VPSP.N1AffineVariableCorrectionNormalizedTransport20260924

#print axioms VPSP.N1AffineVariableCorrectionNormalizedTransport20260924.affineCorrectedExplicitCellMeasure_eq_alignedPhysical
#print axioms VPSP.N1AffineVariableCorrectionNormalizedTransport20260924.map_affineNormalize_correctedExplicit_eq_normalized_liveSelected
#print axioms VPSP.N1AffineVariableCorrectionNormalizedTransport20260924.equal_total_mass_does_not_imply_equal_measure
