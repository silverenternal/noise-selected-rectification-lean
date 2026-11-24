import Research.NoiseSelectedRectification.N1AffineC1LiveNormalizedMeasureCOVComposition20260924
import Research.NoiseSelectedRectification.N1AffineLiveCorrectionRealization20260924
import Research.NoiseSelectedRectification.G2_2AffineAlignedFirstCylinderSaturation20260924

/-!
# Positive total mass on the same affine C1 live-COV witness

The aligned physical density is continuous and strictly positive everywhere.
The exact aligned cell is open and contains its anchored centre, hence has
positive ambient volume.  Its corrected physical total mass is therefore
strictly positive.  The measurable-subset COV certificate transfers that
positivity to the exact live selected measure on the same cell.
-/

namespace VPSP.N1AffineC1LivePositiveMassComposition20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineAlignedPhysicalInverseCOV20260924
open VPSP.G2_2AffineExplicitRawCoordinateBridge20260924
open VPSP.G2_2AffineAlignedFirstCylinderSaturation20260924
open VPSP.G2_2AffineC1AlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineC1AlignedIntegrabilityMiddleware20260924
open VPSP.N1AffineLiveCorrectionRealization20260924
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924
open VPSP.N1AffineLiveMeasureCOVSubsetInterface20260924
open VPSP.N1AffineC1LiveNormalizedMeasureCOVComposition20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- The literal aligned physical weight is globally measurable. -/
theorem measurable_affineAlignedPhysicalWeight
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :
    Measurable (affineAlignedPhysicalWeight P prior epsilon) := by
  have hfun : affineAlignedPhysicalWeight P prior epsilon =
      fun z => ENNReal.ofReal
        (affineAlignedPhysicalRealWeight P prior epsilon z) := by
    funext z
    exact affineAlignedPhysicalWeight_eq_ofReal_realWeight
      P prior epsilon z
  rw [hfun]
  exact (continuous_affineAlignedPhysicalRealWeight
    P prior epsilon).measurable.ennreal_ofReal

/-- The aligned physical numerator has strictly positive mass on the exact
open cell. -/
theorem lintegral_affineAlignedPhysicalWeight_cell_pos
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :
    0 < ∫⁻ z in P.cell,
      affineAlignedPhysicalWeight P prior epsilon z ∂volume := by
  rw [setLIntegral_pos_iff
    (measurable_affineAlignedPhysicalWeight P prior epsilon)]
  have hsupport : Function.support
      (affineAlignedPhysicalWeight P prior epsilon) = Set.univ := by
    ext z
    simp only [Function.mem_support, mem_univ, iff_true]
    rw [affineAlignedPhysicalWeight_eq_ofReal_realWeight]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr
      (affineAlignedPhysicalRealWeight_pos P prior epsilon z))
  rw [hsupport, univ_inter]
  have hopen : IsOpen P.cell :=
    (isOpen_Ioo.prod isOpen_Ioo).preimage
      continuous_affineSheetGlobalProductCoordinate
  exact hopen.measure_pos volume
    ⟨_, AffineAlignedFirstNormalTubeCell.center_mem_cell P⟩

/-- The corrected explicit measure has positive total mass on every aligned
cell. -/
theorem affineCorrectedExplicitCellMeasure_univ_pos
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :
    0 < affineCorrectedExplicitCellMeasure P prior epsilon Set.univ := by
  rw [affineCorrectedExplicitCellMeasure_eq_alignedPhysical,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lintegral_affineAlignedPhysicalWeight_cell_pos P prior epsilon

/-- Subsetwise COV transfers the already-derived corrected mass positivity to
the exact live selected measure. -/
theorem affineLiveSelectedCellMeasure_univ_pos_of_subsetCOV
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ)
    (hsubset : HasAffineAlignedMeasurableSubsetCOV P prior epsilon) :
    0 < affineLiveSelectedCellMeasure P prior epsilon Set.univ := by
  rw [← hsubset.total_mass]
  exact affineCorrectedExplicitCellMeasure_univ_pos P prior epsilon

/-- The same half-radius C1 refinement carrying the live normalized measure
COV also has strictly positive corrected and live total masses. -/
theorem AffineC1AlignedFirstNormalTubeCell.exists_halfRadius_liveNormalizedMeasureCOV_pos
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
          (affineLiveSelectedCellMeasure Q'.P prior epsilon) ∧
      0 < affineCorrectedExplicitCellMeasure Q'.P prior epsilon Set.univ ∧
      0 < affineLiveSelectedCellMeasure Q'.P prior epsilon Set.univ := by
  obtain ⟨Q', hR, hradius, hcell, hsubset, hmap⟩ :=
    AffineC1AlignedFirstNormalTubeCell.exists_halfRadius_liveNormalizedMeasureCOV
      Q prior hepsilon
  have hcorrected :=
    affineCorrectedExplicitCellMeasure_univ_pos Q'.P prior epsilon
  have hlive := affineLiveSelectedCellMeasure_univ_pos_of_subsetCOV
    Q'.P prior epsilon hsubset
  exact ⟨Q', hR, hradius, hcell, hsubset, hmap, hcorrected, hlive⟩

end
end VPSP.N1AffineC1LivePositiveMassComposition20260924

#print axioms VPSP.N1AffineC1LivePositiveMassComposition20260924.measurable_affineAlignedPhysicalWeight
#print axioms VPSP.N1AffineC1LivePositiveMassComposition20260924.lintegral_affineAlignedPhysicalWeight_cell_pos
#print axioms VPSP.N1AffineC1LivePositiveMassComposition20260924.affineCorrectedExplicitCellMeasure_univ_pos
#print axioms VPSP.N1AffineC1LivePositiveMassComposition20260924.affineLiveSelectedCellMeasure_univ_pos_of_subsetCOV
#print axioms VPSP.N1AffineC1LivePositiveMassComposition20260924.AffineC1AlignedFirstNormalTubeCell.exists_halfRadius_liveNormalizedMeasureCOV_pos
