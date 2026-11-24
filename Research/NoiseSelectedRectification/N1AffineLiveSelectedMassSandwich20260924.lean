import Research.NoiseSelectedRectification.N1AffineCompactCorrectionMassSandwich20260924
import Research.NoiseSelectedRectification.N1AffineLiveMeasureCOVSubsetInterface20260924

/-!
# Conditional live selected mass sandwich

Under the literal measurable-subset COV premise, the corrected explicit total
mass equals the live selected total mass.  Combining that equality with the
compact correction bounds transports the translated-raw local mass sandwich
to the live selected law.  Both displayed constants are chosen strictly
positive.

This is a one-cell theorem.  It gives no countable-pair tail estimate without
additional uniform or summable control of the cellwise upper constants.
-/

namespace VPSP.N1AffineLiveSelectedMassSandwich20260924

open Set MeasureTheory
open scoped ENNReal NNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSSourceLocalNormalSectionEstimate
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineAlignedPhysicalInverseCOV20260924
open VPSP.G2_2AffineCertifiedNormalTubeChargeClosure20260924
open VPSP.N1AffineExplicitFibrewiseLocalMass20260924
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924
open VPSP.N1AffineLiveMeasureCOVSubsetInterface20260924
open VPSP.N1AffineCompactCorrectionMassSandwich20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- Under the literal subset-COV family, the live total mass is exactly the
same aligned/corrected physical set-lintegral. -/
theorem affineLiveSelectedCellMeasure_univ_eq_alignedPhysical
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ)
    (hsubset : HasAffineAlignedMeasurableSubsetCOV P prior epsilon) :
    affineLiveSelectedCellMeasure P prior epsilon Set.univ =
      ∫⁻ z in P.cell, affineAlignedPhysicalWeight P prior epsilon z ∂volume := by
  rw [← hsubset.total_mass,
    affineCorrectedExplicitCellMeasure_eq_alignedPhysical,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

/-- The compact correction sandwich transported to the literal live selected
total mass.  The upper witness is enlarged from `M` to `M+m`, making it
strictly positive without weakening finiteness or changing any measure. -/
theorem exists_liveSelected_totalMass_sandwich
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ)
    (hsubset : HasAffineAlignedMeasurableSubsetCOV P prior epsilon) :
    ∃ m M : ℝ≥0, 0 < m ∧ 0 < M ∧
      (m : ℝ≥0∞) * (∫⁻ z in P.cell,
        affineExplicitFibrewisePhysicalWeight
          (affineAnchoredStratumCenter P.R.A 0) z ∂volume) ≤
        affineLiveSelectedCellMeasure P prior epsilon Set.univ ∧
      affineLiveSelectedCellMeasure P prior epsilon Set.univ ≤
        (M : ℝ≥0∞) * (∫⁻ z in P.cell,
          affineExplicitFibrewisePhysicalWeight
            (affineAnchoredStratumCenter P.R.A 0) z ∂volume) := by
  obtain ⟨m, M, hm, hlower, hupper⟩ :=
    exists_lintegral_alignedPhysicalWeight_sandwich P prior epsilon
  let M' : ℝ≥0 := M + m
  have hM' : 0 < M' := by
    dsimp only [M']
    positivity
  have hmass := affineLiveSelectedCellMeasure_univ_eq_alignedPhysical
    P prior epsilon hsubset
  refine ⟨m, M', hm, hM', ?_, ?_⟩
  · exact hlower.trans_eq hmass.symm
  · calc
      affineLiveSelectedCellMeasure P prior epsilon Set.univ =
          (∫⁻ z in P.cell,
            affineAlignedPhysicalWeight P prior epsilon z ∂volume) := hmass
      _ ≤ (M : ℝ≥0∞) * (∫⁻ z in P.cell,
          affineExplicitFibrewisePhysicalWeight
            (affineAnchoredStratumCenter P.R.A 0) z ∂volume) := hupper
      _ ≤ (M' : ℝ≥0∞) * (∫⁻ z in P.cell,
          affineExplicitFibrewisePhysicalWeight
            (affineAnchoredStratumCenter P.R.A 0) z ∂volume) := by
        apply mul_le_mul_left
        have hMM : M ≤ M' := by
          dsimp only [M']
          exact le_add_right (le_refl M)
        exact_mod_cast hMM

end
end VPSP.N1AffineLiveSelectedMassSandwich20260924

#print axioms VPSP.N1AffineLiveSelectedMassSandwich20260924.affineLiveSelectedCellMeasure_univ_eq_alignedPhysical
#print axioms VPSP.N1AffineLiveSelectedMassSandwich20260924.exists_liveSelected_totalMass_sandwich
