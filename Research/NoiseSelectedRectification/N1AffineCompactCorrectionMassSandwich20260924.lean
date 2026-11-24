import Research.NoiseSelectedRectification.N1AffineLiveCorrectionRealization20260924
import Research.NoiseSelectedRectification.G2_2AffineC1AlignedDeterminantBound20260924
import Research.NoiseSelectedRectification.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
import Research.NoiseSelectedRectification.G2_2AffineSelectedGlobalCoordinateBallMeasurable20260924
import Research.NoiseSelectedRectification.G2_2AffineCertifiedNormalTubeChargeClosure20260924

/-!
# Compact bounds and mass sandwich for the live affine correction

Although the aligned physical cell is an open coordinate square, it lies in
the inverse image of the corresponding closed coordinate square.  That hull
is compact because the global affine coordinate inverse is continuous.  The
real correction is globally continuous and strictly positive, hence it has a
positive minimum and a finite maximum on this same compact hull.

The resulting constants sandwich the corrected/aligned physical mass between
constant multiples of the literal translated-raw mass.  Any exact live COV
identity transports the same bounds to the live selected local mass.
-/

namespace VPSP.N1AffineCompactCorrectionMassSandwich20260924

open Set MeasureTheory Topology
open scoped ENNReal NNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSSourceLocalNormalSectionEstimate
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineSelectedGlobalCoordinateBallMeasurable20260924
open VPSP.G2_2AffineSelectedGlobalCoordinateRectangle20260924
open VPSP.G2_2AffineSelectedSquareRawFrozenCOV20260924
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineAlignedPhysicalInverseCOV20260924
open VPSP.G2_2AffineCertifiedNormalTubeChargeClosure20260924
open VPSP.G2_2AffineC1AlignedDeterminantBound20260924
open VPSP.N1AffineExplicitFibrewiseLocalMass20260924
open VPSP.N1AffineLiveScalarNormalizerMiddleware20260924
open VPSP.N1AffineLiveCorrectionRealization20260924
open VPSP.N1AffineTranslatedRawLiveSelectedBridge20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- Closed physical hull of the literal open aligned square. -/
def affineAlignedPhysicalClosedHull
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) : Set Plane :=
  affineSheetGlobalProductCoordinateInv ''
    affineClosedCoordinateSquare
      (affineSheetGlobalProductCoordinate
        (P.R.A.allocation.anchored.center 0 : Plane)) P.squareRadius

theorem isCompact_affineAlignedPhysicalClosedHull
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    IsCompact (affineAlignedPhysicalClosedHull P) := by
  exact (isCompact_affineClosedCoordinateSquare _ _).image
    continuous_affineSheetGlobalProductCoordinateInv

theorem affineAlignedPhysicalClosedHull_nonempty
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    (affineAlignedPhysicalClosedHull P).Nonempty := by
  refine ⟨P.R.A.allocation.anchored.center 0, ?_⟩
  refine ⟨affineSheetGlobalProductCoordinate
    (P.R.A.allocation.anchored.center 0 : Plane), ?_, ?_⟩
  · have hr := P.window.criterion.square_radius_pos
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · exact affineSheetGlobalProductCoordinate_left_inv _

theorem affineAligned_cell_subset_closedHull
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    P.cell ⊆ affineAlignedPhysicalClosedHull P := by
  intro z hz
  refine ⟨affineSheetGlobalProductCoordinate z, ?_, ?_⟩
  · change affineSheetGlobalProductCoordinate z ∈
      affineCoordinateSquare
        (affineSheetGlobalProductCoordinate
          (P.R.A.allocation.anchored.center 0 : Plane)) P.squareRadius at hz
    exact ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩
  · exact affineSheetGlobalProductCoordinate_left_inv z

/-- The globally continuous positive real correction has uniform positive
lower and finite upper bounds on the open cell via its compact closed hull. -/
theorem exists_affineAlignedPhysicalRealCorrection_bounds
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :
    ∃ m M : ℝ≥0, 0 < m ∧
      ∀ z ∈ P.cell,
        (m : ℝ) ≤ affineAlignedPhysicalRealCorrection P prior epsilon z ∧
        affineAlignedPhysicalRealCorrection P prior epsilon z ≤ (M : ℝ) := by
  let K := affineAlignedPhysicalClosedHull P
  have hK : IsCompact K := isCompact_affineAlignedPhysicalClosedHull P
  have hKne : K.Nonempty := affineAlignedPhysicalClosedHull_nonempty P
  have hcont : ContinuousOn
      (affineAlignedPhysicalRealCorrection P prior epsilon) K :=
    (continuous_affineAlignedPhysicalRealCorrection P prior epsilon).continuousOn
  obtain ⟨zmin, hzmin, hmin⟩ := hK.exists_isMinOn hKne hcont
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont
  let m : ℝ≥0 := ⟨affineAlignedPhysicalRealCorrection P prior epsilon zmin,
    (affineAlignedPhysicalRealCorrection_pos P prior epsilon zmin).le⟩
  let M : ℝ≥0 := ⟨max B 0, le_max_right _ _⟩
  refine ⟨m, M, ?_, ?_⟩
  · exact_mod_cast affineAlignedPhysicalRealCorrection_pos P prior epsilon zmin
  · intro z hz
    have hzK : z ∈ K := affineAligned_cell_subset_closedHull P hz
    refine ⟨hmin hzK, ?_⟩
    calc
      affineAlignedPhysicalRealCorrection P prior epsilon z =
          ‖affineAlignedPhysicalRealCorrection P prior epsilon z‖ := by
        symm
        exact Real.norm_of_nonneg
          (affineAlignedPhysicalRealCorrection_pos P prior epsilon z).le
      _ ≤ B := hB z hzK
      _ ≤ max B 0 := le_max_left _ _

/-- The same constants sandwich the aligned/corrected density integral by
constant multiples of the translated-raw integral on the exact open cell. -/
theorem exists_lintegral_alignedPhysicalWeight_sandwich
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :
    ∃ m M : ℝ≥0, 0 < m ∧
      (m : ℝ≥0∞) * (∫⁻ z in P.cell,
        affineExplicitFibrewisePhysicalWeight
          (affineAnchoredStratumCenter P.R.A 0) z ∂volume) ≤
        (∫⁻ z in P.cell, affineAlignedPhysicalWeight P prior epsilon z ∂volume) ∧
      (∫⁻ z in P.cell, affineAlignedPhysicalWeight P prior epsilon z ∂volume) ≤
        (M : ℝ≥0∞) * (∫⁻ z in P.cell,
          affineExplicitFibrewisePhysicalWeight
            (affineAnchoredStratumCenter P.R.A 0) z ∂volume) := by
  obtain ⟨m, M, hm, hbounds⟩ :=
    exists_affineAlignedPhysicalRealCorrection_bounds P prior epsilon
  have halignedMeasurable :
      Measurable (affineAlignedPhysicalWeight P prior epsilon) := by
    rw [show affineAlignedPhysicalWeight P prior epsilon =
        fun z => ENNReal.ofReal
          (affineAlignedPhysicalRealWeight P prior epsilon z) by
      funext z
      exact affineAlignedPhysicalWeight_eq_ofReal_realWeight P prior epsilon z]
    exact (continuous_affineAlignedPhysicalRealWeight
      P prior epsilon).measurable.ennreal_ofReal
  have hrawMeasurable := measurable_affineExplicitFibrewisePhysicalWeight
    (affineAnchoredStratumCenter P.R.A 0)
  refine ⟨m, M, hm, ?_, ?_⟩
  · rw [← lintegral_const_mul _ hrawMeasurable]
    apply setLIntegral_mono halignedMeasurable
    intro z hz
    rw [← affineAlignedPhysicalCorrection_mul_explicit P prior epsilon z]
    rw [affineAlignedPhysicalCorrection_eq_ofReal_realCorrection,
      ← ENNReal.ofReal_coe_nnreal]
    exact mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (hbounds z hz).1) _
  · rw [← lintegral_const_mul _ hrawMeasurable]
    apply setLIntegral_mono (measurable_const.mul hrawMeasurable)
    intro z hz
    rw [← affineAlignedPhysicalCorrection_mul_explicit P prior epsilon z]
    rw [affineAlignedPhysicalCorrection_eq_ofReal_realCorrection]
    exact mul_le_mul_left
      (ENNReal.ofReal_le_coe.mpr (hbounds z hz).2) _

end
end VPSP.N1AffineCompactCorrectionMassSandwich20260924

#print axioms VPSP.N1AffineCompactCorrectionMassSandwich20260924.isCompact_affineAlignedPhysicalClosedHull
#print axioms VPSP.N1AffineCompactCorrectionMassSandwich20260924.exists_affineAlignedPhysicalRealCorrection_bounds
#print axioms VPSP.N1AffineCompactCorrectionMassSandwich20260924.exists_lintegral_alignedPhysicalWeight_sandwich
