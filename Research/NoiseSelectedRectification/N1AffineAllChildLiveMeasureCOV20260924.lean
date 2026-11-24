import Research.NoiseSelectedRectification.N1AffineSetwiseRelativeInteriorCoreCoverObstruction20260924
import Research.NoiseSelectedRectification.N1AffineVariableCorrectionNormalizedTransport20260924
import Research.NoiseSelectedRectification.N1AffinePhysicalToSelectedProductMeasurability20260924

/-!
# Child-independent live measure-COV view for affine normal-tube cells

The canonical child occurs in an aligned cell only through its area/charge
certificate.  The selected-coordinate inverse COV uses the retained
allocation, centre, local window and physical square, but never inspects that
canonical-child index.  This module records that separation as a typed view.

Every pair-specific all-child cell projects to the same COV view without
changing its allocation, centre, square, selected map, density or measure.
The final theorem consumes an exact subsetwise integral COV on that literal
view and produces both the measure pushforward and its normalized version.
It does not manufacture the analytic subsetwise integral identity.
-/

namespace VPSP.N1AffineAllChildLiveMeasureCOV20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1RankSelectedInverseTubeDifferential
open VPSP.P1RankSelectedProductChartRegularity
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSSourceLocalNormalSectionEstimate
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineAlignedPhysicalInverseCOV20260924
open VPSP.G2_2AffineCertifiedNormalTubeChargeClosure20260924
open VPSP.G2_2AffineCommonWindowRetainedAllocation20260924
open VPSP.G2_2AffineRetainedRadiusAreaCertificate20260924
open VPSP.G2_2AffineSelectedSquareAreaBallShrink20260924
open VPSP.G2_2AffineSelectedSquareRawFrozenCOV20260924
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2FrozenHaarGaussianDensityMatch20260923
open VPSP.N1AffineExplicitFibrewiseLocalMass20260924
open VPSP.N1AffineTranslatedRawLiveSelectedBridge20260924
open VPSP.N1AffineLiveScalarNormalizerMiddleware20260924
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924
open VPSP.N1AffineSetwiseRelativeInteriorCoreCoverObstruction20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- The exact fields used by the live selected-coordinate COV.  In
particular, this structure has no canonical-child field and no area
certificate. -/
structure AffineAlignedNormalTubeCOVData (q : ℕ) where
  R : AffineCommonWindowRetainedAllocation q
  covRadius : ℝ
  covShift : ℝ
  squareRadius : ℝ
  window : AffineSelectedSquareCommonCertifiedWindow R.A 0
    (R.commonInverseWindow 0)
    (Classical.choice (exists_affineAnchoredCertifiedAreaWindow R.A 0))
    covRadius covShift squareRadius

/-- Forget only the child-specific area certificate of the old child-zero
cell. -/
def affineAlignedFirstNormalTubeCellToCOVData
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    AffineAlignedNormalTubeCOVData q where
  R := P.R
  covRadius := P.covRadius
  covShift := P.covShift
  squareRadius := P.squareRadius
  window := P.window

/-- Forget only the external-child area certificate and pair-localization
payload of an all-child cell.  All literal COV data are retained. -/
def affinePairAlignedNormalTubeCellToCOVData
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {p : ℕ × ℕ} {q : ℕ}
    (P : AffinePairAlignedNormalTubeCell A hnonescape hne p q) :
    AffineAlignedNormalTubeCOVData q where
  R := P.R
  covRadius := P.covRadius
  covShift := P.covShift
  squareRadius := P.squareRadius
  window := P.window

/-- The literal physical square of a child-independent COV view. -/
abbrev AffineAlignedNormalTubeCOVData.cell {q : ℕ}
    (P : AffineAlignedNormalTubeCOVData q) : Set Plane :=
  affineSquareAmbientPullback
    (affineSheetGlobalProductCoordinate
      (P.R.A.allocation.anchored.center 0 : Plane)) P.squareRadius

theorem AffineAlignedNormalTubeCOVData.cell_measurable {q : ℕ}
    (P : AffineAlignedNormalTubeCOVData q) : MeasurableSet P.cell := by
  exact measurableSet_affineSquareAmbientPullback _ _

theorem AffineAlignedNormalTubeCOVData.cell_subset_localSource {q : ℕ}
    (P : AffineAlignedNormalTubeCOVData q) :
    P.cell ⊆ localCOVCellSource
      (affineAnchoredStratumCenter P.R.A 0 : Plane) P.covRadius := by
  exact P.window.criterion.square_subset_local

/-- The dependent selected product space at the retained centre. -/
abbrev AffineAlignedNormalTubeCOVData.SelectedProductSpace {q : ℕ}
    (P : AffineAlignedNormalTubeCOVData q) :=
  SourceNormal affineSheetNSRSSkeleton
      (P.R.A.allocation.anchored.center 0 : Plane) ×
    SourceTangent affineSheetNSRSSkeleton
      (P.R.A.allocation.anchored.center 0 : Plane)

/-- The same literal rank-selected coordinate used by the child-zero API. -/
def AffineAlignedNormalTubeCOVData.physicalToSelected {q : ℕ}
    (P : AffineAlignedNormalTubeCOVData q) :
    Plane → P.SelectedProductSpace :=
  rankSelectedOrthogonalProductChart affineSheetNSRSSkeleton.forward
    (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
    (P.R.A.allocation.anchored.center 0 : Plane)

theorem AffineAlignedNormalTubeCOVData.measurable_physicalToSelected {q : ℕ}
    (P : AffineAlignedNormalTubeCOVData q) :
    Measurable P.physicalToSelected := by
  rw [AffineAlignedNormalTubeCOVData.physicalToSelected,
    ← rankSelectedProductCoordinate_eq_chart]
  exact
    (contDiff_rankSelectedProductCoordinate
      affineSheetNSRSSkeleton.forward
      (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
      (P.R.A.allocation.anchored.center 0)).continuous.measurable

/-- Physical Gaussian-likelihood density.  Its formula contains neither the
canonical child nor any area certificate. -/
abbrev AffineAlignedNormalTubeCOVData.physicalWeight {q : ℕ}
    (_P : AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (y : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal ((prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight y) *
    residualGaussianLikelihood affineSheetNSRSSkeleton epsilon y)

/-- Live inverse-Jacobian density at the retained centre. -/
abbrev AffineAlignedNormalTubeCOVData.liveInverseCOVDensity {q : ℕ}
    (P : AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (w : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal
    (|(fderiv ℝ (fun v =>
        euclideanRankSelectedProductCoordinateLocalInverse affineSheetNSRSSkeleton.forward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (P.R.A.allocation.anchored.center 0 : Plane)
          ((euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward
            (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
            (P.R.A.allocation.anchored.center 0 : Plane)) v)) w).det| *
      ((prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight
        (euclideanRankSelectedProductCoordinateLocalInverse affineSheetNSRSSkeleton.forward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (P.R.A.allocation.anchored.center 0 : Plane)
          ((euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward
            (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
            (P.R.A.allocation.anchored.center 0 : Plane)) w))) *
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon
          (euclideanRankSelectedProductCoordinateLocalInverse affineSheetNSRSSkeleton.forward
            (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
            (P.R.A.allocation.anchored.center 0 : Plane)
            ((euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward
              (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
              (P.R.A.allocation.anchored.center 0 : Plane)) w))))

/-- Exact selected product cell paired with the view's physical square. -/
abbrev AffineAlignedNormalTubeCOVData.selectedProductCell {q : ℕ}
    (P : AffineAlignedNormalTubeCOVData q) :=
  canonicalOwnedCoordinateSubcell affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    (P.R.A.allocation.anchored.center 0 : Plane) P.cell

/-- Exact frozen-Haar pullback of the live inverse-COV density. -/
abbrev AffineAlignedNormalTubeCOVData.liveSelectedProductWeight {q : ℕ}
    (P : AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :=
  frozenHaarPulledProductDensity
    (euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward
      (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
      (P.R.A.allocation.anchored.center 0 : Plane))
    (P.liveInverseCOVDensity prior epsilon)

/-- Exact pointwise correction from the explicit translated density to the
physical Gaussian-likelihood numerator. -/
def AffineAlignedNormalTubeCOVData.physicalCorrection {q : ℕ}
    (P : AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (z : Plane) : ℝ≥0∞ :=
  P.physicalWeight prior epsilon z /
    affineExplicitFibrewisePhysicalWeight
      (affineAnchoredStratumCenter P.R.A 0) z

theorem AffineAlignedNormalTubeCOVData.physicalCorrection_mul_explicit
    {q : ℕ} (P : AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (z : Plane) :
    P.physicalCorrection prior epsilon z *
        affineExplicitFibrewisePhysicalWeight
          (affineAnchoredStratumCenter P.R.A 0) z =
      P.physicalWeight prior epsilon z := by
  unfold AffineAlignedNormalTubeCOVData.physicalCorrection
  exact ENNReal.div_mul_cancel
    (affineExplicitFibrewisePhysicalWeight_pos
      (affineAnchoredStratumCenter P.R.A 0) z).ne'
    (affineExplicitFibrewisePhysicalWeight_ne_top
      (affineAnchoredStratumCenter P.R.A 0) z)

/-- Corrected explicit numerator on the exact all-child physical cell. -/
def AffineAlignedNormalTubeCOVData.correctedExplicitCellMeasure {q : ℕ}
    (P : AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) : Measure Plane :=
  ((volume : Measure Plane).restrict P.cell).withDensity fun z =>
    P.physicalCorrection prior epsilon z *
      affineExplicitFibrewisePhysicalWeight
        (affineAnchoredStratumCenter P.R.A 0) z

/-- Live selected numerator on the exact product cell. -/
def AffineAlignedNormalTubeCOVData.liveSelectedCellMeasure {q : ℕ}
    (P : AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) : Measure P.SelectedProductSpace :=
  (((volume : Measure (SourceNormal affineSheetNSRSSkeleton
      (P.R.A.allocation.anchored.center 0 : Plane))).prod volume).restrict
        P.selectedProductCell).withDensity
    (P.liveSelectedProductWeight prior epsilon)

/-! The following reductions audit the literal relation with the registered
child-zero API.  They are definitional equalities: projecting to the COV view
does not transport across an isomorphism or replace any mathematical object. -/

theorem first_toCOVData_cell
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    (affineAlignedFirstNormalTubeCellToCOVData P).cell = P.cell := rfl

theorem first_toCOVData_physicalToSelected
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    (affineAlignedFirstNormalTubeCellToCOVData P).physicalToSelected =
      affineAlignedPhysicalToSelectedProduct P := rfl

theorem first_toCOVData_physicalWeight
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :
    (affineAlignedFirstNormalTubeCellToCOVData P).physicalWeight prior epsilon =
      affineAlignedPhysicalWeight P prior epsilon := rfl

theorem first_toCOVData_liveInverseCOVDensity
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :
    (affineAlignedFirstNormalTubeCellToCOVData P).liveInverseCOVDensity prior epsilon =
      affineAlignedLiveInverseCOVDensity P prior epsilon := rfl

theorem first_toCOVData_selectedProductCell
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    (affineAlignedFirstNormalTubeCellToCOVData P).selectedProductCell =
      affineAlignedSelectedProductCell P := rfl

theorem first_toCOVData_liveSelectedProductWeight
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :
    (affineAlignedFirstNormalTubeCellToCOVData P).liveSelectedProductWeight prior epsilon =
      affineAlignedLiveSelectedProductWeight P prior epsilon := rfl

theorem first_toCOVData_physicalCorrection
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :
    (affineAlignedFirstNormalTubeCellToCOVData P).physicalCorrection prior epsilon =
      affineAlignedPhysicalCorrection P prior epsilon := rfl

theorem first_toCOVData_correctedExplicitCellMeasure
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :
    (affineAlignedFirstNormalTubeCellToCOVData P).correctedExplicitCellMeasure prior epsilon =
      affineCorrectedExplicitCellMeasure P prior epsilon := rfl

theorem first_toCOVData_liveSelectedCellMeasure
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :
    (affineAlignedFirstNormalTubeCellToCOVData P).liveSelectedCellMeasure prior epsilon =
      affineLiveSelectedCellMeasure P prior epsilon := rfl

theorem AffineAlignedNormalTubeCOVData.correctedExplicitCellMeasure_eq_physical
    {q : ℕ} (P : AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :
    P.correctedExplicitCellMeasure prior epsilon =
      ((volume : Measure Plane).restrict P.cell).withDensity
        (P.physicalWeight prior epsilon) := by
  unfold AffineAlignedNormalTubeCOVData.correctedExplicitCellMeasure
  congr 1
  funext z
  exact P.physicalCorrection_mul_explicit prior epsilon z

/-- Physical restriction selected by one measurable product set. -/
def AffineAlignedNormalTubeCOVData.physicalSubset {q : ℕ}
    (P : AffineAlignedNormalTubeCOVData q)
    (S : Set P.SelectedProductSpace) : Set Plane :=
  P.cell ∩ P.physicalToSelected ⁻¹' S

/-- Exact subsetwise integral statement needed by measure COV. -/
def HasAffineAllChildIntegralSubsetCOV {q : ℕ}
    (P : AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) : Prop :=
  ∀ S : Set P.SelectedProductSpace, MeasurableSet S →
    (∫⁻ z in P.physicalSubset S, P.physicalWeight prior epsilon z ∂volume) =
      ∫⁻ w in P.selectedProductCell ∩ S,
        P.liveSelectedProductWeight prior epsilon w ∂
          ((volume : Measure (SourceNormal affineSheetNSRSSkeleton
            (P.R.A.allocation.anchored.center 0 : Plane))).prod volume)

/-- Exact measure-level subset COV on a child-independent view. -/
def HasAffineAllChildMeasurableSubsetCOV {q : ℕ}
    (P : AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) : Prop :=
  ∀ S : Set P.SelectedProductSpace, MeasurableSet S →
    P.correctedExplicitCellMeasure prior epsilon
        (P.physicalToSelected ⁻¹' S) =
      P.liveSelectedCellMeasure prior epsilon S

set_option maxHeartbeats 400000 in
/-- The analytic integral identity on every measurable selected subset is
consumed into the exact measure-level COV.  No child index occurs. -/
theorem hasAffineAllChildMeasurableSubsetCOV_of_integral
    {q : ℕ} (P : AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ)
    (hIntegral : HasAffineAllChildIntegralSubsetCOV P prior epsilon) :
    HasAffineAllChildMeasurableSubsetCOV P prior epsilon := by
  intro S hS
  have hpre : MeasurableSet (P.physicalToSelected ⁻¹' S) :=
    hS.preimage P.measurable_physicalToSelected
  calc
    P.correctedExplicitCellMeasure prior epsilon
          (P.physicalToSelected ⁻¹' S) =
        (((volume : Measure Plane).restrict P.cell).withDensity
          (P.physicalWeight prior epsilon))
          (P.physicalToSelected ⁻¹' S) := by
            exact congrArg (fun μ : Measure Plane =>
              μ (P.physicalToSelected ⁻¹' S))
              (P.correctedExplicitCellMeasure_eq_physical prior epsilon)
    _ = ∫⁻ z in P.physicalSubset S,
          P.physicalWeight prior epsilon z ∂volume := by
            rw [withDensity_apply _ hpre,
              Measure.restrict_restrict hpre]
            rw [inter_comm]
            rfl
    _ = ∫⁻ w in P.selectedProductCell ∩ S,
          P.liveSelectedProductWeight prior epsilon w ∂
            ((volume : Measure (SourceNormal affineSheetNSRSSkeleton
              (P.R.A.allocation.anchored.center 0 : Plane))).prod volume) :=
        hIntegral S hS
    _ = P.liveSelectedCellMeasure prior epsilon S := by
          symm
          unfold AffineAlignedNormalTubeCOVData.liveSelectedCellMeasure
          rw [withDensity_apply _ hS, Measure.restrict_restrict hS]
          rw [inter_comm]

/-- Subsetwise COV is equivalent to the literal pushforward equality. -/
theorem hasAffineAllChildMeasurableSubsetCOV_iff_map_eq
    {q : ℕ} (P : AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :
    HasAffineAllChildMeasurableSubsetCOV P prior epsilon ↔
      Measure.map P.physicalToSelected
          (P.correctedExplicitCellMeasure prior epsilon) =
        P.liveSelectedCellMeasure prior epsilon := by
  constructor
  · intro hsubset
    ext S hS
    rw [Measure.map_apply P.measurable_physicalToSelected hS]
    exact hsubset S hS
  · intro hmeasure S hS
    rw [← hmeasure, Measure.map_apply P.measurable_physicalToSelected hS]

/-- The all-child exact COV commutes with the already registered algebraic
normalizer. -/
theorem map_normalized_correctedExplicit_eq_normalized_liveSelected
    {q : ℕ} (P : AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ)
    (hsubset : HasAffineAllChildMeasurableSubsetCOV P prior epsilon) :
    Measure.map P.physicalToSelected
        (affineNormalizeMeasure (P.correctedExplicitCellMeasure prior epsilon)) =
      affineNormalizeMeasure (P.liveSelectedCellMeasure prior epsilon) := by
  have hmeasure :=
    (hasAffineAllChildMeasurableSubsetCOV_iff_map_eq P prior epsilon).mp hsubset
  have hmass :
      P.correctedExplicitCellMeasure prior epsilon Set.univ =
        P.liveSelectedCellMeasure prior epsilon Set.univ := by
    rw [← hmeasure,
      Measure.map_apply P.measurable_physicalToSelected MeasurableSet.univ]
    simp
  unfold affineNormalizeMeasure
  rw [Measure.map_smul, hmeasure, hmass]

/-- Complete typed consumer for an arbitrary external canonical child.  The
pair cell supplies the view; the sole remaining input is the analytic
subsetwise integral COV on that literal view. -/
theorem AffinePairAlignedNormalTubeCell.exact_live_measureCOV
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {p : ℕ × ℕ} {q : ℕ}
    (P : AffinePairAlignedNormalTubeCell A hnonescape hne p q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ)
    (hIntegral : HasAffineAllChildIntegralSubsetCOV
      (affinePairAlignedNormalTubeCellToCOVData P) prior epsilon) :
    Measure.map (affinePairAlignedNormalTubeCellToCOVData P).physicalToSelected
        ((affinePairAlignedNormalTubeCellToCOVData P).correctedExplicitCellMeasure
          prior epsilon) =
      (affinePairAlignedNormalTubeCellToCOVData P).liveSelectedCellMeasure prior epsilon ∧
    Measure.map (affinePairAlignedNormalTubeCellToCOVData P).physicalToSelected
        (affineNormalizeMeasure
          ((affinePairAlignedNormalTubeCellToCOVData P).correctedExplicitCellMeasure
            prior epsilon)) =
      affineNormalizeMeasure
        ((affinePairAlignedNormalTubeCellToCOVData P).liveSelectedCellMeasure
          prior epsilon) := by
  have hsubset := hasAffineAllChildMeasurableSubsetCOV_of_integral
    (affinePairAlignedNormalTubeCellToCOVData P) prior epsilon hIntegral
  exact ⟨
    (hasAffineAllChildMeasurableSubsetCOV_iff_map_eq
      (affinePairAlignedNormalTubeCellToCOVData P) prior epsilon).mp hsubset,
    map_normalized_correctedExplicit_eq_normalized_liveSelected
      (affinePairAlignedNormalTubeCellToCOVData P) prior epsilon hsubset⟩

end
end VPSP.N1AffineAllChildLiveMeasureCOV20260924

#print axioms VPSP.N1AffineAllChildLiveMeasureCOV20260924.hasAffineAllChildMeasurableSubsetCOV_of_integral
#print axioms VPSP.N1AffineAllChildLiveMeasureCOV20260924.AffinePairAlignedNormalTubeCell.exact_live_measureCOV
