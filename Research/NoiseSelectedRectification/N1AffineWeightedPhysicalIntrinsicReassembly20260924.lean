import Research.NoiseSelectedRectification.N1AffineIntegrableSeparableEnvelope20260924
import Research.NoiseSelectedRectification.N1AffineCoefficientDirectionMiddleware20260924
import Research.NoiseSelectedRectification.N1AffineLiteralOneTimeAmbientReassembly20260924

/-!
# Weighted physical affine reassembly with one literal pair owner

The exact fixed-centre physical COV and the separable Gaussian envelope are
combined on the concrete all-pair tangent bases.  A pair is encoded only by
`Nat.pair` when entering the pre-existing natural-index disjointification and
is decoded by the same `Nat.unpair` family.  The physical cell, translated
physical weight, tangent Gaussian, coefficient, and cross-image therefore
retain one literal index throughout.

The final intrinsic estimate has one explicit analytic premise: on each
owned tangent base, the tangent Gaussian is bounded above by that pair's
floor coefficient.  This is the direction required by integration.  It is
not inferred from the existing lower-floor inequality.
-/

namespace VPSP.N1AffineWeightedPhysicalIntrinsicReassembly20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCountableOwnershipCover VPSP.P2NSRSClosedGridTaylor
open VPSP.P2NSRSIntrinsicGqBudget VPSP.P2NSRSCanonicalSliceCharge
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineCrossIndexedOneTimeImageReassembly20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineCoupledNormalEnvelope20260923
open VPSP.G2_2AffineSheetCanonicalLabelDimension20260924
open VPSP.N1AffineDisjointifiedPositiveSquareCOV20260924
open VPSP.N1AffineExplicitFibrewisePhysicalReassembly20260924
open VPSP.N1AffineExplicitFibrewiseLocalMass20260924
open VPSP.N1AffineUniformNormalConstant20260924
open VPSP.N1AffineFibrewiseDisjointifiedAmbientReassembly20260924
open VPSP.N1AffineJointImageTangentBaseProducer20260924
open VPSP.N1AffineCoefficientDirectionMiddleware20260924
open VPSP.N1AffineIntegrableSeparableEnvelope20260924
open VPSP.N1AffineLiteralOneTimeAmbientReassembly20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- The one natural-index family used by the exact physical COV.  Decoding
recovers the literal pair-indexed tangent base. -/
def affineEncodedJointImageTangentBase
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) : Set ℝ :=
  affineJointImageTangentBase A hnonescape hne (Nat.unpair n)

theorem measurableSet_affineEncodedJointImageTangentBase
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    MeasurableSet (affineEncodedJointImageTangentBase A hnonescape hne n) :=
  measurableSet_affineJointImageTangentBase A hnonescape hne (Nat.unpair n)

/-- The one physical pair cell used in both the local and global statements. -/
def affineWeightedPhysicalPairCell
    (qPhysical : affineSheetPlaneStratum ()) (R : ℝ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (p : ℕ × ℕ) : Set Plane :=
  affineExplicitFibrewisePhysicalCell qPhysical
    (affineUniformNormalWindow R)
    (affineEncodedJointImageTangentBase A hnonescape hne)
    (Nat.pair p.1 p.2)

theorem measurableSet_affineWeightedPhysicalPairCell
    (qPhysical : affineSheetPlaneStratum ()) (R : ℝ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (p : ℕ × ℕ) :
    MeasurableSet
      (affineWeightedPhysicalPairCell qPhysical R A hnonescape hne p) := by
  exact measurableSet_affineExplicitFibrewisePhysicalCell qPhysical
    measurableSet_Icc (affineEncodedJointImageTangentBase A hnonescape hne)
    (measurableSet_affineEncodedJointImageTangentBase A hnonescape hne)
    (Nat.pair p.1 p.2)

theorem pairwiseDisjoint_affineWeightedPhysicalPairCell
    (qPhysical : affineSheetPlaneStratum ()) (R : ℝ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    Pairwise (Function.onFun Disjoint
      (affineWeightedPhysicalPairCell qPhysical R A hnonescape hne)) := by
  intro p r hpr
  apply pairwiseDisjoint_affineExplicitFibrewisePhysicalCell qPhysical
    (affineUniformNormalWindow R)
    (affineEncodedJointImageTangentBase A hnonescape hne)
  intro hencoded
  apply hpr
  have hdecoded := congrArg Nat.unpair hencoded
  simpa only [Nat.unpair_pair] using hdecoded

/-- A common finite normal constant, independent of the physical centre,
window radius, and pair index.  Using the full-axis Gaussian makes every
finite-window estimate a restriction of the same object. -/
def affineWeightedNormalConstant : ℝ≥0∞ :=
  ∫⁻ a : ℝ, affineSeparableNormalEnvelope a ∂volume

theorem affineWeightedNormalConstant_lt_top :
    affineWeightedNormalConstant < ∞ :=
  lintegral_affineSeparableNormalEnvelope_lt_top

/-- Exact physical COV followed by the product envelope.  The right side is
the tangent Gaussian integral over the same decoded owner used by the cell. -/
theorem lintegral_affineWeightedPhysicalPairCell_le_tangentGaussian
    (qPhysical : affineSheetPlaneStratum ()) (R : ℝ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (p : ℕ × ℕ) :
    (∫⁻ z in affineWeightedPhysicalPairCell qPhysical R A hnonescape hne p,
      affineExplicitFibrewisePhysicalWeight qPhysical z ∂volume) ≤
      affineWeightedNormalConstant *
        ∫⁻ t in pairDisjointifiedTangentBase
          (affineJointImageTangentBase A hnonescape hne) p,
          affineSeparableTangentEnvelope t ∂volume := by
  unfold affineWeightedPhysicalPairCell
  unfold affineUniformNormalWindow
  rw [lintegral_affineExplicitFibrewisePhysicalWeight_eq_coordinate
    qPhysical measurableSet_Icc
    (VPSP.N1AffineWeightedPhysicalIntrinsicReassembly20260924.affineEncodedJointImageTangentBase
      A hnonescape hne)
    (VPSP.N1AffineWeightedPhysicalIntrinsicReassembly20260924.measurableSet_affineEncodedJointImageTangentBase
      A hnonescape hne)
    (Nat.pair p.1 p.2)]
  calc
    (∫⁻ u in fibrewiseDisjointifiedCoordinateCell
        (affineUniformNormalWindow R)
        (fun n => affineJointImageTangentBase A hnonescape hne (Nat.unpair n))
        (Nat.pair p.1 p.2),
      affineCoupledDensity u.1 u.2 ∂((volume : Measure ℝ).prod volume)) ≤
        (∫⁻ a in affineUniformNormalWindow R,
          affineSeparableNormalEnvelope a ∂volume) *
        (∫⁻ t in pairDisjointifiedTangentBase
          (affineJointImageTangentBase A hnonescape hne) p,
          affineSeparableTangentEnvelope t ∂volume) := by
      simpa only [fibrewiseDisjointifiedCoordinateCell, pairDisjointifiedTangentBase]
        using lintegral_affineCoupledDensity_productCylinder_le_separableProduct
          (affineUniformNormalWindow R)
          (pairDisjointifiedTangentBase
            (affineJointImageTangentBase A hnonescape hne) p)
          measurableSet_Icc
          (measurableSet_pairDisjointifiedTangentBase
            (affineJointImageTangentBase A hnonescape hne)
            (measurableSet_affineJointImageTangentBase A hnonescape hne) p)
    _ ≤ affineWeightedNormalConstant *
        (∫⁻ t in pairDisjointifiedTangentBase
          (affineJointImageTangentBase A hnonescape hne) p,
          affineSeparableTangentEnvelope t ∂volume) := by
      gcongr
      simpa only [affineWeightedNormalConstant, setLIntegral_univ] using
        (lintegral_mono_set (μ := volume)
          (f := affineSeparableNormalEnvelope)
          (Set.subset_univ (affineUniformNormalWindow R)))

/-- Pointwise domination on the same owned tangent base is the exact
middleware needed to convert the weighted tangent integral into the literal
same-index intrinsic charge. -/
theorem lintegral_affineWeightedPhysicalPairCell_le_sameCrossImage
    (qPhysical : affineSheetPlaneStratum ()) (R : ℝ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (c : ℕ → ℝ≥0∞) (p : ℕ × ℕ)
    (hweight : ∀ t ∈ pairDisjointifiedTangentBase
      (affineJointImageTangentBase A hnonescape hne) p,
      affineSeparableTangentEnvelope t ≤ c p.1) :
    (∫⁻ z in affineWeightedPhysicalPairCell qPhysical R A hnonescape hne p,
      affineExplicitFibrewisePhysicalWeight qPhysical z ∂volume) ≤
      affineWeightedNormalConstant *
        (c p.1 * Measure.euclideanHausdorffMeasure 1
          (affineJointImage A hnonescape hne p)) := by
  exact (lintegral_affineWeightedPhysicalPairCell_le_tangentGaussian
    qPhysical R A hnonescape hne p).trans (by
      gcongr
      exact lintegral_baseWeight_le_coefficient_mul_sameCrossImage
        A hnonescape hne c p affineSeparableTangentEnvelope
        measurable_affineSeparableGaussianEnvelope hweight)

/-- Conditional closure of the literal one-time intrinsic reassembly.  The
two coefficient premises deliberately retain their opposite roles: `hfloor`
is a lower bound for intrinsic density, while `hweight` is an upper bound for
the tangent Gaussian on the exact owned base. -/
theorem lintegral_iUnion_affineWeightedPhysicalPairCell_le_intrinsicMeasure
    (qIntrinsic : ℕ) (qPhysical : affineSheetPlaneStratum ()) (R : ℝ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (c : ℕ → ℝ≥0∞)
    (hfloor : ∀ i, ∀ z ∈ A.allocation.floorDomain i, c i ≤ ENNReal.ofReal
      (closedGridDerivedIntrinsicGqIntegrand qIntrinsic affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1 z))
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (hweight : ∀ p t, t ∈ pairDisjointifiedTangentBase
      (affineJointImageTangentBase A hnonescape hne) p →
      affineSeparableTangentEnvelope t ≤ c p.1) :
    (∫⁻ z in ⋃ p,
      affineWeightedPhysicalPairCell qPhysical R A hnonescape hne p,
      affineExplicitFibrewisePhysicalWeight qPhysical z ∂volume) ≤
      affineWeightedNormalConstant *
        intrinsicMeasure qIntrinsic affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility affineSheetStratumDim
          affineSheetNSRSSkeleton.zeroFibre := by
  exact lintegral_iUnion_affineCells_le_normalConstant_mul_intrinsicMeasure
    qIntrinsic A c hfloor hnonescape hne
    (affineWeightedPhysicalPairCell qPhysical R A hnonescape hne)
    (measurableSet_affineWeightedPhysicalPairCell
      qPhysical R A hnonescape hne)
    (pairwiseDisjoint_affineWeightedPhysicalPairCell
      qPhysical R A hnonescape hne)
    (affineExplicitFibrewisePhysicalWeight qPhysical)
    affineWeightedNormalConstant
    (fun p => lintegral_affineWeightedPhysicalPairCell_le_sameCrossImage
      qPhysical R A hnonescape hne c p (hweight p))

end
end VPSP.N1AffineWeightedPhysicalIntrinsicReassembly20260924

#print axioms VPSP.N1AffineWeightedPhysicalIntrinsicReassembly20260924.affineWeightedNormalConstant_lt_top
#print axioms VPSP.N1AffineWeightedPhysicalIntrinsicReassembly20260924.lintegral_affineWeightedPhysicalPairCell_le_tangentGaussian
#print axioms VPSP.N1AffineWeightedPhysicalIntrinsicReassembly20260924.lintegral_affineWeightedPhysicalPairCell_le_sameCrossImage
#print axioms VPSP.N1AffineWeightedPhysicalIntrinsicReassembly20260924.lintegral_iUnion_affineWeightedPhysicalPairCell_le_intrinsicMeasure
