import Research.NoiseSelectedRectification.N1AffinePointwiseWeightedIntrinsicReassembly20260924
import Research.NoiseSelectedRectification.N1AffineTangentGaussianIntrinsicGq20260924

/-!
# Coefficient-free affine physical intrinsic closure

The physical weight is the translated raw density whose exact chart pullback
is the literal coupled density.  That coupled density is bounded by the
rate-one tangent Gaussian and the constant normal envelope `1`.  On a fixed
normal window the normal integral is the registered finite uniform constant.
The tangent Gaussian is pointwise bounded by the literal pulled-back
intrinsic `G_q` density, so the pair-owned tangent integrals reassemble exactly
once to an upper bound by the intrinsic measure of the zero fibre.

No constant floor coefficient occurs in this final route.
-/

namespace VPSP.N1AffineTangentGaussianPhysicalIntrinsicClosure20260924

open Set MeasureTheory
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCountableOwnershipCover VPSP.P2NSRSIntrinsicGqBudget
open VPSP.P2NSRSCanonicalSliceCharge
open VPSP.P2ActualTangentSliceArea
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineCoupledNormalEnvelope20260923
open VPSP.G2_2AffineSheetCanonicalLabelDimension20260924
open VPSP.N1AffineDisjointifiedPositiveSquareCOV20260924
open VPSP.N1AffineExplicitFibrewisePhysicalReassembly20260924
open VPSP.N1AffineExplicitFibrewiseLocalMass20260924
open VPSP.N1AffineUniformNormalConstant20260924
open VPSP.N1AffineJointImageTangentBaseProducer20260924
open VPSP.N1AffineConcreteFibrewiseFullCylinder20260924
open VPSP.N1AffinePointwiseWeightedIntrinsicReassembly20260924
open VPSP.N1AffineTangentGaussianIntrinsicGq20260924
open VPSP.P2ProductSectionDomination

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- Pair indexing of the already constructed concrete physical owners.  This
is only a reindexing by the bijection `Nat.pair`/`Nat.unpair`. -/
def affineTangentGaussianPhysicalPairCell
    (qPhysical : affineSheetPlaneStratum ()) (R : ℝ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (p : ℕ × ℕ) : Set Plane :=
  affineConcreteFibrewisePhysicalCell qPhysical R A hnonescape hne
    (Nat.pair p.1 p.2)

theorem measurableSet_affineTangentGaussianPhysicalPairCell
    (qPhysical : affineSheetPlaneStratum ()) (R : ℝ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (p : ℕ × ℕ) :
    MeasurableSet
      (affineTangentGaussianPhysicalPairCell
        qPhysical R A hnonescape hne p) :=
  measurableSet_affineConcreteFibrewisePhysicalCell
    qPhysical R A hnonescape hne (Nat.pair p.1 p.2)

theorem pairwiseDisjoint_affineTangentGaussianPhysicalPairCell
    (qPhysical : affineSheetPlaneStratum ()) (R : ℝ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    Pairwise (Function.onFun Disjoint
      (affineTangentGaussianPhysicalPairCell
        qPhysical R A hnonescape hne)) := by
  intro p r hpr
  apply pairwiseDisjoint_affineConcreteFibrewisePhysicalCell
    qPhysical R A hnonescape hne
  intro hencoded
  apply hpr
  have hdecoded := congrArg Nat.unpair hencoded
  simpa only [Nat.unpair_pair] using hdecoded

/-- The pair-indexed physical family is exactly a surjective reindexing of
the existing natural-indexed concrete family. -/
theorem iUnion_affineTangentGaussianPhysicalPairCell_eq_concrete
    (qPhysical : affineSheetPlaneStratum ()) (R : ℝ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    (⋃ p : ℕ × ℕ, affineTangentGaussianPhysicalPairCell
      qPhysical R A hnonescape hne p) =
      ⋃ n : ℕ, affineConcreteFibrewisePhysicalCell
        qPhysical R A hnonescape hne n := by
  ext z
  constructor
  · intro hz
    rcases Set.mem_iUnion.1 hz with ⟨p, hp⟩
    exact Set.mem_iUnion.2 ⟨Nat.pair p.1 p.2, by
      simpa only [affineTangentGaussianPhysicalPairCell] using hp⟩
  · intro hz
    rcases Set.mem_iUnion.1 hz with ⟨n, hn⟩
    exact Set.mem_iUnion.2 ⟨Nat.unpair n, by
      simpa only [affineTangentGaussianPhysicalPairCell, Nat.pair_unpair]
        using hn⟩

/-- Consequently, the pair-indexed union is the already registered complete
fixed-window physical cylinder, with no omitted or duplicated set points. -/
theorem iUnion_affineTangentGaussianPhysicalPairCell_eq_fullCylinder
    (qPhysical : affineSheetPlaneStratum ()) (R : ℝ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    (⋃ p : ℕ × ℕ, affineTangentGaussianPhysicalPairCell
      qPhysical R A hnonescape hne p) =
      affineExplicitProductChart qPhysical ⁻¹'
        (affineUniformNormalWindow R ×ˢ (Set.univ : Set ℝ)) := by
  rw [iUnion_affineTangentGaussianPhysicalPairCell_eq_concrete]
  exact iUnion_affineConcreteFibrewisePhysicalCell_eq_fullCylinder
    qPhysical R A hnonescape hne

/-- The exact pair reindexing inherits finite mass of the complete physical
cylinder.  The integrand remains the translated raw physical weight. -/
theorem lintegral_iUnion_affineTangentGaussianPhysicalPairCell_lt_top
    (qPhysical : affineSheetPlaneStratum ()) (R : ℝ) (hR : 0 ≤ R)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    (∫⁻ z in ⋃ p : ℕ × ℕ,
      affineTangentGaussianPhysicalPairCell
        qPhysical R A hnonescape hne p,
      affineExplicitFibrewisePhysicalWeight qPhysical z ∂volume) < ∞ := by
  rw [iUnion_affineTangentGaussianPhysicalPairCell_eq_concrete]
  exact lintegral_iUnion_affineConcreteFibrewisePhysicalCell_lt_top
    qPhysical R hR A hnonescape hne

/-- The constant normal envelope integrates to the registered finite-window
constant.  This is the small middleware joining the product estimate to the
existing normal-constant API. -/
theorem lintegral_one_affineUniformNormalWindow_le_constant
    (R : ℝ) (_hR : 0 ≤ R) :
    (∫⁻ _a in affineUniformNormalWindow R, (1 : ℝ≥0∞) ∂volume) ≤
      affineUniformNormalDeterminantConstant R := by
  simp [affineUniformNormalWindow, affineUniformNormalDeterminantConstant,
    Real.volume_Icc]
  rw [show R + R = 2 * R by ring,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Exact physical COV and the rate-one tangent envelope on one literal pair
owner.  The tangent integral is over the same base indexed by `p`. -/
theorem lintegral_affineTangentGaussianPhysicalPairCell_le
    (qPhysical : affineSheetPlaneStratum ()) (R : ℝ) (hR : 0 ≤ R)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (p : ℕ × ℕ) :
    (∫⁻ z in affineTangentGaussianPhysicalPairCell
        qPhysical R A hnonescape hne p,
      affineExplicitFibrewisePhysicalWeight qPhysical z ∂volume) ≤
      affineUniformNormalDeterminantConstant R *
        ∫⁻ t in affineJointImageTangentBase A hnonescape hne p,
          affineTangentGaussianEnvelope t ∂volume := by
  unfold affineTangentGaussianPhysicalPairCell
  unfold affineConcreteFibrewisePhysicalCell
  unfold affineUniformNormalWindow
  rw [lintegral_affineExplicitFibrewisePhysicalWeight_eq_coordinate
    qPhysical measurableSet_Icc
    (affineEncodedJointImageTangentBase A hnonescape hne)
    (measurableSet_affineEncodedJointImageTangentBase A hnonescape hne)
    (Nat.pair p.1 p.2)]
  calc
    (∫⁻ u in fibrewiseDisjointifiedCoordinateCell
        (affineUniformNormalWindow R)
        (affineEncodedJointImageTangentBase A hnonescape hne)
        (Nat.pair p.1 p.2),
      affineCoupledDensity u.1 u.2 ∂((volume : Measure ℝ).prod volume)) ≤
        (∫⁻ _a in affineUniformNormalWindow R, (1 : ℝ≥0∞) ∂volume) *
        (∫⁻ t in disjointifyCover
          (affineEncodedJointImageTangentBase A hnonescape hne)
          (Nat.pair p.1 p.2),
          affineTangentGaussianEnvelope t ∂volume) := by
      exact lintegral_sectionControlled_le_productEnvelope
        (fibrewiseDisjointifiedCoordinateCell
          (affineUniformNormalWindow R)
          (affineEncodedJointImageTangentBase A hnonescape hne)
          (Nat.pair p.1 p.2))
        (affineUniformNormalWindow R)
        (disjointifyCover
          (affineEncodedJointImageTangentBase A hnonescape hne)
          (Nat.pair p.1 p.2))
        measurableSet_Icc
        (measurableSet_disjointifyCover
          (affineEncodedJointImageTangentBase A hnonescape hne)
          (measurableSet_affineEncodedJointImageTangentBase A hnonescape hne)
          (Nat.pair p.1 p.2))
        (by rfl) (Function.uncurry affineCoupledDensity)
        (fun _ : ℝ => (1 : ℝ≥0∞)) affineTangentGaussianEnvelope
        (fun u _hu => by
          rw [one_mul]
          exact affineCoupledDensity_le_tangentGaussianEnvelope u.1 u.2)
        measurable_const measurable_affineTangentGaussianEnvelope
    _ ≤ affineUniformNormalDeterminantConstant R *
        (∫⁻ t in disjointifyCover
          (affineEncodedJointImageTangentBase A hnonescape hne)
          (Nat.pair p.1 p.2),
          affineTangentGaussianEnvelope t ∂volume) := by
      gcongr
      exact lintegral_one_affineUniformNormalWindow_le_constant R hR
    _ = affineUniformNormalDeterminantConstant R *
        (∫⁻ t in affineJointImageTangentBase A hnonescape hne p,
          affineTangentGaussianEnvelope t ∂volume) := by
      rw [disjointifyCover_affineEncodedJointImageTangentBase_eq]
      simp only [affineEncodedJointImageTangentBase, Nat.unpair_pair]

/-- The tangent Gaussian satisfies the exact pointwise premise expected by
the pointwise intrinsic reassembly, on the same pair base. -/
theorem affineTangentGaussianEnvelope_le_affineGqDensity_actualZeroSlice
    (qIntrinsic : ℕ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (p : ℕ × ℕ) (t : ℝ)
    (ht : t ∈ affineJointImageTangentBase A hnonescape hne p) :
    affineTangentGaussianEnvelope t ≤ affineGqDensity qIntrinsic
      (actualZeroSlice affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center p.1 : Plane)
        (affineConcreteActualZeroSliceLift A hnonescape hne p t)) := by
  rw [actualZeroSlice_affineConcreteLift_eq_horizontalParam
    A hnonescape hne p ht]
  exact affineTangentGaussianEnvelope_le_affineHorizontalIntrinsicGqWeight
    qIntrinsic t

/-- Coefficient-free physical mass estimate.  Every physical pair owner is
charged once, and its rate-one tangent Gaussian is absorbed pointwise by the
literal intrinsic density before the cross-images reassemble the zero fibre.
This is an inequality between masses, not an identification of the translated
raw physical weight with the intrinsic density. -/
theorem lintegral_iUnion_affineTangentGaussianPhysicalPairCell_le_intrinsicMeasure
    (qIntrinsic : ℕ)
    (qPhysical : affineSheetPlaneStratum ()) (R : ℝ) (hR : 0 ≤ R)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    (∫⁻ z in ⋃ p,
      affineTangentGaussianPhysicalPairCell
        qPhysical R A hnonescape hne p,
      affineExplicitFibrewisePhysicalWeight qPhysical z ∂volume) ≤
      affineUniformNormalDeterminantConstant R *
        intrinsicMeasure qIntrinsic affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility affineSheetStratumDim
          affineSheetNSRSSkeleton.zeroFibre := by
  rw [MeasureTheory.lintegral_iUnion
    (measurableSet_affineTangentGaussianPhysicalPairCell
      qPhysical R A hnonescape hne)
    (pairwiseDisjoint_affineTangentGaussianPhysicalPairCell
      qPhysical R A hnonescape hne)]
  calc
    (∑' p : ℕ × ℕ,
      ∫⁻ z in affineTangentGaussianPhysicalPairCell
          qPhysical R A hnonescape hne p,
        affineExplicitFibrewisePhysicalWeight qPhysical z ∂volume) ≤
        ∑' p : ℕ × ℕ, affineUniformNormalDeterminantConstant R *
          (∫⁻ t in affineJointImageTangentBase A hnonescape hne p,
            affineTangentGaussianEnvelope t ∂volume) := by
      apply ENNReal.tsum_le_tsum
      intro p
      exact lintegral_affineTangentGaussianPhysicalPairCell_le
        qPhysical R hR A hnonescape hne p
    _ = affineUniformNormalDeterminantConstant R *
        ∑' p : ℕ × ℕ,
          ∫⁻ t in affineJointImageTangentBase A hnonescape hne p,
            affineTangentGaussianEnvelope t ∂volume :=
      ENNReal.tsum_mul_left
    _ ≤ affineUniformNormalDeterminantConstant R *
        intrinsicMeasure qIntrinsic affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility affineSheetStratumDim
          affineSheetNSRSSkeleton.zeroFibre := by
      exact mul_le_mul_right
        (tsum_lintegral_tangentWeight_le_intrinsicMeasure_zeroFibre
          qIntrinsic A hnonescape hne
          (fun _p => affineTangentGaussianEnvelope)
          (fun p t ht =>
            affineTangentGaussianEnvelope_le_affineGqDensity_actualZeroSlice
              qIntrinsic A hnonescape hne p t ht))
        (affineUniformNormalDeterminantConstant R)

end
end VPSP.N1AffineTangentGaussianPhysicalIntrinsicClosure20260924

#print axioms VPSP.N1AffineTangentGaussianPhysicalIntrinsicClosure20260924.lintegral_one_affineUniformNormalWindow_le_constant
#print axioms VPSP.N1AffineTangentGaussianPhysicalIntrinsicClosure20260924.iUnion_affineTangentGaussianPhysicalPairCell_eq_fullCylinder
#print axioms VPSP.N1AffineTangentGaussianPhysicalIntrinsicClosure20260924.lintegral_iUnion_affineTangentGaussianPhysicalPairCell_lt_top
#print axioms VPSP.N1AffineTangentGaussianPhysicalIntrinsicClosure20260924.lintegral_affineTangentGaussianPhysicalPairCell_le
#print axioms VPSP.N1AffineTangentGaussianPhysicalIntrinsicClosure20260924.affineTangentGaussianEnvelope_le_affineGqDensity_actualZeroSlice
#print axioms VPSP.N1AffineTangentGaussianPhysicalIntrinsicClosure20260924.lintegral_iUnion_affineTangentGaussianPhysicalPairCell_le_intrinsicMeasure
