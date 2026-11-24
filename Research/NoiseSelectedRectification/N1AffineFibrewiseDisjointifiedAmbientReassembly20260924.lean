import Research.NoiseSelectedRectification.N1AffineLiteralOneTimeAmbientReassembly20260924
import Research.NoiseSelectedRectification.N1AffineDisjointifiedPositiveSquareCOV20260924

/-!
# Fibrewise-disjointified affine ambient reassembly

Ambient subtraction of overlapping positive squares can delete an entire
normal cylinder.  The safe construction subtracts overlaps only between
tangent bases in the one fixed global affine product coordinate, retains the
same normal window, and pulls those coordinate cells back to the physical
plane.

This file connects that exact family to the existing literal one-time
ambient reassembly theorem.  Product indices are encoded only while applying
`disjointifyCover` and decoded back to the same `(anchored, canonical)` pair;
the local bound and its `affineJointImage` use the original pair unchanged.
-/

namespace VPSP.N1AffineFibrewiseDisjointifiedAmbientReassembly20260924

open MeasureTheory Set
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalSliceCharge
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.P2NSRSClosedGridTaylor VPSP.P2NSRSIntrinsicGqBudget
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineCrossIndexedOneTimeImageReassembly20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetCanonicalLabelDimension20260924
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineExplicitRawCoordinateBridge20260924
open VPSP.G2_2FrozenHaarGaussianDensityMatch20260923
open VPSP.G2_2AffineGlobalProductWithLpEquiv20260924
open VPSP.G2_2AffineRawFrozenSeedBridge20260924
open VPSP.N1AffineDisjointifiedPositiveSquareCOV20260924
open VPSP.N1AffineLiteralOneTimeAmbientReassembly20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- Ordered tangent-base ownership for a product-indexed family.  `Nat.pair`
is used only to access the existing natural-index disjointification; decoding
the selected index recovers the literal input pair. -/
def pairDisjointifiedTangentBase
    (base : ℕ × ℕ → Set ℝ) (p : ℕ × ℕ) : Set ℝ :=
  disjointifyCover (fun n => base (Nat.unpair n)) (Nat.pair p.1 p.2)

theorem measurableSet_pairDisjointifiedTangentBase
    (base : ℕ × ℕ → Set ℝ) (hbase : ∀ p, MeasurableSet (base p))
    (p : ℕ × ℕ) :
    MeasurableSet (pairDisjointifiedTangentBase base p) := by
  exact measurableSet_disjointifyCover (fun n => base (Nat.unpair n))
    (fun n => hbase (Nat.unpair n)) (Nat.pair p.1 p.2)

theorem pairwiseDisjoint_pairDisjointifiedTangentBase
    (base : ℕ × ℕ → Set ℝ) :
    Pairwise (Function.onFun Disjoint (pairDisjointifiedTangentBase base)) := by
  intro p r hpr
  apply pairwiseDisjoint_disjointifyCover (fun n => base (Nat.unpair n))
  intro hpair
  apply hpr
  have hdecoded := congrArg Nat.unpair hpair
  simpa only [Nat.unpair_pair] using hdecoded

/-- The retained normal window times the exact pair-owned tangent base. -/
def pairFibrewiseDisjointifiedCoordinateCell
    (normalWindow : Set ℝ) (base : ℕ × ℕ → Set ℝ)
    (p : ℕ × ℕ) : Set (ℝ × ℝ) :=
  normalWindow ×ˢ pairDisjointifiedTangentBase base p

theorem measurableSet_pairFibrewiseDisjointifiedCoordinateCell
    {normalWindow : Set ℝ} (hwindow : MeasurableSet normalWindow)
    (base : ℕ × ℕ → Set ℝ) (hbase : ∀ p, MeasurableSet (base p))
    (p : ℕ × ℕ) :
    MeasurableSet
      (pairFibrewiseDisjointifiedCoordinateCell normalWindow base p) :=
  hwindow.prod (measurableSet_pairDisjointifiedTangentBase base hbase p)

theorem pairwiseDisjoint_pairFibrewiseDisjointifiedCoordinateCell
    (normalWindow : Set ℝ) (base : ℕ × ℕ → Set ℝ) :
    Pairwise (Function.onFun Disjoint
      (pairFibrewiseDisjointifiedCoordinateCell normalWindow base)) := by
  intro p r hpr
  exact Set.disjoint_left.mpr fun _ hp hr =>
    Set.disjoint_left.mp
      (pairwiseDisjoint_pairDisjointifiedTangentBase base hpr) hp.2 hr.2

/-- The physical cell is the literal pullback of the preceding coordinate
cell by the registered global affine product coordinate. -/
def pairFibrewiseDisjointifiedPhysicalCell
    (normalWindow : Set ℝ) (base : ℕ × ℕ → Set ℝ)
    (p : ℕ × ℕ) : Set Plane :=
  affineSheetGlobalProductCoordinate ⁻¹'
    pairFibrewiseDisjointifiedCoordinateCell normalWindow base p

theorem measurableSet_pairFibrewiseDisjointifiedPhysicalCell
    {normalWindow : Set ℝ} (hwindow : MeasurableSet normalWindow)
    (base : ℕ × ℕ → Set ℝ) (hbase : ∀ p, MeasurableSet (base p))
    (p : ℕ × ℕ) :
    MeasurableSet (pairFibrewiseDisjointifiedPhysicalCell normalWindow base p) :=
  (measurableSet_pairFibrewiseDisjointifiedCoordinateCell
    hwindow base hbase p).preimage
      continuous_affineSheetGlobalProductCoordinate.measurable

theorem pairwiseDisjoint_pairFibrewiseDisjointifiedPhysicalCell
    (normalWindow : Set ℝ) (base : ℕ × ℕ → Set ℝ) :
    Pairwise (Function.onFun Disjoint
      (pairFibrewiseDisjointifiedPhysicalCell normalWindow base)) := by
  intro p r hpr
  exact Disjoint.preimage affineSheetGlobalProductCoordinate
    (pairwiseDisjoint_pairFibrewiseDisjointifiedCoordinateCell
      normalWindow base hpr)

/-- The coordinate trace of each physical cell is definitionally paired with
the same fibrewise-disjoint coordinate cell.  Global invertibility is used
only to cancel the displayed coordinate and inverse. -/
theorem affineGlobalCoordinateTrace_pairFibrewisePhysicalCell
    (normalWindow : Set ℝ) (base : ℕ × ℕ → Set ℝ) (p : ℕ × ℕ) :
    affineGlobalCoordinateTrace
      (pairFibrewiseDisjointifiedPhysicalCell normalWindow base p) =
        pairFibrewiseDisjointifiedCoordinateCell normalWindow base p := by
  ext u
  change affineSheetGlobalProductCoordinate
      (affineSheetGlobalProductCoordinateInv u) ∈
        pairFibrewiseDisjointifiedCoordinateCell normalWindow base p ↔ _
  rw [affineSheetGlobalProductCoordinate_right_inv u]

/-- Exact explicit global COV for the same pair-indexed physical cell and
coordinate cell. -/
theorem lintegral_pairFibrewiseCoordinateCell_eq_ambientRaw
    {normalWindow : Set ℝ} (hwindow : MeasurableSet normalWindow)
    (base : ℕ × ℕ → Set ℝ) (hbase : ∀ p, MeasurableSet (base p))
    (p : ℕ × ℕ) :
    ∫⁻ u in pairFibrewiseDisjointifiedCoordinateCell normalWindow base p,
      frozenHaarPulledProductDensity affineGlobalProductWithLpEquiv
        (affineRawFrozenSeed affineGlobalProductWithLpEquiv) u ∂
          ((volume : Measure ℝ).prod volume) =
    ∫⁻ z in pairFibrewiseDisjointifiedPhysicalCell normalWindow base p,
      affineExplicitRawDensity z ∂volume := by
  rw [← affineGlobalCoordinateTrace_pairFibrewisePhysicalCell
    normalWindow base p]
  exact lintegral_frozenSeed_affineGlobalCoordinateTrace_eq_ambientRaw _
    (measurableSet_pairFibrewiseDisjointifiedPhysicalCell
      hwindow base hbase p)

/-- A same-index local estimate on any parent family restricts to the exact
fibrewise-disjoint physical cells, provided literal containment is proved.
The pair index and the right-hand `affineJointImage` are not changed. -/
theorem pairFibrewise_localBound_of_parent
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (c : ℕ → ℝ≥0∞)
    (normalWindow : Set ℝ) (base : ℕ × ℕ → Set ℝ)
    (parentCell : ℕ × ℕ → Set Plane)
    (physicalWeight : Plane → ℝ≥0∞) (normalConstant : ℝ≥0∞)
    (hsubset : ∀ p,
      pairFibrewiseDisjointifiedPhysicalCell normalWindow base p ⊆ parentCell p)
    (hparent : ∀ p,
      (∫⁻ x in parentCell p, physicalWeight x ∂volume) ≤
        normalConstant * (c p.1 * Measure.euclideanHausdorffMeasure 1
          (affineJointImage A hnonescape hne p))) :
    ∀ p,
      (∫⁻ x in pairFibrewiseDisjointifiedPhysicalCell normalWindow base p,
        physicalWeight x ∂volume) ≤
      normalConstant * (c p.1 * Measure.euclideanHausdorffMeasure 1
        (affineJointImage A hnonescape hne p)) := by
  intro p
  exact (lintegral_mono_set (hsubset p)).trans (hparent p)

/-- Literal connection to the existing one-time ambient reassembly theorem.
All indices, measures, physical cells, weights, and cross-images in the local
premise reappear unchanged in the conclusion's proof. -/
theorem lintegral_iUnion_pairFibrewisePhysicalCell_le_intrinsicMeasure
    (q : ℕ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (c : ℕ → ℝ≥0∞)
    (hfloor : ∀ i, ∀ z ∈ A.allocation.floorDomain i, c i ≤ ENNReal.ofReal
      (closedGridDerivedIntrinsicGqIntegrand q affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1 z))
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (normalWindow : Set ℝ) (hwindow : MeasurableSet normalWindow)
    (base : ℕ × ℕ → Set ℝ) (hbase : ∀ p, MeasurableSet (base p))
    (physicalWeight : Plane → ℝ≥0∞) (normalConstant : ℝ≥0∞)
    (hlocal : ∀ p,
      (∫⁻ x in pairFibrewiseDisjointifiedPhysicalCell normalWindow base p,
        physicalWeight x ∂volume) ≤
      normalConstant * (c p.1 * Measure.euclideanHausdorffMeasure 1
        (affineJointImage A hnonescape hne p))) :
    (∫⁻ x in ⋃ p,
      pairFibrewiseDisjointifiedPhysicalCell normalWindow base p,
      physicalWeight x ∂volume) ≤
    normalConstant *
      intrinsicMeasure q affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility affineSheetStratumDim
        affineSheetNSRSSkeleton.zeroFibre := by
  exact lintegral_iUnion_affineCells_le_normalConstant_mul_intrinsicMeasure
    q A c hfloor hnonescape hne
    (pairFibrewiseDisjointifiedPhysicalCell normalWindow base)
    (measurableSet_pairFibrewiseDisjointifiedPhysicalCell hwindow base hbase)
    (pairwiseDisjoint_pairFibrewiseDisjointifiedPhysicalCell normalWindow base)
    physicalWeight normalConstant hlocal

/-- Parent-cell form of the one-time bound.  After the measurable base family
and literal containment are supplied, the only analytic producer is a
uniform same-index parent estimate with the exact displayed cross-image. -/
theorem lintegral_iUnion_pairFibrewisePhysicalCell_le_of_parent
    (q : ℕ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (c : ℕ → ℝ≥0∞)
    (hfloor : ∀ i, ∀ z ∈ A.allocation.floorDomain i, c i ≤ ENNReal.ofReal
      (closedGridDerivedIntrinsicGqIntegrand q affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1 z))
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (normalWindow : Set ℝ) (hwindow : MeasurableSet normalWindow)
    (base : ℕ × ℕ → Set ℝ) (hbase : ∀ p, MeasurableSet (base p))
    (parentCell : ℕ × ℕ → Set Plane)
    (physicalWeight : Plane → ℝ≥0∞) (normalConstant : ℝ≥0∞)
    (hsubset : ∀ p,
      pairFibrewiseDisjointifiedPhysicalCell normalWindow base p ⊆ parentCell p)
    (hparent : ∀ p,
      (∫⁻ x in parentCell p, physicalWeight x ∂volume) ≤
        normalConstant * (c p.1 * Measure.euclideanHausdorffMeasure 1
          (affineJointImage A hnonescape hne p))) :
    (∫⁻ x in ⋃ p,
      pairFibrewiseDisjointifiedPhysicalCell normalWindow base p,
      physicalWeight x ∂volume) ≤
    normalConstant *
      intrinsicMeasure q affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility affineSheetStratumDim
        affineSheetNSRSSkeleton.zeroFibre := by
  apply lintegral_iUnion_pairFibrewisePhysicalCell_le_intrinsicMeasure
    q A c hfloor hnonescape hne normalWindow hwindow base hbase
    physicalWeight normalConstant
  exact pairFibrewise_localBound_of_parent A hnonescape hne c normalWindow base
    parentCell physicalWeight normalConstant hsubset hparent

end
end VPSP.N1AffineFibrewiseDisjointifiedAmbientReassembly20260924

#print axioms VPSP.N1AffineFibrewiseDisjointifiedAmbientReassembly20260924.pairwiseDisjoint_pairFibrewiseDisjointifiedPhysicalCell
#print axioms VPSP.N1AffineFibrewiseDisjointifiedAmbientReassembly20260924.affineGlobalCoordinateTrace_pairFibrewisePhysicalCell
#print axioms VPSP.N1AffineFibrewiseDisjointifiedAmbientReassembly20260924.lintegral_pairFibrewiseCoordinateCell_eq_ambientRaw
#print axioms VPSP.N1AffineFibrewiseDisjointifiedAmbientReassembly20260924.pairFibrewise_localBound_of_parent
#print axioms VPSP.N1AffineFibrewiseDisjointifiedAmbientReassembly20260924.lintegral_iUnion_pairFibrewisePhysicalCell_le_intrinsicMeasure
#print axioms VPSP.N1AffineFibrewiseDisjointifiedAmbientReassembly20260924.lintegral_iUnion_pairFibrewisePhysicalCell_le_of_parent
