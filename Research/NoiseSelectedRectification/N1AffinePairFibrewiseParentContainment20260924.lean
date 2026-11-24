import Research.NoiseSelectedRectification.N1AffineFibrewiseDisjointifiedAmbientReassembly20260924

/-!
# Same-pair parent-square containment for fibrewise ownership

This module supplies the concrete containment requested by the fibrewise
one-time reassembly middleware.  For each original pair `p = (i,k)`, its
tangent base is the tangent interval of the literal pair-indexed parent
square, intersected with the tangent trace of the exact same
`affineJointImage ... p`.  Ordered ownership is then applied to those bases.

All affine stratum centres have global normal coordinate zero.  Therefore a
single normal interval lies in every parent square exactly when its radius is
bounded by every pair-indexed parent radius.  There is no mismatch between
the global affine coordinate and the present parent squares: those squares
are themselves defined as pullbacks of that global coordinate.  The genuine
remaining producer is a positive uniform lower bound for the radii of the
all-pair selected local squares.
-/

namespace VPSP.N1AffinePairFibrewiseParentContainment20260924

open Set MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineCrossIndexedOneTimeImageReassembly20260924
open VPSP.G1_2AffineChildBoundaryRefinedAnchoredAllocation20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineSelectedGlobalCoordinateBallMeasurable20260924
open VPSP.G2_2AffineSelectedGlobalCoordinateRectangle20260924
open VPSP.G2_2AffineSelectedSquareRawFrozenCOV20260924
open VPSP.N1AffineAllIndexPositiveSquareObstruction20260924
open VPSP.N1AffineFibrewiseDisjointifiedAmbientReassembly20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- The natural encoding of the unchanged original pair. -/
abbrev affinePairParentIndex (p : ℕ × ℕ) : ℕ := Nat.pair p.1 p.2

/-- The literal centre used by the already-defined parent square at pair
`p`. -/
abbrev affinePairParentCenter
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (p : ℕ × ℕ) : Plane :=
  ((affineChildBoundaryRefinedAllocation A hnonescape hne).allocation.anchored.center
    (affinePairParentIndex p) : Plane)

/-- Parent family obtained by reindexing the existing positive squares by
their original `(anchored, canonical)` pair. -/
def affinePairPositiveSquareParent
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (radius : ℕ → ℝ) (p : ℕ × ℕ) : Set Plane :=
  affineChildBoundaryPositiveSquare A hnonescape hne radius
    (affinePairParentIndex p)

theorem measurableSet_affinePairPositiveSquareParent
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (radius : ℕ → ℝ) (p : ℕ × ℕ) :
    MeasurableSet (affinePairPositiveSquareParent A hnonescape hne radius p) :=
  measurableSet_affineSquareAmbientPullback _ _

/-- The exact pair cross-image restricted to the horizontal coordinate line,
written as a set of tangent coordinates. -/
def affinePairCrossImageTangentTrace
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (p : ℕ × ℕ) : Set ℝ :=
  (fun t : ℝ => affineSheetGlobalProductCoordinateInv (0, t)) ⁻¹'
    affineJointImage A hnonescape hne p

theorem measurableSet_affinePairCrossImageTangentTrace
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (p : ℕ × ℕ) :
    MeasurableSet (affinePairCrossImageTangentTrace A hnonescape hne p) := by
  apply (measurableSet_affineJointImage A hnonescape hne p.1 p.2).preimage
  exact (continuous_affineSheetGlobalProductCoordinateInv.comp
    (continuous_const.prodMk continuous_id)).measurable

/-- Same-pair tangent base: the parent square's literal tangent interval,
clipped by the tangent trace of the same exact cross-image. -/
def affinePairParentTangentBase
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (radius : ℕ → ℝ) (p : ℕ × ℕ) : Set ℝ :=
  Ioo
      ((affineSheetGlobalProductCoordinate
        (affinePairParentCenter A hnonescape hne p)).2 -
          radius (affinePairParentIndex p))
      ((affineSheetGlobalProductCoordinate
        (affinePairParentCenter A hnonescape hne p)).2 +
          radius (affinePairParentIndex p)) ∩
    affinePairCrossImageTangentTrace A hnonescape hne p

theorem measurableSet_affinePairParentTangentBase
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (radius : ℕ → ℝ) (p : ℕ × ℕ) :
    MeasurableSet (affinePairParentTangentBase A hnonescape hne radius p) :=
  measurableSet_Ioo.inter
    (measurableSet_affinePairCrossImageTangentTrace A hnonescape hne p)

/-- Ordered pair ownership never leaves its same-pair parent tangent base. -/
theorem pairDisjointifiedTangentBase_subset_parent
    (base : ℕ × ℕ → Set ℝ) (p : ℕ × ℕ) :
    pairDisjointifiedTangentBase base p ⊆ base p := by
  intro t ht
  have hparent := ht.1
  simpa only [Nat.unpair_pair] using hparent

/-- A common symmetric normal window in the literal global affine normal
coordinate. -/
def affinePairCommonNormalWindow (normalRadius : ℝ) : Set ℝ :=
  Ioo (-normalRadius) normalRadius

theorem measurableSet_affinePairCommonNormalWindow (normalRadius : ℝ) :
    MeasurableSet (affinePairCommonNormalWindow normalRadius) :=
  measurableSet_Ioo

/-- Every refined affine centre has normal coordinate zero. -/
theorem affinePairParentCenter_globalNormal_eq_zero
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (p : ℕ × ℕ) :
    (affineSheetGlobalProductCoordinate
      (affinePairParentCenter A hnonescape hne p)).1 = 0 := by
  change (planeToPair (affinePairParentCenter A hnonescape hne p)).2 = 0
  have hcenter : affinePairParentCenter A hnonescape hne p ∈
      affineSheetPlaneStratum () := by
    rw [← affineSheetNSRSSkeleton_zeroFibre]
    exact ((affineChildBoundaryRefinedAllocation A hnonescape hne).allocation.anchored.center
      (affinePairParentIndex p)).property
  exact hcenter

/-- Concrete same-pair containment producer.  A common normal radius below
every pair radius and the same-pair tangent-base definition put the exact
fibrewise physical cell inside its literal parent square. -/
theorem pairFibrewiseDisjointifiedPhysicalCell_subset_affinePairParent
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (radius : ℕ → ℝ) (normalRadius : ℝ)
    (hnormalRadius : ∀ p : ℕ × ℕ,
      normalRadius ≤ radius (affinePairParentIndex p))
    (p : ℕ × ℕ) :
    pairFibrewiseDisjointifiedPhysicalCell
        (affinePairCommonNormalWindow normalRadius)
        (affinePairParentTangentBase A hnonescape hne radius) p ⊆
      affinePairPositiveSquareParent A hnonescape hne radius p := by
  intro z hz
  change affineSheetGlobalProductCoordinate z ∈
    affineCoordinateSquare
      (affineSheetGlobalProductCoordinate
        (affinePairParentCenter A hnonescape hne p))
      (radius (affinePairParentIndex p))
  change affineSheetGlobalProductCoordinate z ∈
    pairFibrewiseDisjointifiedCoordinateCell
      (affinePairCommonNormalWindow normalRadius)
      (affinePairParentTangentBase A hnonescape hne radius) p at hz
  rcases hz with ⟨hzNormal, hzTangent⟩
  constructor
  · rw [affinePairParentCenter_globalNormal_eq_zero A hnonescape hne p]
    constructor
    · linarith [hzNormal.1, hnormalRadius p]
    · linarith [hzNormal.2, hnormalRadius p]
  · exact (pairDisjointifiedTangentBase_subset_parent
      (affinePairParentTangentBase A hnonescape hne radius) p hzTangent).1

/-- The exact positive-common-radius interface.  This is the only additional
geometric datum needed by the preceding containment theorem to retain a
nonempty common normal interval. -/
def HasPositiveCommonAffinePairRadius (radius : ℕ → ℝ) : Prop :=
  ∃ normalRadius : ℝ, 0 < normalRadius ∧
    ∀ p : ℕ × ℕ, normalRadius ≤ radius (affinePairParentIndex p)

/-- Pair encoding hides no weaker quantifier: a positive common pair radius
is exactly a positive lower bound for the full natural-index radius family. -/
theorem hasPositiveCommonAffinePairRadius_iff_uniformNat
    (radius : ℕ → ℝ) :
    HasPositiveCommonAffinePairRadius radius ↔
      ∃ normalRadius : ℝ, 0 < normalRadius ∧ ∀ n, normalRadius ≤ radius n := by
  constructor
  · rintro ⟨normalRadius, hpositive, hpair⟩
    refine ⟨normalRadius, hpositive, ?_⟩
    intro n
    have h := hpair (Nat.unpair n)
    simpa only [affinePairParentIndex, Nat.pair_unpair] using h
  · rintro ⟨normalRadius, hpositive, hall⟩
    exact ⟨normalRadius, hpositive, fun p => hall (affinePairParentIndex p)⟩

/-- A positive common-radius witness constructs the measurable common window,
measurable same-pair tangent bases, and all-pair literal containment at once. -/
theorem exists_commonNormalWindow_pairFibrewise_subset_parent
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (radius : ℕ → ℝ)
    (hcommon : HasPositiveCommonAffinePairRadius radius) :
    ∃ normalRadius : ℝ, 0 < normalRadius ∧
      MeasurableSet (affinePairCommonNormalWindow normalRadius) ∧
      (∀ p, MeasurableSet
        (affinePairParentTangentBase A hnonescape hne radius p)) ∧
      ∀ p,
        pairFibrewiseDisjointifiedPhysicalCell
            (affinePairCommonNormalWindow normalRadius)
            (affinePairParentTangentBase A hnonescape hne radius) p ⊆
          affinePairPositiveSquareParent A hnonescape hne radius p := by
  rcases hcommon with ⟨normalRadius, hpositive, hbelow⟩
  exact ⟨normalRadius, hpositive,
    measurableSet_affinePairCommonNormalWindow normalRadius,
    measurableSet_affinePairParentTangentBase A hnonescape hne radius,
    pairFibrewiseDisjointifiedPhysicalCell_subset_affinePairParent
      A hnonescape hne radius normalRadius hbelow⟩

end
end VPSP.N1AffinePairFibrewiseParentContainment20260924

#print axioms VPSP.N1AffinePairFibrewiseParentContainment20260924.measurableSet_affinePairCrossImageTangentTrace
#print axioms VPSP.N1AffinePairFibrewiseParentContainment20260924.affinePairParentCenter_globalNormal_eq_zero
#print axioms VPSP.N1AffinePairFibrewiseParentContainment20260924.pairFibrewiseDisjointifiedPhysicalCell_subset_affinePairParent
#print axioms VPSP.N1AffinePairFibrewiseParentContainment20260924.hasPositiveCommonAffinePairRadius_iff_uniformNat
#print axioms VPSP.N1AffinePairFibrewiseParentContainment20260924.exists_commonNormalWindow_pairFibrewise_subset_parent
