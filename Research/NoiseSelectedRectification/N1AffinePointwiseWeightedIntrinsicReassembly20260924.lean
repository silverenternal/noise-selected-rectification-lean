import Research.NoiseSelectedRectification.N1AffineJointImageTangentBaseProducer20260924
import Research.NoiseSelectedRectification.N1AffineCrossIndexedOneTimeIntrinsicCharge20260924

/-!
# Pointwise-weighted affine intrinsic reassembly

The constant anchored coefficient is replaced by a measurable weight on each
concrete real tangent base.  Every base point has a chosen preimage in the
literal same-pair `affineJointCell`; its image under the literal
`actualZeroSlice` is exactly the horizontal parametrization point.  A
pointwise bound by the closed-grid `G_q` density therefore integrates to the
intrinsic measure of the same cross-image.  Pairwise image reassembly then
sums these local bounds once to the intrinsic measure of the zero fibre.
-/

namespace VPSP.N1AffinePointwiseWeightedIntrinsicReassembly20260924

open Set MeasureTheory
open Classical
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelFrozenGramInterface VPSP.P2NSRSCanonicalSliceCharge
open VPSP.P2NSRSSourceLocalNormalSectionEstimate
open VPSP.P2NSRSClosedGridTaylor VPSP.P2NSRSIntrinsicGqBudget
open VPSP.P2ActualTangentSliceArea
open VPSP.G1_2AffineContinuousJointRefinementInterface20260924
open VPSP.G1_2AffineJointCanonicalChildBridge20260924
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineCrossIndexedOneTimeImageReassembly20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetCanonicalLabelDimension20260924
open VPSP.N1AffineHorizontalGaussianTransport20260924
open VPSP.N1AffineJointImageTangentBaseProducer20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

abbrev affineGqDensity (q : ℕ) (z : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1 z)

theorem measurable_affineGqDensity (q : ℕ) : Measurable (affineGqDensity q) :=
  (measurable_closedGridDerivedIntrinsicGqIntegrand q affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1).ennreal_ofReal

/-- Membership in the concrete real base supplies a source tangent point in
the literal same-pair joint cell whose actual zero slice is exactly that
horizontal point. -/
theorem exists_actualZeroSlice_preimage_of_mem_affineJointImageTangentBase
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (p : ℕ × ℕ) {s : ℝ}
    (hs : s ∈ affineJointImageTangentBase A hnonescape hne p) :
    ∃ t ∈ affineJointCell A (affineCanonicalChild hnonescape hne) p.1 p.2,
      actualZeroSlice affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center p.1 : Plane) t =
          affineSheetHorizontalParam s := by
  exact hs

/-- A total concrete lift into the source tangent type.  On the exact base it
chooses the witness supplied by the same cross-image; off the base it is zero
and no property is asserted. -/
def affineConcreteActualZeroSliceLift
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (p : ℕ × ℕ) (s : ℝ) :
    SourceTangent affineSheetNSRSSkeleton
      (A.allocation.anchored.center p.1 : Plane) :=
  if hs : s ∈ affineJointImageTangentBase A hnonescape hne p then
    Classical.choose
      (exists_actualZeroSlice_preimage_of_mem_affineJointImageTangentBase
        A hnonescape hne p hs)
  else 0

theorem affineConcreteActualZeroSliceLift_mem_jointCell
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (p : ℕ × ℕ) {s : ℝ}
    (hs : s ∈ affineJointImageTangentBase A hnonescape hne p) :
    affineConcreteActualZeroSliceLift A hnonescape hne p s ∈
      affineJointCell A (affineCanonicalChild hnonescape hne) p.1 p.2 := by
  rw [affineConcreteActualZeroSliceLift, dif_pos hs]
  exact (Classical.choose_spec
    (exists_actualZeroSlice_preimage_of_mem_affineJointImageTangentBase
      A hnonescape hne p hs)).1

theorem actualZeroSlice_affineConcreteLift_eq_horizontalParam
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (p : ℕ × ℕ) {s : ℝ}
    (hs : s ∈ affineJointImageTangentBase A hnonescape hne p) :
    actualZeroSlice affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (A.allocation.anchored.center p.1 : Plane)
      (affineConcreteActualZeroSliceLift A hnonescape hne p s) =
        affineSheetHorizontalParam s := by
  rw [affineConcreteActualZeroSliceLift, dif_pos hs]
  exact (Classical.choose_spec
    (exists_actualZeroSlice_preimage_of_mem_affineJointImageTangentBase
      A hnonescape hne p hs)).2

/-- Exact transport of the closed-grid density from one concrete real base to
the ambient same-pair cross-image. -/
theorem lintegral_affineGq_horizontalParam_base_eq_crossImage
    (q : ℕ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (p : ℕ × ℕ) :
    (∫⁻ s in affineJointImageTangentBase A hnonescape hne p,
      affineGqDensity q (affineSheetHorizontalParam s) ∂volume) =
      ∫⁻ z in affineJointImage A hnonescape hne p,
        affineGqDensity q z ∂Measure.euclideanHausdorffMeasure 1 := by
  let S := affineJointImage A hnonescape hne p
  have hS : MeasurableSet S :=
    measurableSet_affineJointImage A hnonescape hne p.1 p.2
  have hzero : S ⊆ affineSheetNSRSSkeleton.zeroFibre := by
    intro z hz
    rw [← iUnion_affineJointImage_eq_zeroFibre A hnonescape hne]
    exact Set.mem_iUnion.2 ⟨p, hz⟩
  have htransport := MeasureTheory.setLIntegral_map
    (μ := (Measure.euclideanHausdorffMeasure 1 : Measure ℝ))
    hS (measurable_affineGqDensity q)
    affineSheetHorizontalParam_isometry.continuous.measurable
  rw [map_euclideanHausdorffMeasure_affineSheetHorizontalParam] at htransport
  change (∫⁻ s in affineSheetHorizontalParam ⁻¹' S,
      affineGqDensity q (affineSheetHorizontalParam s) ∂volume) =
    ∫⁻ z in S, affineGqDensity q z ∂Measure.euclideanHausdorffMeasure 1
  rw [← euclideanHausdorffMeasure_one_real_eq_volume]
  rw [← htransport]
  change (∫⁻ z, affineGqDensity q z ∂
      ((Measure.euclideanHausdorffMeasure 1 : Measure Plane).restrict
        affineSheetNSRSSkeleton.zeroFibre).restrict S) = _
  rw [Measure.restrict_restrict hS, inter_eq_left.mpr hzero]

/-- On a same-pair affine cross-image, the closed-grid density integral is
exactly its intrinsic measure.  The affine skeleton has one literal stratum
of dimension one. -/
theorem lintegral_affineGq_crossImage_eq_intrinsicMeasure
    (q : ℕ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (p : ℕ × ℕ) :
    (∫⁻ z in affineJointImage A hnonescape hne p,
      affineGqDensity q z ∂Measure.euclideanHausdorffMeasure 1) =
      intrinsicMeasure q affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility affineSheetStratumDim
        (affineJointImage A hnonescape hne p) := by
  let S := affineJointImage A hnonescape hne p
  have hS : MeasurableSet S :=
    measurableSet_affineJointImage A hnonescape hne p.1 p.2
  have hstratum : S ⊆ affineSheetNSRSSkeleton.stratum () := by
    intro z hz
    change z ∈ affineSheetPlaneStratum ()
    rw [← affineSheetNSRSSkeleton_zeroFibre,
      ← iUnion_affineJointImage_eq_zeroFibre A hnonescape hne]
    exact Set.mem_iUnion.2 ⟨p, hz⟩
  unfold intrinsicMeasure
  rw [Measure.sum_apply _ hS]
  rw [tsum_eq_single () (fun alpha hneUnit => False.elim
    (hneUnit (Subsingleton.elim alpha ())))]
  unfold closedGridIntrinsicGqStratumMeasure affineSheetStratumDim
  rw [withDensity_apply _ hS, Measure.restrict_restrict hS,
    inter_eq_left.mpr hstratum]

/-- Pointwise `G_q` domination through the literal chosen actual-zero-slice
lift gives the intrinsic charge of the same pair-indexed cross-image. -/
theorem lintegral_tangentWeight_le_intrinsicMeasure_crossImage
    (q : ℕ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (p : ℕ × ℕ)
    (tangentWeight : ℝ → ℝ≥0∞)
    (hweight : ∀ s ∈ affineJointImageTangentBase A hnonescape hne p,
      tangentWeight s ≤ affineGqDensity q
        (actualZeroSlice affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          (A.allocation.anchored.center p.1 : Plane)
          (affineConcreteActualZeroSliceLift A hnonescape hne p s))) :
    (∫⁻ s in affineJointImageTangentBase A hnonescape hne p,
      tangentWeight s ∂volume) ≤
      intrinsicMeasure q affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility affineSheetStratumDim
        (affineJointImage A hnonescape hne p) := by
  calc
    (∫⁻ s in affineJointImageTangentBase A hnonescape hne p,
      tangentWeight s ∂volume) ≤
        ∫⁻ s in affineJointImageTangentBase A hnonescape hne p,
          affineGqDensity q (affineSheetHorizontalParam s) ∂volume := by
      apply setLIntegral_mono
        ((measurable_affineGqDensity q).comp
          affineSheetHorizontalParam_isometry.continuous.measurable)
      intro s hs
      change tangentWeight s ≤ affineGqDensity q (affineSheetHorizontalParam s)
      rw [← actualZeroSlice_affineConcreteLift_eq_horizontalParam
        A hnonescape hne p hs]
      exact hweight s hs
    _ = ∫⁻ z in affineJointImage A hnonescape hne p,
          affineGqDensity q z ∂Measure.euclideanHausdorffMeasure 1 :=
      lintegral_affineGq_horizontalParam_base_eq_crossImage
        q A hnonescape hne p
    _ = intrinsicMeasure q affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility affineSheetStratumDim
          (affineJointImage A hnonescape hne p) :=
      lintegral_affineGq_crossImage_eq_intrinsicMeasure
        q A hnonescape hne p

/-- Summing arbitrary pair-dependent pointwise-dominated tangent weights uses
the globally disjoint cross-images exactly once. -/
theorem tsum_lintegral_tangentWeight_le_intrinsicMeasure_zeroFibre
    (q : ℕ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (tangentWeight : ℕ × ℕ → ℝ → ℝ≥0∞)
    (hweight : ∀ p s,
      s ∈ affineJointImageTangentBase A hnonescape hne p →
      tangentWeight p s ≤ affineGqDensity q
        (actualZeroSlice affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          (A.allocation.anchored.center p.1 : Plane)
          (affineConcreteActualZeroSliceLift A hnonescape hne p s))) :
    (∑' p : ℕ × ℕ,
      ∫⁻ s in affineJointImageTangentBase A hnonescape hne p,
        tangentWeight p s ∂volume) ≤
      intrinsicMeasure q affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility affineSheetStratumDim
        affineSheetNSRSSkeleton.zeroFibre := by
  calc
    (∑' p : ℕ × ℕ,
      ∫⁻ s in affineJointImageTangentBase A hnonescape hne p,
        tangentWeight p s ∂volume) ≤
        ∑' p : ℕ × ℕ,
          intrinsicMeasure q affineSheetNSRSSkeleton
            affineSheetNSRSSkeleton_hasCleanStratumCompatibility affineSheetStratumDim
            (affineJointImage A hnonescape hne p) := by
      apply ENNReal.tsum_le_tsum
      intro p
      exact lintegral_tangentWeight_le_intrinsicMeasure_crossImage
        q A hnonescape hne p (tangentWeight p) (fun s hs => hweight p s hs)
    _ = intrinsicMeasure q affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility affineSheetStratumDim
          affineSheetNSRSSkeleton.zeroFibre := by
      symm
      exact measure_zeroFibre_eq_tsum_affineJointImage A hnonescape hne
        (intrinsicMeasure q affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility affineSheetStratumDim)

end
end VPSP.N1AffinePointwiseWeightedIntrinsicReassembly20260924

#print axioms VPSP.N1AffinePointwiseWeightedIntrinsicReassembly20260924.actualZeroSlice_affineConcreteLift_eq_horizontalParam
#print axioms VPSP.N1AffinePointwiseWeightedIntrinsicReassembly20260924.lintegral_affineGq_horizontalParam_base_eq_crossImage
#print axioms VPSP.N1AffinePointwiseWeightedIntrinsicReassembly20260924.lintegral_affineGq_crossImage_eq_intrinsicMeasure
#print axioms VPSP.N1AffinePointwiseWeightedIntrinsicReassembly20260924.lintegral_tangentWeight_le_intrinsicMeasure_crossImage
#print axioms VPSP.N1AffinePointwiseWeightedIntrinsicReassembly20260924.tsum_lintegral_tangentWeight_le_intrinsicMeasure_zeroFibre
