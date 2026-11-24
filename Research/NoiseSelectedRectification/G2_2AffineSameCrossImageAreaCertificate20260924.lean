import Research.NoiseSelectedRectification.G2_2AffineSameCrossImageMeasuredMap20260924
import Research.NoiseSelectedRectification.G1_2JointRefinementPreimageMeasurability20260924

/-!
# Affine same-cross-image retained area certificate

The continuous affine allocation retains the actual zero-slice map but drops
the local subcell area formula used to construct its cells.  This file records
the minimal missing certificate and proves that it produces the exact
pushforward-measure domination required by the base-footprint area consumer.
-/

namespace VPSP.G2_2AffineSameCrossImageAreaCertificate20260924

open Set MeasureTheory Topology
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSCanonicalPhysicalRegion VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSPhysicalBaseIncidence VPSP.P2ActualTangentSliceArea
open VPSP.P2NSRSSourceLocalNormalSectionEstimate
open VPSP.G1_2AffineContinuousJointRefinementInterface20260924
open VPSP.G1_2AffineJointCanonicalChildBridge20260924
open VPSP.G1_2AffineCrossIndexedOneTimeImageReassembly20260924
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2JointRefinementPreimageMeasurability20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetCanonicalLabelDimension20260924
open VPSP.G2_2AffineSameCrossImageMeasuredMap20260924
open VPSP.G2_2AffineBaseFootprintAreaChargeMiddleware20260924
open VPSP.P2NSRSCanonicalSliceCharge VPSP.P2NSRSClosedGridTaylor

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

abbrev affineBaseFootprint
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (cell : Set Plane) (i : ℕ) :=
  canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    (A.allocation.anchored.center i : Plane) cell

abbrev affineActualZeroSlice
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (i : ℕ) :=
  actualZeroSlice affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    (A.allocation.anchored.center i : Plane)

/-- Minimal retained local-area payload for one exact affine footprint and
one exact cross-index `(i,k)`.  Its last field is the literal subcell form of
the one-dimensional area formula; no whole-fibre or other-child object occurs
in the structure. -/
structure AffineSameCrossImageAreaCertificate
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (cell : Set Plane) (i k : ℕ) : Prop where
  footprint_measurable : MeasurableSet (affineBaseFootprint A cell i)
  footprint_subset_jointCell : affineBaseFootprint A cell i ⊆
    affineJointCell A (affineCanonicalChild hnonescape hne) i k
  subcell_area : ∀ s ⊆ affineBaseFootprint A cell i, MeasurableSet s →
    volume s = Measure.euclideanHausdorffMeasure 1 (affineActualZeroSlice A i '' s)

/-- The retained subcell area formula and exact same-child incidence imply
the desired domination of the pushed-forward restricted tangent volume by
ambient `H¹` restricted to the same `(i,k)` cross-image. -/
theorem map_restrict_affineBaseFootprint_le_same_crossImage
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (cell : Set Plane) (i k : ℕ)
    (cert : AffineSameCrossImageAreaCertificate A hnonescape hne cell i k) :
    Measure.map (affineActualZeroSlice A i)
        (volume.restrict (affineBaseFootprint A cell i)) ≤
      (Measure.euclideanHausdorffMeasure 1).restrict
        (affineJointImage A hnonescape hne (i, k)) := by
  have hf : AEMeasurable (affineActualZeroSlice A i)
      (volume.restrict (affineBaseFootprint A cell i)) :=
    aemeasurable_actualZeroSlice_restrict_baseFootprint_of_subset_affineJointCell
      A hnonescape hne cell i k cert.footprint_measurable
        cert.footprint_subset_jointCell
  rw [Measure.le_iff]
  intro target htarget
  let sourceCell := affineBaseFootprint A cell i ∩
    affineActualZeroSlice A i ⁻¹' target
  have hsourceCell_meas : MeasurableSet sourceCell := by
    exact measurableSet_inter_preimage_of_continuousOn
      (affineBaseFootprint A cell i) cert.footprint_measurable
      (affineActualZeroSlice A i)
      ((A.continuousOn_actualZeroSlice i).mono
        (cert.footprint_subset_jointCell.trans inter_subset_left))
      target htarget
  have hsourceCell_sub : sourceCell ⊆ affineBaseFootprint A cell i := inter_subset_left
  have himage : affineActualZeroSlice A i '' sourceCell ⊆
      target ∩ affineJointImage A hnonescape hne (i, k) := by
    rintro z ⟨t, ht, rfl⟩
    refine ⟨ht.2, ?_⟩
    exact ⟨t, cert.footprint_subset_jointCell ht.1, rfl⟩
  rw [Measure.map_apply_of_aemeasurable hf htarget,
    Measure.restrict_apply' cert.footprint_measurable,
    Measure.restrict_apply htarget]
  change volume ((affineActualZeroSlice A i ⁻¹' target) ∩
      affineBaseFootprint A cell i) ≤ _
  rw [inter_comm]
  change volume sourceCell ≤ _
  rw [cert.subcell_area sourceCell hsourceCell_sub hsourceCell_meas]
  exact measure_mono himage

/-- Direct composition with the previously isolated measure-map consumer.
This closes the unweighted area premise whenever the retained certificate is
available for the exact footprint and exact `(i,k)` image. -/
theorem volume_affineBaseFootprint_le_same_crossImage
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (cell : Set Plane) (i k : ℕ)
    (cert : AffineSameCrossImageAreaCertificate A hnonescape hne cell i k) :
    volume (affineBaseFootprint A cell i) ≤
      Measure.euclideanHausdorffMeasure 1
        (affineJointImage A hnonescape hne (i, k)) := by
  exact volume_baseFootprint_le_same_affineJointImage_of_map_le
    A hnonescape hne cell i k cert.footprint_measurable
      cert.footprint_subset_jointCell
      (map_restrict_affineBaseFootprint_le_same_crossImage
        A hnonescape hne cell i k cert)

/-- The retained area certificate now reaches the literal same-child
`sliceCharge` consumer.  The coefficient, allocation, nonescape datum, and
indices are unchanged through the composition. -/
theorem lintegral_affineBaseFootprint_le_sameCanonical_sliceCharge_of_certificate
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
    (cell : Set Plane) (i k : ℕ)
    (baseWeight : SourceTangent affineSheetNSRSSkeleton
      (A.allocation.anchored.center i : Plane) → ℝ≥0∞)
    (hweight : ∀ t ∈ affineBaseFootprint A cell i, baseWeight t ≤ c i)
    (cert : AffineSameCrossImageAreaCertificate A hnonescape hne cell i k) :
    ∫⁻ t in affineBaseFootprint A cell i, baseWeight t ∂volume ≤
      sliceCharge q affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
        affineSheetStratumDim k := by
  let x : affineSheetPlaneStratum () :=
    ⟨(A.allocation.anchored.center i : Plane), by
      rw [← affineSheetNSRSSkeleton_zeroFibre]
      exact (A.allocation.anchored.center i).property⟩
  have harea := volume_affineBaseFootprint_le_same_crossImage
    A hnonescape hne cell i k cert
  have h := affineSelected_baseFootprint_le_sameCanonical_sliceCharge_of_area
    q A c hfloor hnonescape hne x cell i k baseWeight hweight harea
  simpa [affineBaseFootprint, x] using h

end
end VPSP.G2_2AffineSameCrossImageAreaCertificate20260924

#print axioms VPSP.G2_2AffineSameCrossImageAreaCertificate20260924.map_restrict_affineBaseFootprint_le_same_crossImage
#print axioms VPSP.G2_2AffineSameCrossImageAreaCertificate20260924.volume_affineBaseFootprint_le_same_crossImage
#print axioms VPSP.G2_2AffineSameCrossImageAreaCertificate20260924.lintegral_affineBaseFootprint_le_sameCanonical_sliceCharge_of_certificate
