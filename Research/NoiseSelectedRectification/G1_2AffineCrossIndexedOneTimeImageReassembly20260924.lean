import Research.NoiseSelectedRectification.G1_2AffineJointCanonicalChildBridge20260924
import Research.NoiseSelectedRectification.G1_2ZeroFibreAnchoredSliceReassembly20260923

/-!
# Affine cross-indexed one-time actual-image reassembly

The affine anchored allocation is disjoint in its common ambient space.  When
each anchored actual slice image is refined by the labelled canonical child
that contains its point, the resulting `(anchored, canonical)` actual-image
family remains pairwise disjoint *globally*, not merely at fixed anchored
index.  It therefore reassembles the literal zero fibre once for any fixed
ambient measure.

This is image-side bookkeeping.  It does not sum the local inequalities whose
right-hand side is a canonical-child charge repeated for every anchored index;
that separate incidence/multiplicity issue is certified by
`N1CrossIndexedMultiplicityObstruction20260924`.
-/

namespace VPSP.G1_2AffineCrossIndexedOneTimeImageReassembly20260924

open MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelFrozenGramInterface VPSP.P2ActualTangentSliceArea
open VPSP.G1_2AffineContinuousJointRefinementInterface20260924
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineJointCanonicalChildBridge20260924
open VPSP.G1_2ZeroFibreAnchoredSliceReassembly20260923
open VPSP.G2_2AffineSheetSkeleton20260923

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- The full-product-indexed actual ambient image of one affine cross-cell. -/
abbrev affineJointImage
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (p : ℕ × ℕ) : Set Plane :=
  actualZeroSlice affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    (A.allocation.anchored.center p.1 : Plane) ''
    affineJointCell A (affineCanonicalChild hnonescape hne) p.1 p.2

/-- Each actual cross-image is Borel in the one common affine ambient space. -/
theorem measurableSet_affineJointImage
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (i k : ℕ) :
    MeasurableSet (affineJointImage A hnonescape hne (i, k)) := by
  rw [show affineJointImage A hnonescape hne (i, k) =
      (actualZeroSlice affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane) ''
        A.allocation.anchored.tangentCell i) ∩ affineCanonicalChild hnonescape hne k by
      exact affineJointCell_image_eq_anchoredImage_inter_canonicalChild A hnonescape hne i k]
  rw [A.allocation.anchored.slice_image_eq i]
  have hzero : MeasurableSet affineSheetNSRSSkeleton.zeroFibre := by
    rw [zeroFibre_eq_iUnion_nearLevelCanonicalAllocatedStratumSlice
      affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne]
    exact MeasurableSet.iUnion (fun n =>
      measurableSet_nearLevelCanonicalAllocatedStratumSlice affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)
  have hchild := measurableSet_nearLevelCanonicalAllocatedStratumSlice
    affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne k
  simpa [inter_assoc] using
    (A.allocation.anchored.ambient_measurable i).inter (hzero.inter hchild)

/-- The actual cross-images are pairwise disjoint over the full `(i,k)`
index: equal anchored indices use child disjointness, and unequal anchored
indices use the original disjoint ambient allocation. -/
theorem pairwiseDisjoint_affineJointImage
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    Pairwise (Function.onFun Disjoint (affineJointImage A hnonescape hne)) := by
  rintro ⟨i, k⟩ ⟨j, l⟩ hij
  by_cases hij_left : i = j
  · subst j
    have hkl : k ≠ l := by
      intro hkl
      exact hij (Prod.ext rfl hkl)
    exact pairwiseDisjoint_affineJointCell_images_canonicalChildren A hnonescape hne i hkl
  · apply (A.allocation.anchored.ambient_pairwise_disjoint hij_left).mono
    · intro z hz
      rw [show affineJointImage A hnonescape hne (i, k) =
          (actualZeroSlice affineSheetNSRSSkeleton
            affineSheetNSRSSkeleton_hasCleanStratumCompatibility
            (A.allocation.anchored.center i : Plane) ''
            A.allocation.anchored.tangentCell i) ∩ affineCanonicalChild hnonescape hne k by
          exact affineJointCell_image_eq_anchoredImage_inter_canonicalChild A hnonescape hne i k] at hz
      rw [A.allocation.anchored.slice_image_eq i] at hz
      exact hz.1.1
    · intro z hz
      rw [show affineJointImage A hnonescape hne (j, l) =
          (actualZeroSlice affineSheetNSRSSkeleton
            affineSheetNSRSSkeleton_hasCleanStratumCompatibility
            (A.allocation.anchored.center j : Plane) ''
            A.allocation.anchored.tangentCell j) ∩ affineCanonicalChild hnonescape hne l by
          exact affineJointCell_image_eq_anchoredImage_inter_canonicalChild A hnonescape hne j l] at hz
      rw [A.allocation.anchored.slice_image_eq j] at hz
      exact hz.1.1

/-- One-time global reassembly of the full actual cross-image family. -/
theorem iUnion_affineJointImage_eq_zeroFibre
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    (⋃ p : ℕ × ℕ, affineJointImage A hnonescape hne p) =
      affineSheetNSRSSkeleton.zeroFibre := by
  ext z
  constructor
  · intro hz
    rcases Set.mem_iUnion.mp hz with ⟨⟨i, k⟩, hz⟩
    rw [show affineJointImage A hnonescape hne (i, k) =
        (actualZeroSlice affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          (A.allocation.anchored.center i : Plane) ''
          A.allocation.anchored.tangentCell i) ∩ affineCanonicalChild hnonescape hne k by
        exact affineJointCell_image_eq_anchoredImage_inter_canonicalChild A hnonescape hne i k] at hz
    rw [A.allocation.anchored.slice_image_eq i] at hz
    exact hz.1.2
  · intro hz
    rw [← iUnion_actualZeroSlice_image_eq_zeroFibre
      affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      A.allocation.anchored] at hz
    rcases Set.mem_iUnion.mp hz with ⟨i, hzi⟩
    rw [← iUnion_affineJointCell_image_canonicalChildren_eq_anchoredImage
      A hnonescape hne i] at hzi
    rcases Set.mem_iUnion.mp hzi with ⟨k, hzik⟩
    exact Set.mem_iUnion.mpr ⟨(i, k), hzik⟩

/-- Any fixed ambient measure is exactly reassembled once across the actual
cross-images.  This is a measure identity, not a charge-incidence estimate. -/
theorem measure_zeroFibre_eq_tsum_affineJointImage
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (μ : Measure Plane) :
    μ affineSheetNSRSSkeleton.zeroFibre = ∑' p : ℕ × ℕ,
      μ (affineJointImage A hnonescape hne p) := by
  rw [← iUnion_affineJointImage_eq_zeroFibre A hnonescape hne]
  exact measure_iUnion (pairwiseDisjoint_affineJointImage A hnonescape hne)
    (fun p => measurableSet_affineJointImage A hnonescape hne p.1 p.2)

end
end VPSP.G1_2AffineCrossIndexedOneTimeImageReassembly20260924

#print axioms VPSP.G1_2AffineCrossIndexedOneTimeImageReassembly20260924.measurableSet_affineJointImage
#print axioms VPSP.G1_2AffineCrossIndexedOneTimeImageReassembly20260924.pairwiseDisjoint_affineJointImage
#print axioms VPSP.G1_2AffineCrossIndexedOneTimeImageReassembly20260924.iUnion_affineJointImage_eq_zeroFibre
#print axioms VPSP.G1_2AffineCrossIndexedOneTimeImageReassembly20260924.measure_zeroFibre_eq_tsum_affineJointImage
