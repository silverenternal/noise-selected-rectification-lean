import Research.NoiseSelectedRectification.N1AffineFibrewiseDisjointifiedAmbientReassembly20260924
import Research.NoiseSelectedRectification.N1AffineHorizontalGaussianTransport20260924

/-!
# Concrete all-pair affine tangent-base producer

Every literal affine cross-image lies in the horizontal zero fibre.  Pull it
back through the existing isometric horizontal parametrization to obtain a
Borel real tangent base at the same pair index.  Since the cross-images are
already globally disjoint, these bases are already pairwise disjoint and the
ordered pair disjointification changes none of them.  Their Lebesgue volume
is exactly ambient `H¹` of the same cross-image.
-/

namespace VPSP.N1AffineJointImageTangentBaseProducer20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineCrossIndexedOneTimeImageReassembly20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1AffineHorizontalGaussianTransport20260924
open VPSP.N1AffineFibrewiseDisjointifiedAmbientReassembly20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- The literal real tangent base belonging to the same `(i,k)` cross-image:
no new centre, image, map, or index is selected. -/
def affineJointImageTangentBase
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (p : ℕ × ℕ) : Set ℝ :=
  affineSheetHorizontalParam ⁻¹' affineJointImage A hnonescape hne p

theorem measurableSet_affineJointImageTangentBase
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (p : ℕ × ℕ) :
    MeasurableSet (affineJointImageTangentBase A hnonescape hne p) := by
  exact (measurableSet_affineJointImage A hnonescape hne p.1 p.2).preimage
    affineSheetHorizontalParam_isometry.continuous.measurable

/-- The concrete real bases inherit global pairwise disjointness from the
literal cross-images through the same horizontal parametrization. -/
theorem pairwiseDisjoint_affineJointImageTangentBase
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    Pairwise (Function.onFun Disjoint
      (affineJointImageTangentBase A hnonescape hne)) := by
  intro p r hpr
  exact Disjoint.preimage affineSheetHorizontalParam
    (pairwiseDisjoint_affineJointImage A hnonescape hne hpr)

/-- The concrete pair bases cover the whole real tangent axis because the
cross-images reassemble the whole zero fibre and the horizontal
parametrization lands in that fibre at every real parameter. -/
theorem iUnion_affineJointImageTangentBase_eq_univ
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    (⋃ p : ℕ × ℕ, affineJointImageTangentBase A hnonescape hne p) =
      (Set.univ : Set ℝ) := by
  apply Set.eq_univ_of_forall
  intro s
  have hs0 : affineSheetHorizontalParam s ∈
      affineSheetNSRSSkeleton.zeroFibre := by
    rw [← range_affineSheetHorizontalParam_eq_zeroFibre]
    exact ⟨s, rfl⟩
  rw [← iUnion_affineJointImage_eq_zeroFibre A hnonescape hne] at hs0
  rcases Set.mem_iUnion.1 hs0 with ⟨p, hp⟩
  exact Set.mem_iUnion.2 ⟨p, hp⟩

/-- The horizontal parametrization maps the exact real base onto the exact
same pair-indexed cross-image. -/
theorem image_affineJointImageTangentBase_eq_jointImage
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (p : ℕ × ℕ) :
    affineSheetHorizontalParam ''
        affineJointImageTangentBase A hnonescape hne p =
      affineJointImage A hnonescape hne p := by
  apply Set.Subset.antisymm
  · rintro z ⟨s, hs, rfl⟩
    exact hs
  · intro z hz
    have hz0 : z ∈ affineSheetNSRSSkeleton.zeroFibre := by
      rw [← iUnion_affineJointImage_eq_zeroFibre A hnonescape hne]
      exact Set.mem_iUnion.2 ⟨p, hz⟩
    rw [← range_affineSheetHorizontalParam_eq_zeroFibre] at hz0
    rcases hz0 with ⟨s, rfl⟩
    exact ⟨s, hz, rfl⟩

/-- On any Borel subset of the horizontal zero fibre, the existing isometric
parametrization identifies real volume with ambient `H¹`. -/
theorem volume_horizontalParam_preimage_eq_H1
    (S : Set Plane) (hS : MeasurableSet S)
    (hzero : S ⊆ affineSheetNSRSSkeleton.zeroFibre) :
    volume (affineSheetHorizontalParam ⁻¹' S) =
      Measure.euclideanHausdorffMeasure 1 S := by
  have hmap := congrArg (fun mu : Measure Plane => mu S)
    map_euclideanHausdorffMeasure_affineSheetHorizontalParam
  rw [euclideanHausdorffMeasure_one_real_eq_volume,
    Measure.map_apply_of_aemeasurable
      affineSheetHorizontalParam_isometry.continuous.measurable.aemeasurable hS,
    Measure.restrict_apply hS, inter_eq_left.mpr hzero] at hmap
  exact hmap

/-- Exact all-pair area identity for the concrete base and the same literal
cross-image. -/
theorem volume_affineJointImageTangentBase_eq_H1_jointImage
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (p : ℕ × ℕ) :
    volume (affineJointImageTangentBase A hnonescape hne p) =
      Measure.euclideanHausdorffMeasure 1
        (affineJointImage A hnonescape hne p) := by
  apply volume_horizontalParam_preimage_eq_H1
  · exact measurableSet_affineJointImage A hnonescape hne p.1 p.2
  · intro z hz
    rw [← iUnion_affineJointImage_eq_zeroFibre A hnonescape hne]
    exact Set.mem_iUnion.2 ⟨p, hz⟩

/-- Ordered pair disjointification is the identity on any pairwise-disjoint
parent family. -/
theorem pairDisjointifiedTangentBase_eq_of_pairwise
    (base : ℕ × ℕ → Set ℝ)
    (hpair : Pairwise (Function.onFun Disjoint base)) (p : ℕ × ℕ) :
    pairDisjointifiedTangentBase base p = base p := by
  apply Set.Subset.antisymm
  · intro x hx
    simpa only [Nat.unpair_pair] using hx.1
  · intro x hx
    refine ⟨by simpa only [Nat.unpair_pair] using hx, ?_⟩
    intro hprevious
    rcases Set.mem_iUnion.1 hprevious with ⟨n, hn⟩
    rcases Set.mem_iUnion.1 hn with ⟨hnlt, hxn⟩
    have hne : Nat.unpair n ≠ p := by
      intro heq
      have : n = Nat.pair p.1 p.2 := by
        calc
          n = Nat.pair (Nat.unpair n).1 (Nat.unpair n).2 := (Nat.pair_unpair n).symm
          _ = Nat.pair p.1 p.2 := by rw [heq]
      exact (Nat.ne_of_lt (Finset.mem_range.mp hnlt)) this
    exact Set.disjoint_left.mp (hpair hne) hxn hx

/-- The concrete all-pair family is unchanged by pair disjointification. -/
theorem pairDisjointified_affineJointImageTangentBase_eq
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (p : ℕ × ℕ) :
    pairDisjointifiedTangentBase
        (affineJointImageTangentBase A hnonescape hne) p =
      affineJointImageTangentBase A hnonescape hne p :=
  pairDisjointifiedTangentBase_eq_of_pairwise _
    (pairwiseDisjoint_affineJointImageTangentBase A hnonescape hne) p

/-- The pair-owned bases retain the complete tangent-axis cover. -/
theorem iUnion_pairDisjointified_affineJointImageTangentBase_eq_univ
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    (⋃ p : ℕ × ℕ, pairDisjointifiedTangentBase
      (affineJointImageTangentBase A hnonescape hne) p) = (Set.univ : Set ℝ) := by
  simp_rw [pairDisjointified_affineJointImageTangentBase_eq A hnonescape hne]
  exact iUnion_affineJointImageTangentBase_eq_univ A hnonescape hne

/-- Hence the pair-owned tangent base has exactly the unweighted area of its
same-index cross-image. -/
theorem volume_pairDisjointified_affineJointImageTangentBase_eq_H1
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (p : ℕ × ℕ) :
    volume (pairDisjointifiedTangentBase
      (affineJointImageTangentBase A hnonescape hne) p) =
      Measure.euclideanHausdorffMeasure 1
        (affineJointImage A hnonescape hne p) := by
  rw [pairDisjointified_affineJointImageTangentBase_eq]
  exact volume_affineJointImageTangentBase_eq_H1_jointImage
    A hnonescape hne p

/-- The requested coefficient-weighted estimate follows from the exact area
identity under the precise scalar condition `1 ≤ c p.1`. -/
theorem volume_pairDisjointified_affineJointImageTangentBase_le_coefficient_mul_H1
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (c : ℕ → ℝ≥0∞) (p : ℕ × ℕ) (hc : 1 ≤ c p.1) :
    volume (pairDisjointifiedTangentBase
      (affineJointImageTangentBase A hnonescape hne) p) ≤
      c p.1 * Measure.euclideanHausdorffMeasure 1
        (affineJointImage A hnonescape hne p) := by
  rw [volume_pairDisjointified_affineJointImageTangentBase_eq_H1]
  exact le_mul_of_one_le_left' hc

/-- Exact typed boundary for an arbitrary supplied coefficient.  Since the
base area is already exactly `H¹`, the desired estimate is equivalent to the
remaining scalar inequality on that same cross-image. -/
theorem volume_pairDisjointified_le_coefficient_mul_H1_iff
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (c : ℕ → ℝ≥0∞) (p : ℕ × ℕ) :
    volume (pairDisjointifiedTangentBase
      (affineJointImageTangentBase A hnonescape hne) p) ≤
        c p.1 * Measure.euclideanHausdorffMeasure 1
          (affineJointImage A hnonescape hne p) ↔
      Measure.euclideanHausdorffMeasure 1
          (affineJointImage A hnonescape hne p) ≤
        c p.1 * Measure.euclideanHausdorffMeasure 1
          (affineJointImage A hnonescape hne p) := by
  rw [volume_pairDisjointified_affineJointImageTangentBase_eq_H1]

end
end VPSP.N1AffineJointImageTangentBaseProducer20260924

#print axioms VPSP.N1AffineJointImageTangentBaseProducer20260924.measurableSet_affineJointImageTangentBase
#print axioms VPSP.N1AffineJointImageTangentBaseProducer20260924.image_affineJointImageTangentBase_eq_jointImage
#print axioms VPSP.N1AffineJointImageTangentBaseProducer20260924.iUnion_affineJointImageTangentBase_eq_univ
#print axioms VPSP.N1AffineJointImageTangentBaseProducer20260924.volume_affineJointImageTangentBase_eq_H1_jointImage
#print axioms VPSP.N1AffineJointImageTangentBaseProducer20260924.pairDisjointified_affineJointImageTangentBase_eq
#print axioms VPSP.N1AffineJointImageTangentBaseProducer20260924.iUnion_pairDisjointified_affineJointImageTangentBase_eq_univ
#print axioms VPSP.N1AffineJointImageTangentBaseProducer20260924.volume_pairDisjointified_affineJointImageTangentBase_eq_H1
#print axioms VPSP.N1AffineJointImageTangentBaseProducer20260924.volume_pairDisjointified_affineJointImageTangentBase_le_coefficient_mul_H1
#print axioms VPSP.N1AffineJointImageTangentBaseProducer20260924.volume_pairDisjointified_le_coefficient_mul_H1_iff
