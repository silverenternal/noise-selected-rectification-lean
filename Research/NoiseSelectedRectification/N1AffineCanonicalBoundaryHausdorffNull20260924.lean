import Research.NoiseSelectedRectification.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924
import Research.NoiseSelectedRectification.N1AffineHorizontalGaussianTransport20260924
import Research.NoiseSelectedRectification.N1AffineJointImageTangentBaseProducer20260924
import Mathlib.MeasureTheory.Order.UpperLower

/-!
# The literal affine canonical boundary remainder is H1-null

Every allocation source is a positive-radius ambient
Euclidean ball whose centre lies on the horizontal affine zero fibre.  Hence
the part of a later child lying in the closure of earlier sources but in none
of those sources pulls back to a countable union of two-point real spheres.

-/

namespace VPSP.N1AffineCanonicalBoundaryHausdorffNull20260924

open Set MeasureTheory Metric
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalGridCOV VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1AffineHorizontalGaussianTransport20260924
open VPSP.N1AffineJointImageTangentBaseProducer20260924
open VPSP.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

variable
  (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership)
  (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)

/-- The centre of the literal reciprocal-grid ball at allocation index `j`. -/
abbrev affineCanonicalSourceCentre (j : ℕ) : Plane :=
  (nearLevelCanonicalAllocationBase affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne j : Plane)

/-- The positive reciprocal-grid radius of that same literal source. -/
def affineCanonicalSourceRadius (j : ℕ) : ℝ :=
  1 / ((reciprocalGridCanonicalOwnedCOVCellIndex affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership
    (nearLevelCanonicalAllocationLabel affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne j)
    (nearLevelCanonicalAllocationBase affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne j) : ℝ) + 1)

theorem affineCanonicalSourceRadius_pos (j : ℕ) :
    0 < affineCanonicalSourceRadius hnonescape hne j := by
  unfold affineCanonicalSourceRadius
  positivity

/-- Unfolding the exported allocation index exposes the actual metric ball. -/
theorem nearLevelCanonicalAllocationSource_eq_ball (j : ℕ) :
    nearLevelCanonicalAllocationSource affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne j =
      ball (affineCanonicalSourceCentre hnonescape hne j)
        (affineCanonicalSourceRadius hnonescape hne j) := by
  rw [nearLevelCanonicalAllocationSource_eq_canonicalSourceOfIndex]
  rfl

/-- Every reciprocal-grid ball centre is on the exact horizontal zero fibre. -/
theorem affineCanonicalSourceCentre_mem_zeroFibre (j : ℕ) :
    affineCanonicalSourceCentre hnonescape hne j ∈
      affineSheetNSRSSkeleton.zeroFibre := by
  rw [affineSheetNSRSSkeleton_zeroFibre]
  change affineCanonicalSourceCentre hnonescape hne j ∈
    affineSheetNSRSSkeleton.stratum ()
  simpa only [Subsingleton.elim
    (nearLevelCanonicalAllocationLabel affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne j) ()] using
    (nearLevelCanonicalAllocationBase affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne j).property

/-- The pullback of each ambient source sphere is a two-point real sphere,
and in particular is countable. -/
theorem countable_preimage_affineCanonicalSourceSphere (j : ℕ) :
    (affineSheetHorizontalParam ⁻¹'
      sphere (affineCanonicalSourceCentre hnonescape hne j)
        (affineCanonicalSourceRadius hnonescape hne j)).Countable := by
  have hc := affineCanonicalSourceCentre_mem_zeroFibre hnonescape hne j
  rw [← range_affineSheetHorizontalParam_eq_zeroFibre] at hc
  rcases hc with ⟨c, hc⟩
  rw [← hc, affineSheetHorizontalParam_isometry.preimage_sphere]
  rw [Real.sphere_eq_pair c
    (affineCanonicalSourceRadius_pos hnonescape hne j).le]
  exact Set.toFinite _ |>.countable

private theorem measurableSet_affineCanonicalPreviousSources (k : ℕ) :
    MeasurableSet (affineCanonicalPreviousSources hnonescape hne k) := by
  apply MeasurableSet.iUnion
  intro j
  apply MeasurableSet.iUnion
  intro _hj
  exact (isOpen_nearLevelCanonicalSource affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape
    (nearLevelCanonicalAllocationCenters affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne j)).measurableSet

private theorem measurableSet_affineCanonicalBoundaryRemainder (k : ℕ) :
    MeasurableSet (affineCanonicalBoundaryRemainder hnonescape hne k) := by
  apply MeasurableSet.inter
  · apply MeasurableSet.diff
    · apply MeasurableSet.inter
      · exact (isOpen_nearLevelCanonicalSource affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape
          (nearLevelCanonicalAllocationCenters affineSheetNSRSSkeleton
            affineSheetNSRSSkeleton_hasCleanStratumCompatibility
            affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne k)).measurableSet
      · exact isClosed_closure.measurableSet
    · exact measurableSet_affineCanonicalPreviousSources hnonescape hne k
  · rw [affineSheetNSRSSkeleton_zeroFibre]
    exact measurable_affineSheetPlaneStratum ()

/-- Literal boundary nullity.  No regularity premise is added: it follows
from the already selected reciprocal-grid balls and the horizontal affine
geometry. -/
theorem euclideanHausdorffMeasure_one_affineCanonicalBoundaryRemainder (k : ℕ) :
    (Measure.euclideanHausdorffMeasure 1 : Measure Plane)
      (affineCanonicalBoundaryRemainder hnonescape hne k) = 0 := by
  have hcountable :
      (affineSheetHorizontalParam ⁻¹'
        affineCanonicalBoundaryRemainder hnonescape hne k).Countable := by
    apply (Set.countable_iUnion fun j =>
      countable_preimage_affineCanonicalSourceSphere hnonescape hne j).mono
    intro s hs
    have hsboundary := hs
    change affineSheetHorizontalParam s ∈
      ((nearLevelCanonicalAllocationSource affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne k ∩
        closure (affineCanonicalPreviousSources hnonescape hne k)) \
          affineCanonicalPreviousSources hnonescape hne k) ∩
            affineSheetNSRSSkeleton.zeroFibre at hsboundary
    have hsclose := hsboundary.1.1.2
    rw [affineCanonicalPreviousSources,
      Set.Finite.closure_biUnion (Finset.range k).finite_toSet] at hsclose
    rcases Set.mem_iUnion.mp hsclose with ⟨j, hsclose⟩
    rcases Set.mem_iUnion.mp hsclose with ⟨hj, hsclose⟩
    have hsnot : affineSheetHorizontalParam s ∉
        nearLevelCanonicalAllocationSource affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne j := by
      intro hsin
      exact hsboundary.1.2 (Set.mem_iUnion.mpr ⟨j,
        Set.mem_iUnion.mpr ⟨hj, hsin⟩⟩)
    rw [nearLevelCanonicalAllocationSource_eq_ball hnonescape hne j] at hsclose
    rw [nearLevelCanonicalAllocationSource_eq_ball hnonescape hne j] at hsnot
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    change affineSheetHorizontalParam s ∈
      sphere (affineCanonicalSourceCentre hnonescape hne j)
        (affineCanonicalSourceRadius hnonescape hne j)
    rw [mem_sphere]
    exact le_antisymm
      (mem_closedBall.mp (closure_ball_subset_closedBall hsclose))
      (not_lt.mp (by simpa only [mem_ball] using hsnot))
  have hvolume : volume
      (affineSheetHorizontalParam ⁻¹'
        affineCanonicalBoundaryRemainder hnonescape hne k) = 0 :=
    hcountable.measure_zero volume
  rw [← volume_horizontalParam_preimage_eq_H1
    (affineCanonicalBoundaryRemainder hnonescape hne k)
    (measurableSet_affineCanonicalBoundaryRemainder hnonescape hne k)]
  · exact hvolume
  · exact fun _ hz => hz.2

/-- Consequently the safe relative-interior cores cover the literal affine
zero fibre almost everywhere for ambient `H¹`, with no added boundary
regularity hypothesis. -/
theorem ae_euclideanHausdorffMeasure_one_mem_iUnion_relativeInteriorCore :
    ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure 1 : Measure Plane),
      x ∈ affineSheetNSRSSkeleton.zeroFibre →
        x ∈ ⋃ k, affineCanonicalRelativeInteriorCore hnonescape hne k := by
  exact ae_mem_iUnion_relativeInteriorCore_of_boundary_null hnonescape hne
    (Measure.euclideanHausdorffMeasure 1 : Measure Plane)
    (euclideanHausdorffMeasure_one_affineCanonicalBoundaryRemainder
      hnonescape hne)

end
end VPSP.N1AffineCanonicalBoundaryHausdorffNull20260924

#print axioms VPSP.N1AffineCanonicalBoundaryHausdorffNull20260924.nearLevelCanonicalAllocationSource_eq_ball
#print axioms VPSP.N1AffineCanonicalBoundaryHausdorffNull20260924.countable_preimage_affineCanonicalSourceSphere
#print axioms VPSP.N1AffineCanonicalBoundaryHausdorffNull20260924.euclideanHausdorffMeasure_one_affineCanonicalBoundaryRemainder
#print axioms VPSP.N1AffineCanonicalBoundaryHausdorffNull20260924.ae_euclideanHausdorffMeasure_one_mem_iUnion_relativeInteriorCore
