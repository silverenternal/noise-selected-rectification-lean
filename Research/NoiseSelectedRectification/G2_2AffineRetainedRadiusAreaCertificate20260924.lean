import Research.NoiseSelectedRectification.G2_2AffineActualTangentJacobian20260924
import Research.NoiseSelectedRectification.G2_2CanonicalEuclideanCoordinateIdentification20260921

/-!
# Retained affine area radius and exact footprint certificate

The existing continuous anchored allocation forgets the local area radius.
This file supplies the minimal typed middleware that reattaches such a radius
at the exact anchored centre and converts literal footprint containment plus
same-cross-cell incidence into the existing
`AffineSameCrossImageAreaCertificate`.
-/

namespace VPSP.G2_2AffineRetainedRadiusAreaCertificate20260924

open Set Metric MeasureTheory
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSPhysicalBaseIncidence VPSP.P2ActualTangentSliceArea
open VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSCanonicalPhysicalRegion VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineContinuousJointRefinementInterface20260924
open VPSP.G1_2AffineJointCanonicalChildBridge20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSameCrossImageAreaCertificate20260924
open VPSP.G2_2AffineActualTangentJacobian20260924
open VPSP.G2_2CanonicalEuclideanCoordinateIdentification20260921

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- The exact affine stratum point underlying anchored index `i`. -/
def affineAnchoredAreaCenter
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (i : ℕ) : affineSheetPlaneStratum () :=
  ⟨(A.allocation.anchored.center i : Plane), by
    rw [← affineSheetNSRSSkeleton_zeroFibre]
    exact (A.allocation.anchored.center i).property⟩

/-- A retained local area window at one literal anchored centre.  Its radius,
centre coordinate, source measure, target Hausdorff measure, and slice map
are all the objects consumed later by the same-cross-image certificate. -/
structure AffineAnchoredCertifiedAreaWindow
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (i : ℕ) where
  radius : ℝ
  radius_pos : 0 < radius
  subcell_area : ∀ s ⊆ closedBall
      (euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (A.allocation.anchored.center i : Plane)
        (A.allocation.anchored.center i : Plane)).snd radius,
    MeasurableSet s →
      volume s = Measure.euclideanHausdorffMeasure 1
        (actualZeroSlice affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          (A.allocation.anchored.center i : Plane) '' s)

/-- Every existing anchored centre admits a retained certified area window.
No property of the allocation cell is inferred; this theorem only restores
the centre-local datum that its current structure omitted. -/
theorem exists_affineAnchoredCertifiedAreaWindow
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (i : ℕ) : Nonempty (AffineAnchoredCertifiedAreaWindow A i) := by
  obtain ⟨r, hr, harea⟩ := exists_local_affineActualZeroSlice_volume_eq_H1
    (affineAnchoredAreaCenter A i)
  refine ⟨⟨r, hr, ?_⟩⟩
  intro s hs hmeas
  exact harea s hs hmeas

/-- Exact coordinate-image middleware for the remaining containment atom.
If the selected physical cell's image under the literal Euclidean selected
chart lies in the retained coordinate ball, then its canonical base footprint
lies in the corresponding tangent ball.  This uses the `WithLp 2` second
projection inequality; it does not replace the chart image by an ambient
physical ball. -/
theorem affineBaseFootprint_subset_certifiedTangentBall_of_chartImage
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (cell : Set Plane) (i : ℕ) (r : ℝ)
    (himage :
      euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (A.allocation.anchored.center i : Plane) '' cell ⊆
        closedBall
          (euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
            (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
            (A.allocation.anchored.center i : Plane)
            (A.allocation.anchored.center i : Plane)) r) :
    affineBaseFootprint A cell i ⊆ closedBall
      (euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (A.allocation.anchored.center i : Plane)
        (A.allocation.anchored.center i : Plane)).snd r := by
  let x : Plane := A.allocation.anchored.center i
  let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
  let p0 := euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward hf x x
  intro t ht
  have hp0fst : p0.fst = derivativeRangeProjection
      (fderiv ℝ affineSheetNSRSSkeleton.forward x)
      (affineSheetNSRSSkeleton.forward x) := by
    rfl
  have hraw : (p0.fst, t) ∈ canonicalOwnedCoordinateSubcell
      affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility x cell := by
    change (derivativeRangeProjection
      (fderiv ℝ affineSheetNSRSSkeleton.forward x)
      (affineSheetNSRSSkeleton.forward x), t) ∈
        canonicalOwnedCoordinateSubcell affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility x cell at ht
    rwa [hp0fst]
  have hcoord : WithLp.toLp 2 (p0.fst, t) ∈
      euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward hf x '' cell := by
    rw [euclideanRankSelectedChart_image_eq_toLp_canonicalOwnedCoordinateSubcell
      affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility x cell]
    exact ⟨(p0.fst, t), hraw, rfl⟩
  have hball : WithLp.toLp 2 (p0.fst, t) ∈ closedBall p0 r := by
    exact himage hcoord
  rw [mem_closedBall] at hball ⊢
  simpa [p0, x, hf] using
    (WithLp.dist_snd_le (WithLp.toLp 2 (p0.fst, t)) p0).trans hball

/-- Literal footprint containment in a retained window transports its area
formula to every Borel subcell of that same footprint. -/
theorem AffineAnchoredCertifiedAreaWindow.footprint_subcell_area
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {cell : Set Plane} {i : ℕ}
    (W : AffineAnchoredCertifiedAreaWindow A i)
    (hcontain : affineBaseFootprint A cell i ⊆ closedBall
      (euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (A.allocation.anchored.center i : Plane)
        (A.allocation.anchored.center i : Plane)).snd W.radius) :
    ∀ s ⊆ affineBaseFootprint A cell i, MeasurableSet s →
      volume s = Measure.euclideanHausdorffMeasure 1
        (affineActualZeroSlice A i '' s) := by
  intro s hs hmeas
  exact W.subcell_area s (hs.trans hcontain) hmeas

/-- Exact constructor for the existing same-cross-image area certificate.
The footprint, allocation, centre, child indices, slice map, and measures are
unchanged.  This theorem exposes containment in the retained certified ball
as the only additional area-side producer. -/
theorem AffineAnchoredCertifiedAreaWindow.toSameCrossImageAreaCertificate
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {cell : Set Plane} {i k : ℕ}
    (W : AffineAnchoredCertifiedAreaWindow A i)
    (hmeas : MeasurableSet (affineBaseFootprint A cell i))
    (hjoint : affineBaseFootprint A cell i ⊆
      affineJointCell A (affineCanonicalChild hnonescape hne) i k)
    (hcontain : affineBaseFootprint A cell i ⊆ closedBall
      (euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (A.allocation.anchored.center i : Plane)
        (A.allocation.anchored.center i : Plane)).snd W.radius) :
    AffineSameCrossImageAreaCertificate A hnonescape hne cell i k where
  footprint_measurable := hmeas
  footprint_subset_jointCell := hjoint
  subcell_area := W.footprint_subcell_area hcontain

/-- Coordinate-image consumer form.  A selected cell whose exact selected
chart image fits the retained area ball yields the same-cross-image area
certificate directly. -/
theorem AffineAnchoredCertifiedAreaWindow.toSameCrossImageAreaCertificate_of_chartImage
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {cell : Set Plane} {i k : ℕ}
    (W : AffineAnchoredCertifiedAreaWindow A i)
    (hmeas : MeasurableSet (affineBaseFootprint A cell i))
    (hjoint : affineBaseFootprint A cell i ⊆
      affineJointCell A (affineCanonicalChild hnonescape hne) i k)
    (himage :
      euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (A.allocation.anchored.center i : Plane) '' cell ⊆
        closedBall
          (euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
            (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
            (A.allocation.anchored.center i : Plane)
            (A.allocation.anchored.center i : Plane)) W.radius) :
    AffineSameCrossImageAreaCertificate A hnonescape hne cell i k :=
  W.toSameCrossImageAreaCertificate hmeas hjoint
    (affineBaseFootprint_subset_certifiedTangentBall_of_chartImage
      A cell i W.radius himage)

end
end VPSP.G2_2AffineRetainedRadiusAreaCertificate20260924

#print axioms VPSP.G2_2AffineRetainedRadiusAreaCertificate20260924.exists_affineAnchoredCertifiedAreaWindow
#print axioms VPSP.G2_2AffineRetainedRadiusAreaCertificate20260924.affineBaseFootprint_subset_certifiedTangentBall_of_chartImage
#print axioms VPSP.G2_2AffineRetainedRadiusAreaCertificate20260924.AffineAnchoredCertifiedAreaWindow.footprint_subcell_area
#print axioms VPSP.G2_2AffineRetainedRadiusAreaCertificate20260924.AffineAnchoredCertifiedAreaWindow.toSameCrossImageAreaCertificate
#print axioms VPSP.G2_2AffineRetainedRadiusAreaCertificate20260924.AffineAnchoredCertifiedAreaWindow.toSameCrossImageAreaCertificate_of_chartImage
