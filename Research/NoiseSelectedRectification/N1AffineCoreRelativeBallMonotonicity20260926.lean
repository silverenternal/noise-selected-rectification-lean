import Research.NoiseSelectedRectification.N1AffineCoreRelativeBallMiddleware20260926

/-!
# Closed inner-ball extraction for affine safe cores

This is a small radius-bookkeeping middleware: the relative-ball core theorem
is open-ball valued, while compact/area consumers need a closed ball.  We
record the monotonicity and the canonical half-radius closed-ball inclusion
without introducing any geometric or measure-theoretic premise.
-/
namespace VPSP.N1AffineCoreRelativeBallMonotonicity20260926

open Filter Set Topology MeasureTheory Metric
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924
open VPSP.N1AffineCoreRelativeBallMiddleware20260926
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923

noncomputable section
abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- A relative-core open-ball certificate is monotone under shrinking the
radius. -/
theorem ball_inter_zeroFibre_subset_relativeInteriorCore_of_le
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (k : ℕ) {x : Plane}
    {r s : ℝ}
    (hsrc : Metric.ball x r ∩ affineSheetNSRSSkeleton.zeroFibre ⊆
      affineCanonicalRelativeInteriorCore hnonescape hne k)
    (hsr : s ≤ r) :
    Metric.ball x s ∩ affineSheetNSRSSkeleton.zeroFibre ⊆
      affineCanonicalRelativeInteriorCore hnonescape hne k := by
  intro z hz
  exact hsrc (inter_subset_inter (Metric.ball_subset_ball hsr) Subset.rfl hz)

/-- Every relative-core point admits a closed half-radius ball in the core.
The closed ball is still intersected with the literal zero fibre; no ambient
thickness or physical COV is inferred. -/
theorem closedBall_half_inter_zeroFibre_subset_relativeInteriorCore
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (k : ℕ) {x : Plane}
    (hxs : x ∈ affineCanonicalRelativeInteriorCore hnonescape hne k) :
    ∃ r : ℝ, 0 < r ∧
      Metric.closedBall x (r / 2) ∩ affineSheetNSRSSkeleton.zeroFibre ⊆
        affineCanonicalRelativeInteriorCore hnonescape hne k := by
  obtain ⟨r, hr, hball⟩ :=
    exists_pos_radius_ball_inter_zeroFibre_subset_relativeInteriorCore
      hnonescape hne k hxs
  refine ⟨r, hr, ?_⟩
  intro z hz
  apply hball
  refine ⟨?_, hz.2⟩
  exact Metric.closedBall_subset_ball (by linarith [hr]) hz.1

end
end VPSP.N1AffineCoreRelativeBallMonotonicity20260926

#print axioms VPSP.N1AffineCoreRelativeBallMonotonicity20260926.ball_inter_zeroFibre_subset_relativeInteriorCore_of_le
#print axioms VPSP.N1AffineCoreRelativeBallMonotonicity20260926.closedBall_half_inter_zeroFibre_subset_relativeInteriorCore
