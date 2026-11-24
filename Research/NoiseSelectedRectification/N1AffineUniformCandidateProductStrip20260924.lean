import Research.NoiseSelectedRectification.N1AffineFixedCandidatePosteriorComplement20260924
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Uniform affine candidate: Gaussian compact head and literal product strip

The target throughout this file is the prior- and noise-independent
`affineUniformCandidateUnion`.  Ambient thickness around a Gaussian-large
compact tangent head is converted into a literal strip in the global
`(normal,tangent)` coordinate by the exact distance identity for the affine
coordinate inverse.
-/

namespace VPSP.N1AffineUniformCandidateProductStrip20260924

open Set Metric Topology MeasureTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicSheetDerivative
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.N1AffineHorizontalGaussianTransport20260924
open VPSP.N1AffineCanonicalBoundaryHausdorffNull20260924
open VPSP.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924
open VPSP.N1AffineAEOwnedCoverAssembly20260924
open VPSP.N1AffineUniformGlobalOwnedCOV20260924
open VPSP.N1AffineSafeCoreGaussianCompactHead20260924
open VPSP.N1AffineFixedCandidatePosteriorComplement20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- A compact subset of the fixed open uniform union has positive ambient
thickness in that same fixed union. -/
theorem exists_compactHead_thickening_subset_affineUniformCandidateUnion
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {head : Set Plane} (hcompact : IsCompact head)
    (hhead : head ⊆ affineUniformCandidateUnion
      (A := A) (hnonescape := hnonescape) (hne := hne)) :
    ∃ delta : ℝ, 0 < delta ∧
      thickening delta head ⊆ affineUniformCandidateUnion
        (A := A) (hnonescape := hnonescape) (hne := hne) :=
  hcompact.exists_thickening_subset_open
    isOpen_affineUniformCandidateUnion hhead

/-- At zero normal coordinate, the global affine inverse is the proved
horizontal parametrization. -/
theorem affineSheetGlobalProductCoordinateInv_zero_eq_horizontalParam (t : ℝ) :
    affineSheetGlobalProductCoordinateInv (0, t) =
      affineSheetHorizontalParam t := by
  rw [affineSheetGlobalProductCoordinateInv,
    affineSheetHorizontalParam_eq_pairToPlane]

/-- Exact normal displacement in the literal global affine coordinate. -/
theorem dist_affineSheetGlobalProductCoordinateInv_sameTangent
    (a t : ℝ) :
    dist (affineSheetGlobalProductCoordinateInv (a, t))
      (affineSheetGlobalProductCoordinateInv (0, t)) = |a| := by
  rw [dist_eq_norm]
  change ‖pairToPlane (t, a) - pairToPlane (t, 0)‖ = |a|
  have hsub : pairToPlane (t, a) - pairToPlane (t, 0) =
      pairToPlane (0, a) := by
    apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
    ext i
    fin_cases i <;> simp [pairToPlane]
  rw [hsub]
  have hsquare := norm_sq_pairToPlane 0 a
  norm_num at hsquare
  nlinarith [norm_nonneg (pairToPlane (0, a)), abs_nonneg a, sq_abs a]

/-- Literal ambient pullback of a normal strip over a physical tangent head. -/
def affineProductStripOverHead (head : Set Plane) (r : ℝ) : Set Plane :=
  affineSheetGlobalProductCoordinate ⁻¹'
    {p : ℝ × ℝ | |p.1| < r ∧
      affineSheetGlobalProductCoordinateInv (0, p.2) ∈ head}

/-- If the ambient `delta`-thickening of `head` is in the fixed candidate
union, every literal product strip of normal radius `r < delta` is in that
same union. -/
theorem affineProductStripOverHead_subset_affineUniformCandidateUnion
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {head : Set Plane} {r delta : ℝ} (hrdelta : r < delta)
    (hthick : thickening delta head ⊆ affineUniformCandidateUnion
      (A := A) (hnonescape := hnonescape) (hne := hne)) :
    affineProductStripOverHead head r ⊆ affineUniformCandidateUnion
      (A := A) (hnonescape := hnonescape) (hne := hne) := by
  intro z hz
  let p := affineSheetGlobalProductCoordinate z
  let y := affineSheetGlobalProductCoordinateInv (0, p.2)
  have hy : y ∈ head := hz.2
  have hzrepr : affineSheetGlobalProductCoordinateInv p = z :=
    affineSheetGlobalProductCoordinate_left_inv z
  have hdist : dist z y < delta := by
    calc
      dist z y = |p.1| := by
        rw [← hzrepr]
        exact dist_affineSheetGlobalProductCoordinateInv_sameTangent p.1 p.2
      _ < r := hz.1
      _ < delta := hrdelta
  exact hthick ((ball_subset_thickening hy delta) (mem_ball.mpr hdist))

/-- Final fixed-union package: a Gaussian-large compact tangent head, a
positive ambient thickness, and a positive literal normal product strip all
lie in the same prior/noise-independent candidate union. -/
theorem exists_gaussianLarge_compactHead_uniformProductStrip
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {eta : ℝ} (heta : 0 < eta) :
    ∃ head : Set Plane, ∃ delta r : ℝ,
      IsCompact head ∧
      head ⊆ affineSheetNSRSSkeleton.zeroFibre ∧
      affineTangentStandardGaussian headᶜ < ENNReal.ofReal eta ∧
      0 < r ∧ r < delta ∧
      thickening delta head ⊆ affineUniformCandidateUnion
        (A := A) (hnonescape := hnonescape) (hne := hne) ∧
      affineProductStripOverHead head r ⊆ affineUniformCandidateUnion
        (A := A) (hnonescape := hnonescape) (hne := hne) := by
  obtain ⟨head, hcompact, hzero, hhead, hmass⟩ :=
    exists_compact_zeroFibreHead_fixedCandidate heta
  obtain ⟨delta, hdelta, hthick⟩ :=
    exists_compactHead_thickening_subset_affineUniformCandidateUnion
      hcompact hhead
  let r := delta / 2
  have hr : 0 < r := by dsimp only [r]; linarith
  have hrdelta : r < delta := by dsimp only [r]; linarith
  exact ⟨head, delta, r, hcompact, hzero, hmass, hr, hrdelta, hthick,
    affineProductStripOverHead_subset_affineUniformCandidateUnion
      hrdelta hthick⟩

end
end VPSP.N1AffineUniformCandidateProductStrip20260924

#print axioms VPSP.N1AffineUniformCandidateProductStrip20260924.dist_affineSheetGlobalProductCoordinateInv_sameTangent
#print axioms VPSP.N1AffineUniformCandidateProductStrip20260924.affineProductStripOverHead_subset_affineUniformCandidateUnion
#print axioms VPSP.N1AffineUniformCandidateProductStrip20260924.exists_gaussianLarge_compactHead_uniformProductStrip
