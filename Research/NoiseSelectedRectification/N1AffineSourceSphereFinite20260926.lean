import Research.NoiseSelectedRectification.N1AffineHorizontalGaussianTransport20260924
import Research.NoiseSelectedRectification.P2NSRSNearLevelPhysicalAllocation
import Research.NoiseSelectedRectification.P2NSRSPeriodicSheetDerivative
import Research.NoiseSelectedRectification.G2_2AffineGlobalProductWithLpEquiv20260924

/-! Any ambient Euclidean circle meets the literal affine horizontal zero
fibre in at most two points.  This is the geometric source-boundary atom for
the actual promoted affine allocation. -/

namespace VPSP.N1AffineSourceSphereFinite20260926

open Set MeasureTheory
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1AffineHorizontalGaussianTransport20260924
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicSheetDerivative
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.G2_2AffineGlobalProductWithLpEquiv20260924
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924

noncomputable section

private theorem dist_horizontal_sq (z : NSRSAmbient 2) (s : ℝ) :
    dist (affineSheetHorizontalParam s) z ^ 2 =
      (s - (planeToPair z).1) ^ 2 + (planeToPair z).2 ^ 2 := by
  let p := planeToPair z
  rw [show z = pairToPlane p by exact (pairToPlane_planeToPair z).symm]
  rw [affineSheetHorizontalParam_eq_pairToPlane, dist_eq_norm]
  change ‖pairToPlane (s, 0) - pairToPlane p‖ ^ 2 = _
  rw [← pairToPlaneLinear_apply, ← pairToPlaneLinear_apply, ← map_sub,
    pairToPlaneLinear_apply]
  have hsub : (s, (0 : ℝ)) - p = (s - p.1, -p.2) := by
    ext <;> simp
  rw [hsub, norm_sq_pairToPlane]
  simp only [pairToPlaneLinear_apply, planeToPair_pairToPlane]
  dsimp [p]
  ring

/-- The horizontal pullback of an arbitrary ambient metric sphere has at
most two points, including for an off-fibre centre or a zero radius. -/
theorem finite_horizontal_preimage_sphere (z : NSRSAmbient 2) (r : ℝ) :
    Set.Finite {s : ℝ | affineSheetHorizontalParam s ∈ Metric.sphere z r} := by
  let S : Set ℝ := {s | affineSheetHorizontalParam s ∈ Metric.sphere z r}
  by_cases hS : S.Nonempty
  · obtain ⟨s0, hs0⟩ := hS
    have hsubset : S ⊆ ({s0, 2 * (planeToPair z).1 - s0} : Set ℝ) := by
      intro s hs
      have hdist : dist (affineSheetHorizontalParam s) z = r := by
        change dist (affineSheetHorizontalParam s) z = r at hs
        exact hs
      have hdist0 : dist (affineSheetHorizontalParam s0) z = r := by
        change dist (affineSheetHorizontalParam s0) z = r at hs0
        exact hs0
      have heq : (s - (planeToPair z).1) ^ 2 =
          (s0 - (planeToPair z).1) ^ 2 := by
        have h1 := dist_horizontal_sq z s
        have h0 := dist_horizontal_sq z s0
        rw [hdist] at h1
        rw [hdist0] at h0
        nlinarith
      have hfactor : (s - s0) * (s + s0 - 2 * (planeToPair z).1) = 0 := by
        nlinarith [heq]
      rcases mul_eq_zero.mp hfactor with hleft | hright
      · simp [sub_eq_zero.mp hleft]
      · simp [show s = 2 * (planeToPair z).1 - s0 by linarith]
    exact (Set.finite_singleton _).insert _ |>.subset hsubset
  · have hempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
    simp only [S] at hempty ⊢
    rw [hempty]
    exact Set.finite_empty

/-- The boundary of every actual reciprocal-grid source is finite after
pullback to the affine zero-fibre parameter.  No choice of source centre or
radius is supplied externally. -/
theorem finite_affine_canonicalSource_frontier_trace
    (i : CanonicalSourceIndex affineSheetNSRSSkeleton) :
    Set.Finite {s : ℝ | affineSheetHorizontalParam s ∈ frontier
      (canonicalSourceOfIndex affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership i)} := by
  let r : ℝ := 1 / ((reciprocalGridCanonicalOwnedCOVCellIndex
    affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership i.1 i.2 : ℝ) + 1)
  have hsource : canonicalSourceOfIndex affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership i =
      Metric.ball (i.2 : NSRSAmbient 2) r := rfl
  rw [hsource]
  exact (finite_horizontal_preimage_sphere (i.2 : NSRSAmbient 2) r).subset
    (fun s hs => Metric.frontier_ball_subset_sphere hs)

private theorem finite_frontier_union_trace
    {X : Type*} [TopologicalSpace X] (f : ℝ → X) (S T : Set X)
    (hS : Set.Finite {x : ℝ | f x ∈ frontier S})
    (hT : Set.Finite {x : ℝ | f x ∈ frontier T}) :
    Set.Finite {x : ℝ | f x ∈ frontier (S ∪ T)} := by
  apply (hS.union hT).subset
  intro x hx
  have h := frontier_union_subset S T hx
  rcases h with h | h
  · exact Or.inl h.1
  · exact Or.inr h.2

private theorem finite_frontier_diff_trace
    {X : Type*} [TopologicalSpace X] (f : ℝ → X) (S T : Set X)
    (hS : Set.Finite {x : ℝ | f x ∈ frontier S})
    (hT : Set.Finite {x : ℝ | f x ∈ frontier T}) :
    Set.Finite {x : ℝ | f x ∈ frontier (S \ T)} := by
  apply (hS.union hT).subset
  intro x hx
  have hh := frontier_inter_subset S Tᶜ (show f x ∈ frontier (S ∩ Tᶜ) by
    change f x ∈ frontier (S \ T) at hx
    simpa only [Set.sdiff_eq] using hx)
  rcases hh with hh | hh
  · exact Or.inl hh.1
  · exact Or.inr (by change f x ∈ frontier T; simpa only [frontier_compl] using hh.2)

/-- For any finite list of actual affine source balls, the frontier of their
physical union meets the literal horizontal zero fibre in a finite set. -/
theorem finite_affine_sourceHead_frontier_trace
    (U : ℕ → CanonicalSourceIndex affineSheetNSRSSkeleton) (n : ℕ) :
    Set.Finite {s : ℝ | affineSheetHorizontalParam s ∈ frontier
      (⋃ k ∈ (Finset.range n : Set ℕ),
        canonicalSourceOfIndex affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership (U k))} := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      have hsource := finite_affine_canonicalSource_frontier_trace (U n)
      have hunion := finite_frontier_union_trace affineSheetHorizontalParam
        (⋃ k ∈ (Finset.range n : Set ℕ),
          canonicalSourceOfIndex affineSheetNSRSSkeleton
            affineSheetNSRSSkeleton_hasCleanStratumCompatibility
            affineSheetNSRSSkeleton_hasLocalStratumOwnership (U k))
        (canonicalSourceOfIndex affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership (U n)) ih hsource
      convert hunion using 2
      ext x
      simp only [Finset.range_add_one,
        Finset.coe_insert, Set.biUnion_insert]
      rw [Set.union_comm]

/-- The exact priority-disjointified source cell, including its finitely many
predecessors, has a finite boundary trace on the affine zero fibre. -/
theorem finite_affine_disjointifiedSource_frontier_trace
    (U : ℕ → CanonicalSourceIndex affineSheetNSRSSkeleton) (n : ℕ) :
    Set.Finite {s : ℝ | affineSheetHorizontalParam s ∈ frontier
      (disjointifyCover
        (fun k => canonicalSourceOfIndex affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership (U k)) n)} := by
  unfold disjointifyCover
  exact finite_frontier_diff_trace affineSheetHorizontalParam _ _
    (finite_affine_canonicalSource_frontier_trace (U n))
    (finite_affine_sourceHead_frontier_trace U n)

/-- Actual selected-cell frontier: after the literal horizontal
parametrization, the exceptional tangent set is finite.  This theorem uses
the very source indices picked by the near-level Lindelöf allocation. -/
theorem finite_affine_actual_selectedCell_frontier_trace
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    Set.Finite {s : ℝ | affineSheetHorizontalParam s ∈ frontier
      (nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)} := by
  let I : ℕ → CanonicalSourceIndex affineSheetNSRSSkeleton := fun k =>
    chosenCanonicalSourceIndex affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership
      (nearLevelCanonicalAllocationCenters affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne k)
      ((Classical.choose_spec hnonescape).2 _
        (nearLevelCanonicalAllocationCenters affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne k).property)
  have h := finite_affine_disjointifiedSource_frontier_trace I n
  have hU : ∀ k, nearLevelCanonicalAllocationSource affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne k =
      canonicalSourceOfIndex affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership (I k) := by
    intro k
    rfl
  simpa only [nearLevelCanonicalAllocatedCell, funext hU] using h

/-- The literal selected physical cell has tangent-Lebesgue-null frontier
on the affine zero fibre.  This is the missing geometric condition for the
pointwise moving-indicator DCT in the affine calibration. -/
theorem volume_affine_actual_selectedCell_frontier_trace_eq_zero
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    (volume : Measure ℝ)
      {s : ℝ | affineSheetHorizontalParam s ∈ frontier
        (nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)} = 0 :=
  (finite_affine_actual_selectedCell_frontier_trace hnonescape hne n).measure_zero volume

/-- The same finite exceptional set in the common explicit global affine
normal × tangent coordinate.  This identifies the *actual* selected physical
cell image, not an independently chosen cylinder or proxy allocation. -/
theorem finite_affine_actual_selectedCell_globalProduct_frontier_zeroTrace
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    Set.Finite {s : ℝ | (0, s) ∈ frontier
      (affineGlobalProductLinearEquiv ''
        nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)} := by
  let C := nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  have hzero (s : ℝ) : affineGlobalProductLinearEquiv (affineSheetHorizontalParam s) =
      (0, s) := by
    rw [affineGlobalProductLinearEquiv_apply, affineSheetGlobalProductCoordinate,
      affineSheetHorizontalParam_eq_pairToPlane, planeToPair_pairToPlane]
  have heq : {s : ℝ | (0, s) ∈ frontier (affineGlobalProductLinearEquiv '' C)} =
      {s : ℝ | affineSheetHorizontalParam s ∈ frontier C} := by
    ext s
    change (0, s) ∈ frontier (affineGlobalProductLinearEquiv '' C) ↔
      affineSheetHorizontalParam s ∈ frontier C
    rw [← hzero s]
    have hfront := affineGlobalProductLinearEquiv.toHomeomorph.image_frontier C
    change affineGlobalProductLinearEquiv '' frontier C =
      frontier (affineGlobalProductLinearEquiv '' C) at hfront
    constructor
    · intro hs
      rw [← hfront] at hs
      rcases hs with ⟨z, hz, heqz⟩
      exact (affineGlobalProductLinearEquiv.injective heqz).symm ▸ hz
    · intro hs
      rw [← hfront]
      exact ⟨affineSheetHorizontalParam s, hs, rfl⟩
  rw [heq]
  exact finite_affine_actual_selectedCell_frontier_trace hnonescape hne n

theorem volume_affine_actual_selectedCell_globalProduct_frontier_zeroTrace_eq_zero
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    (volume : Measure ℝ) {s : ℝ | (0, s) ∈ frontier
      (affineGlobalProductLinearEquiv ''
        nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)} = 0 :=
  (finite_affine_actual_selectedCell_globalProduct_frontier_zeroTrace
    hnonescape hne n).measure_zero volume

end
end VPSP.N1AffineSourceSphereFinite20260926

#print axioms VPSP.N1AffineSourceSphereFinite20260926.finite_horizontal_preimage_sphere
#print axioms VPSP.N1AffineSourceSphereFinite20260926.finite_affine_actual_selectedCell_frontier_trace
#print axioms VPSP.N1AffineSourceSphereFinite20260926.volume_affine_actual_selectedCell_frontier_trace_eq_zero
#print axioms VPSP.N1AffineSourceSphereFinite20260926.volume_affine_actual_selectedCell_globalProduct_frontier_zeroTrace_eq_zero
