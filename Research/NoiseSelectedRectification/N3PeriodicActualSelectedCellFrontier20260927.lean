import Research.NoiseSelectedRectification.N1AffineSourceSphereFinite20260926
import Research.NoiseSelectedRectification.N2PeriodicSelectedPhysicalTailNSRSTransport20260927
import Research.NoiseSelectedRectification.N3FixedCellIndicatorStability20260926

/-! Finite zero-sheet frontier traces for the actual original periodic
canonical selected cells. The source balls and selected indices are literal. -/

namespace VPSP.N3PeriodicActualSelectedCellFrontier20260927

open Set MeasureTheory Filter Topology
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.N1AffineSourceSphereFinite20260926
open VPSP.N1AffineHorizontalGaussianTransport20260924
open VPSP.N3FixedCellIndicatorStability20260926

noncomputable section

/-- The zero-sheet trace of every literal periodic canonical source-ball
frontier is finite, for any selected source index. -/
theorem finite_periodic_canonicalSource_frontier_trace
    (i : CanonicalSourceIndex periodicNSRSSkeleton) :
    Set.Finite {s : ℝ | pairToPlane (s, 0) ∈ frontier
      (canonicalSourceOfIndex periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership i)} := by
  let r : ℝ := 1 / ((reciprocalGridCanonicalOwnedCOVCellIndex
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership i.1 i.2 : ℝ) + 1)
  have hsource : canonicalSourceOfIndex periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership i =
      Metric.ball (i.2 : NSRSAmbient 2) r := rfl
  rw [hsource]
  have hfin := finite_horizontal_preimage_sphere (i.2 : NSRSAmbient 2) r
  apply hfin.subset
  intro s hs
  change affineSheetHorizontalParam s ∈ Metric.sphere (i.2 : NSRSAmbient 2) r
  rw [affineSheetHorizontalParam_eq_pairToPlane]
  exact Metric.frontier_ball_subset_sphere hs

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

/-- Any finite periodic source head has finite frontier trace on the literal
zero sheet. -/
theorem finite_periodic_sourceHead_frontier_trace
    (U : ℕ → CanonicalSourceIndex periodicNSRSSkeleton) (n : ℕ) :
    Set.Finite {s : ℝ | pairToPlane (s, 0) ∈ frontier
      (⋃ k ∈ (Finset.range n : Set ℕ),
        canonicalSourceOfIndex periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership (U k))} := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hsource := finite_periodic_canonicalSource_frontier_trace (U n)
      have hunion := finite_frontier_union_trace (fun s : ℝ => pairToPlane (s, 0))
        (⋃ k ∈ (Finset.range n : Set ℕ),
          canonicalSourceOfIndex periodicNSRSSkeleton
            periodicNSRSSkeleton_hasCleanStratumCompatibility
            periodicNSRSSkeleton_hasLocalStratumOwnership (U k))
        (canonicalSourceOfIndex periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership (U n)) ih hsource
      convert hunion using 2
      ext x
      simp only [Finset.range_add_one, Finset.coe_insert, Set.biUnion_insert]
      rw [Set.union_comm]

/-- Priority disjointification preserves finite zero-sheet frontier trace. -/
theorem finite_periodic_disjointifiedSource_frontier_trace
    (U : ℕ → CanonicalSourceIndex periodicNSRSSkeleton) (n : ℕ) :
    Set.Finite {s : ℝ | pairToPlane (s, 0) ∈ frontier
      (disjointifyCover
        (fun k => canonicalSourceOfIndex periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership (U k)) n)} := by
  unfold disjointifyCover
  exact finite_frontier_diff_trace (fun s : ℝ => pairToPlane (s, 0)) _ _
    (finite_periodic_canonicalSource_frontier_trace (U n))
    (finite_periodic_sourceHead_frontier_trace U n)

/-- The *actual* nonconstructively enumerated periodic selected cell has a
finite exceptional tangent set on the zero sheet. -/
theorem finite_periodic_actual_selectedCell_frontier_trace
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    Set.Finite {s : ℝ | pairToPlane (s, 0) ∈ frontier
      (nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)} := by
  let I : ℕ → CanonicalSourceIndex periodicNSRSSkeleton := fun k =>
    chosenCanonicalSourceIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership
      (nearLevelCanonicalAllocationCenters periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne k)
      ((Classical.choose_spec hnonescape).2 _
        (nearLevelCanonicalAllocationCenters periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne k).property)
  have h := finite_periodic_disjointifiedSource_frontier_trace I n
  have hU : ∀ k, nearLevelCanonicalAllocationSource periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne k =
      canonicalSourceOfIndex periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership (I k) := by
    intro k
    rfl
  simpa only [nearLevelCanonicalAllocatedCell, funext hU] using h

/-- The actual selected-cell frontier has zero tangent Lebesgue mass on
the periodic zero sheet. -/
theorem volume_periodic_actual_selectedCell_frontier_trace_eq_zero
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    (volume : Measure ℝ) {s : ℝ | pairToPlane (s, 0) ∈ frontier
      (nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)} = 0 :=
  (finite_periodic_actual_selectedCell_frontier_trace hnonescape hne n).measure_zero volume

/-- Pointwise stability outside the actual cell's frontier. -/
theorem periodic_actualSelectedCell_normalRay_stable_of_not_frontier
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ)
    (s u : ℝ)
    (hs : pairToPlane (s, 0) ∉ frontier
      (nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (pairToPlane (s, epsilon * u) ∈
        nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n ↔
      pairToPlane (s, 0) ∈
        nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n) := by
  let C := nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  have hid : Tendsto (fun epsilon : ℝ => epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hpair : Tendsto (fun epsilon : ℝ => (s, epsilon * u))
      (𝓝[>] (0 : ℝ)) (𝓝 (s, (0 : ℝ))) := by
    simpa only [zero_mul] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 s)).prodMk_nhds
        (hid.mul_const u)
  have hpath : Tendsto (fun epsilon : ℝ => pairToPlane (s, epsilon * u))
      (𝓝[>] (0 : ℝ)) (𝓝 (pairToPlane (s, 0))) :=
    contDiff_pairToPlane.continuous.continuousAt.tendsto.comp hpair
  by_cases hC : pairToPlane (s, 0) ∈ C
  · have hi : pairToPlane (s, 0) ∈ interior C :=
      (mem_interior_iff_notMem_frontier hC).2 hs
    filter_upwards [hpath.eventually (IsOpen.mem_nhds isOpen_interior hi)] with epsilon he
    exact iff_of_true (interior_subset he) hC
  · have hpc : pairToPlane (s, 0) ∈ Cᶜ := hC
    have hfc : pairToPlane (s, 0) ∉ frontier Cᶜ := by
      simpa only [frontier_compl] using hs
    have hi : pairToPlane (s, 0) ∈ interior Cᶜ :=
      (mem_interior_iff_notMem_frontier hpc).2 hfc
    filter_upwards [hpath.eventually (IsOpen.mem_nhds isOpen_interior hi)] with epsilon he
    exact iff_of_false (fun h => (interior_subset he) h) hC

/-- Away from the finite zero-sheet boundary, every fixed physical normal
ray eventually has the same membership in the actual periodic selected cell
as its zero-normal base point. -/
theorem ae_periodic_actualSelectedCell_normalRay_stable
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    ∀ᵐ s : ℝ ∂volume, ∀ u : ℝ,
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        (pairToPlane (s, epsilon * u) ∈
          nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
            periodicNSRSSkeleton_hasCleanStratumCompatibility
            periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n ↔
        pairToPlane (s, 0) ∈
          nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
            periodicNSRSSkeleton_hasCleanStratumCompatibility
            periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n) := by
  let C := nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  have hnull : (volume : Measure ℝ) {s : ℝ | pairToPlane (s, 0) ∈ frontier C} =
      0 := volume_periodic_actual_selectedCell_frontier_trace_eq_zero hnonescape hne n
  have hgood : ∀ᵐ s : ℝ ∂volume, pairToPlane (s, 0) ∉ frontier C := by
    rw [ae_iff]
    simpa only [Set.compl_setOf, not_not] using hnull
  filter_upwards [hgood] with s hs
  intro u
  have hid : Tendsto (fun epsilon : ℝ => epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hpair : Tendsto (fun epsilon : ℝ => (s, epsilon * u))
      (𝓝[>] (0 : ℝ)) (𝓝 (s, (0 : ℝ))) := by
    simpa only [zero_mul] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 s)).prodMk_nhds
        (hid.mul_const u)
  have hpath : Tendsto (fun epsilon : ℝ => pairToPlane (s, epsilon * u))
      (𝓝[>] (0 : ℝ)) (𝓝 (pairToPlane (s, 0))) :=
    contDiff_pairToPlane.continuous.continuousAt.tendsto.comp hpair
  by_cases hC : pairToPlane (s, 0) ∈ C
  · have hi : pairToPlane (s, 0) ∈ interior C :=
      (mem_interior_iff_notMem_frontier hC).2 hs
    filter_upwards [hpath.eventually (IsOpen.mem_nhds isOpen_interior hi)] with epsilon he
    exact iff_of_true (interior_subset he) hC
  · have hpc : pairToPlane (s, 0) ∈ Cᶜ := hC
    have hfc : pairToPlane (s, 0) ∉ frontier Cᶜ := by
      simpa only [frontier_compl] using hs
    have hi : pairToPlane (s, 0) ∈ interior Cᶜ :=
      (mem_interior_iff_notMem_frontier hpc).2 hfc
    filter_upwards [hpath.eventually (IsOpen.mem_nhds isOpen_interior hi)] with epsilon he
    exact iff_of_false (fun h => (interior_subset he) h) hC

end
end VPSP.N3PeriodicActualSelectedCellFrontier20260927

#print axioms VPSP.N3PeriodicActualSelectedCellFrontier20260927.finite_periodic_canonicalSource_frontier_trace
#print axioms VPSP.N3PeriodicActualSelectedCellFrontier20260927.finite_periodic_sourceHead_frontier_trace
#print axioms VPSP.N3PeriodicActualSelectedCellFrontier20260927.finite_periodic_disjointifiedSource_frontier_trace
#print axioms VPSP.N3PeriodicActualSelectedCellFrontier20260927.finite_periodic_actual_selectedCell_frontier_trace
#print axioms VPSP.N3PeriodicActualSelectedCellFrontier20260927.volume_periodic_actual_selectedCell_frontier_trace_eq_zero
#print axioms VPSP.N3PeriodicActualSelectedCellFrontier20260927.periodic_actualSelectedCell_normalRay_stable_of_not_frontier
#print axioms VPSP.N3PeriodicActualSelectedCellFrontier20260927.ae_periodic_actualSelectedCell_normalRay_stable
