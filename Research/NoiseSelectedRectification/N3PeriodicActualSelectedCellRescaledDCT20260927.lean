import Research.NoiseSelectedRectification.N3PeriodicActualSelectedCellFrontier20260927
import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionRescaledSheet

/-! Dominated convergence for the actual periodic selected-cell indicator
in physical rescaled sheet coordinates. -/

namespace VPSP.N3PeriodicActualSelectedCellRescaledDCT20260927

open Set Filter Topology MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.N3PeriodicActualSelectedCellFrontier20260927
open VPSP.P1PeriodicMixedCodimensionRescaledSheet

noncomputable section

def periodicActualSelectedRescaledIntegrand
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (n : ℕ) (epsilon : ℝ) (p : ℝ × ℝ) : ℝ :=
  {p : ℝ × ℝ | pairToPlane (p.1, epsilon * p.2) ∈
    nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n}.indicator
    (periodicSheetRescaledDensity epsilon) p

def periodicActualSelectedZeroTraceIntegrand
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  {p : ℝ × ℝ | pairToPlane (p.1, 0) ∈
    nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n}.indicator
    periodicSheetRescaledLimitDensity p

/-- The actual selected-cell moving physical indicator obeys DCT under
P1's integrable sheet majorant. This is the rescaled sheet contribution. -/
theorem tendsto_integral_periodic_actualSelected_rescaled
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    Tendsto (fun epsilon : ℝ => ∫ p : ℝ × ℝ,
      periodicActualSelectedRescaledIntegrand hnonescape hne n epsilon p ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ,
        periodicActualSelectedZeroTraceIntegrand hnonescape hne n p ∂volume)) := by
  let C := nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  let F := periodicActualSelectedRescaledIntegrand hnonescape hne n
  let L := periodicActualSelectedZeroTraceIntegrand hnonescape hne n
  have hC : MeasurableSet C :=
    measurableSet_nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  have hset (epsilon : ℝ) :
      MeasurableSet {p : ℝ × ℝ | pairToPlane (p.1, epsilon * p.2) ∈ C} := by
    have hmap : Measurable (fun p : ℝ × ℝ => pairToPlane (p.1, epsilon * p.2)) := by
      exact contDiff_pairToPlane.continuous.measurable.comp
        (measurable_fst.prodMk (measurable_const.mul measurable_snd))
    exact hC.preimage hmap
  have hmeas : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (F epsilon) volume := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact (integrable_periodicSheetRescaledDensity hepsilon).indicator
      (hset epsilon) |>.aestronglyMeasurable
  have hdom : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᵐ p : ℝ × ℝ ∂volume, ‖F epsilon p‖ ≤ periodicSheetRescaledMajorant p := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact ae_of_all volume fun p => by
      by_cases hp : pairToPlane (p.1, epsilon * p.2) ∈ C
      · change ‖({q : ℝ × ℝ | pairToPlane (q.1, epsilon * q.2) ∈ C}.indicator
          (periodicSheetRescaledDensity epsilon) p)‖ ≤ _
        rw [Set.indicator_of_mem (show p ∈
          {q : ℝ × ℝ | pairToPlane (q.1, epsilon * q.2) ∈ C} from hp),
          Real.norm_of_nonneg (periodicSheetRescaledDensity_le_majorant hepsilon p).1]
        exact (periodicSheetRescaledDensity_le_majorant hepsilon p).2
      · rw [show F epsilon p = 0 by
          change ({q : ℝ × ℝ | pairToPlane (q.1, epsilon * q.2) ∈ C}.indicator
            (periodicSheetRescaledDensity epsilon) p) = 0
          exact (Set.indicator_of_notMem (show p ∉
            {q : ℝ × ℝ | pairToPlane (q.1, epsilon * q.2) ∈ C} from hp)
            (periodicSheetRescaledDensity epsilon))]
        simp only [norm_zero]
        unfold periodicSheetRescaledMajorant
        positivity
  have hfront : ∀ᵐ s : ℝ ∂volume, pairToPlane (s, 0) ∉ frontier C := by
    rw [ae_iff]
    simpa only [Set.compl_setOf, not_not] using
      volume_periodic_actual_selectedCell_frontier_trace_eq_zero hnonescape hne n
  have hfrontProd : ∀ᵐ p : ℝ × ℝ ∂volume,
      pairToPlane (p.1, 0) ∉ frontier C := by
    rw [Measure.volume_eq_prod]
    have hm : MeasurableSet {p : ℝ × ℝ | pairToPlane (p.1, 0) ∉ frontier C} := by
      have hmap : Measurable (fun p : ℝ × ℝ => pairToPlane (p.1, 0)) :=
        contDiff_pairToPlane.continuous.measurable.comp
          (measurable_fst.prodMk measurable_const)
      exact isClosed_frontier.isOpen_compl.measurableSet.preimage hmap
    apply (Measure.ae_prod_iff_ae_ae hm).2
    filter_upwards [hfront] with s hs
    exact Filter.Eventually.of_forall (fun u => hs)
  have hgoodProd : ∀ᵐ p : ℝ × ℝ ∂volume,
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        (pairToPlane (p.1, epsilon * p.2) ∈ C ↔
          pairToPlane (p.1, 0) ∈ C) := by
    filter_upwards [hfrontProd] with p hp
    exact periodic_actualSelectedCell_normalRay_stable_of_not_frontier
      hnonescape hne n p.1 p.2 hp
  have hlim : ∀ᵐ p : ℝ × ℝ ∂volume,
      Tendsto (fun epsilon : ℝ => F epsilon p)
        (𝓝[>] (0 : ℝ)) (𝓝 (L p)) := by
    filter_upwards [hgoodProd] with p hp
    by_cases h0 : pairToPlane (p.1, 0) ∈ C
    · have hevent : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
          pairToPlane (p.1, epsilon * p.2) ∈ C := by
        filter_upwards [hp] with epsilon he
        exact he.mpr h0
      have ht := periodicSheetRescaledDensity_tendsto p
      have hL : L p = periodicSheetRescaledLimitDensity p := by
        change ({q : ℝ × ℝ | pairToPlane (q.1, 0) ∈ C}.indicator
          periodicSheetRescaledLimitDensity p) = _
        exact (Set.indicator_of_mem (show p ∈
          {q : ℝ × ℝ | pairToPlane (q.1, 0) ∈ C} from h0)
          periodicSheetRescaledLimitDensity)
      rw [hL]
      apply Tendsto.congr' ?_ ht
      filter_upwards [hevent] with epsilon he
      change periodicSheetRescaledDensity epsilon p =
        ({q : ℝ × ℝ | pairToPlane (q.1, epsilon * q.2) ∈ C}.indicator
          (periodicSheetRescaledDensity epsilon) p)
      exact ((Set.indicator_of_mem (show p ∈
        {q : ℝ × ℝ | pairToPlane (q.1, epsilon * q.2) ∈ C} from he)
        (periodicSheetRescaledDensity epsilon))).symm
    · have hevent : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
          pairToPlane (p.1, epsilon * p.2) ∉ C := by
        filter_upwards [hp] with epsilon he
        exact fun hh => h0 (he.mp hh)
      have hL : L p = 0 := by
        change ({q : ℝ × ℝ | pairToPlane (q.1, 0) ∈ C}.indicator
          periodicSheetRescaledLimitDensity p) = 0
        exact (Set.indicator_of_notMem (show p ∉
          {q : ℝ × ℝ | pairToPlane (q.1, 0) ∈ C} from h0)
          periodicSheetRescaledLimitDensity)
      rw [hL]
      apply Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [hevent] with epsilon he
      change (0 : ℝ) =
        ({q : ℝ × ℝ | pairToPlane (q.1, epsilon * q.2) ∈ C}.indicator
          (periodicSheetRescaledDensity epsilon) p)
      exact ((Set.indicator_of_notMem (show p ∉
        {q : ℝ × ℝ | pairToPlane (q.1, epsilon * q.2) ∈ C} from he)
        (periodicSheetRescaledDensity epsilon))).symm
  exact tendsto_integral_filter_of_dominated_convergence periodicSheetRescaledMajorant
    hmeas hdom integrable_periodicSheetRescaledMajorant hlim

end
end VPSP.N3PeriodicActualSelectedCellRescaledDCT20260927

#print axioms VPSP.N3PeriodicActualSelectedCellRescaledDCT20260927.tendsto_integral_periodic_actualSelected_rescaled
