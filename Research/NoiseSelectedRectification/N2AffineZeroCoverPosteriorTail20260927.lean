import Research.NoiseSelectedRectification.N2AffineZeroCoverGaussianTail20260927
import Research.NoiseSelectedRectification.N3AffineActualPosteriorPhysicalLaw20260926
import Research.NoiseSelectedRectification.N2CommonFrameFiniteHeadProductTail20260926

/-! The independent zero-cover selected tail is negligible under the genuine
affine posterior; no canonical near-level nonescape is needed. -/

namespace VPSP.N2AffineZeroCoverPosteriorTail20260927

open Set Metric MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open VPSP.N2AffineZeroCoverCanonicalAllocation20260927
open VPSP.N2AffineZeroCoverGaussianTail20260927
open VPSP.N2CommonFrameFiniteHeadProductTail20260926
open VPSP.N1AffineActualPosteriorProductFactorization20260924
open VPSP.N3AffineActualPosteriorPhysicalLaw20260926
open VPSP.N2ActualSelectedTailPriorMass20260926
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetGaussianPrior20260923
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility
open VPSP.G2_2AffineExplicitRawCoordinateBridge20260924

noncomputable section

private theorem measure_prefix_compl_le_product_tails
    (μ ν : Measure ℝ) [SFinite ν] (N : ℕ)
    (V K : Set ℝ)
    (howned : V ×ˢ K ⊆ ⋃ n ∈ Finset.range N, affineZeroCoverCell n) :
    (μ.prod ν) (⋃ n ∈ Finset.range N, affineZeroCoverCell n)ᶜ ≤
      μ Vᶜ * ν Set.univ + μ Set.univ * ν Kᶜ := by
  have havoid : (⋃ n ∈ Finset.range N, affineZeroCoverCell n)ᶜ ⊆
      (V ×ˢ K)ᶜ := Set.compl_subset_compl.mpr howned
  have hsplit : (V ×ˢ K)ᶜ ⊆
      (Vᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Kᶜ) := by
    rintro ⟨a, t⟩ h
    by_cases ha : a ∈ V
    · right
      refine ⟨Set.mem_univ _, ?_⟩
      intro ht
      exact h ⟨ha, ht⟩
    · left
      exact ⟨ha, Set.mem_univ _⟩
  calc
    (μ.prod ν) (⋃ n ∈ Finset.range N, affineZeroCoverCell n)ᶜ ≤
        (μ.prod ν) ((V ×ˢ K)ᶜ) := measure_mono havoid
    _ ≤ (μ.prod ν) ((Vᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Kᶜ)) :=
      measure_mono hsplit
    _ ≤ (μ.prod ν) (Vᶜ ×ˢ Set.univ) +
        (μ.prod ν) (Set.univ ×ˢ Kᶜ) := measure_union_le _ _
    _ = μ Vᶜ * ν Set.univ + μ Set.univ * ν Kᶜ := by
      rw [Measure.prod_prod, Measure.prod_prod]

/-- A finite head of the independent zero-fibre canonical allocation captures
arbitrarily much of the genuine affine posterior for all sufficiently small
positive noise levels. -/
theorem exists_eventual_zeroCover_actualPosterior_tail_lt
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (((affineActualNormalPosteriorFactor epsilon).prod (gaussianReal 0 1))
        (allocatedTail affineZeroCoverCell N)).toReal < eta := by
  have hsmall : 0 < ENNReal.ofReal (eta / 4) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨K, hK, hKmass⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := gaussianReal 0 1))
      (ENNReal.ofReal (eta / 4)) hsmall
  have htan : (gaussianReal 0 1 Kᶜ).toReal ≤ eta / 4 := by
    have hmass : gaussianReal 0 1 Kᶜ ≤ ENNReal.ofReal (eta / 4) := by
      simpa using hKmass (gaussianReal 0 1) rfl
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
    simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ eta / 4)] using h
  obtain ⟨N, δ, hδ, howned⟩ :=
    exists_initial_zeroCoverCell_head_uniform_normal_tube K hK
  have hnormal := tendsto_affineActualNormalPosteriorFactor_tail_toReal_zero δ hδ
  have hset : (Metric.ball (0 : ℝ) δ)ᶜ = {a : ℝ | δ ≤ |a|} := by
    ext a
    simp [Metric.mem_ball, not_lt]
  have hnormal' : Tendsto (fun epsilon : ℝ =>
      (affineActualNormalPosteriorFactor epsilon
        (Metric.ball (0 : ℝ) δ)ᶜ).toReal) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [hset] using hnormal
  have hevent : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (affineActualNormalPosteriorFactor epsilon
        (Metric.ball (0 : ℝ) δ)ᶜ).toReal < eta / 4 :=
    (tendsto_order.mp hnormal').2 (eta / 4) (by linarith)
  refine ⟨N, ?_⟩
  filter_upwards [hevent, self_mem_nhdsWithin] with epsilon hnorm hepsilon
  letI : Fact (0 < epsilon) := ⟨hepsilon⟩
  let μ := affineActualNormalPosteriorFactor epsilon
  let ν := gaussianReal 0 1
  have hbound := measure_later_cells_le_product_tails μ ν
    affineZeroCoverCell pairwiseDisjoint_affineZeroCoverCell
    N (Metric.ball (0 : ℝ) δ) K howned
  have htop : μ (Metric.ball (0 : ℝ) δ)ᶜ * ν Set.univ +
      μ Set.univ * ν Kᶜ ≠ ∞ := by
    have hμ : μ Set.univ = 1 := by simp [μ]
    have hν : ν Set.univ = 1 := by simp [ν]
    have hμtail : μ (Metric.ball (0 : ℝ) δ)ᶜ ≤ 1 := by
      rw [← hμ]
      exact measure_mono (subset_univ _)
    have hνtail : ν Kᶜ ≤ 1 := by
      rw [← hν]
      exact measure_mono (subset_univ _)
    apply ne_top_of_le_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    calc
      μ (Metric.ball (0 : ℝ) δ)ᶜ * ν Set.univ + μ Set.univ * ν Kᶜ ≤
          (1 : ℝ≥0∞) * 1 + 1 * 1 := by gcongr <;> simp [hμ, hν]
      _ = 2 := by norm_num
  have hreal := ENNReal.toReal_mono htop hbound
  have hμone : μ Set.univ = 1 := by simp [μ]
  have hνone : ν Set.univ = 1 := by simp [ν]
  have hle : ((μ.prod ν) (allocatedTail affineZeroCoverCell N)).toReal ≤
      (μ (Metric.ball (0 : ℝ) δ)ᶜ).toReal + (ν Kᶜ).toReal := by
    calc
      _ ≤ (μ (Metric.ball (0 : ℝ) δ)ᶜ * ν Set.univ + μ Set.univ * ν Kᶜ).toReal := hreal
      _ ≤ (μ (Metric.ball (0 : ℝ) δ)ᶜ * ν Set.univ).toReal +
          (μ Set.univ * ν Kᶜ).toReal := ENNReal.toReal_add_le
      _ = _ := by simp [hμone, hνone]
  dsimp [μ, ν] at hle
  linarith

/-- The finite selected prefix itself captures almost all genuine posterior mass. -/
theorem exists_eventual_zeroCover_actualPosterior_prefix_compl_lt
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (((affineActualNormalPosteriorFactor epsilon).prod (gaussianReal 0 1))
        ((⋃ n ∈ Finset.range N, affineZeroCoverCell n)ᶜ)).toReal < eta := by
  have hsmall : 0 < ENNReal.ofReal (eta / 4) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨K, hK, hKmass⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := gaussianReal 0 1))
      (ENNReal.ofReal (eta / 4)) hsmall
  have htan : (gaussianReal 0 1 Kᶜ).toReal ≤ eta / 4 := by
    have hmass : gaussianReal 0 1 Kᶜ ≤ ENNReal.ofReal (eta / 4) := by
      simpa using hKmass (gaussianReal 0 1) rfl
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
    simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ eta / 4)] using h
  obtain ⟨N, δ, hδ, howned⟩ :=
    exists_initial_zeroCoverCell_head_uniform_normal_tube K hK
  have hnormal := tendsto_affineActualNormalPosteriorFactor_tail_toReal_zero δ hδ
  have hset : (Metric.ball (0 : ℝ) δ)ᶜ = {a : ℝ | δ ≤ |a|} := by
    ext a
    simp [Metric.mem_ball, not_lt]
  have hnormal' : Tendsto (fun epsilon : ℝ =>
      (affineActualNormalPosteriorFactor epsilon
        (Metric.ball (0 : ℝ) δ)ᶜ).toReal) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [hset] using hnormal
  have hevent : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (affineActualNormalPosteriorFactor epsilon
        (Metric.ball (0 : ℝ) δ)ᶜ).toReal < eta / 4 :=
    (tendsto_order.mp hnormal').2 (eta / 4) (by linarith)
  refine ⟨N, ?_⟩
  filter_upwards [hevent, self_mem_nhdsWithin] with epsilon hnorm hepsilon
  letI : Fact (0 < epsilon) := ⟨hepsilon⟩
  let μ := affineActualNormalPosteriorFactor epsilon
  let ν := gaussianReal 0 1
  have hbound := measure_prefix_compl_le_product_tails μ ν
    N (Metric.ball (0 : ℝ) δ) K howned
  have htop : μ (Metric.ball (0 : ℝ) δ)ᶜ * ν Set.univ +
      μ Set.univ * ν Kᶜ ≠ ∞ := by
    have hμ : μ Set.univ = 1 := by simp [μ]
    have hν : ν Set.univ = 1 := by simp [ν]
    have hμtail : μ (Metric.ball (0 : ℝ) δ)ᶜ ≤ 1 := by
      rw [← hμ]
      exact measure_mono (subset_univ _)
    have hνtail : ν Kᶜ ≤ 1 := by
      rw [← hν]
      exact measure_mono (subset_univ _)
    apply ne_top_of_le_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    calc
      μ (Metric.ball (0 : ℝ) δ)ᶜ * ν Set.univ + μ Set.univ * ν Kᶜ ≤
          (1 : ℝ≥0∞) * 1 + 1 * 1 := by gcongr <;> simp [hμ, hν]
      _ = 2 := by norm_num
  have hreal := ENNReal.toReal_mono htop hbound
  have hμone : μ Set.univ = 1 := by simp [μ]
  have hνone : ν Set.univ = 1 := by simp [ν]
  have hle : ((μ.prod ν) (⋃ n ∈ Finset.range N, affineZeroCoverCell n)ᶜ).toReal ≤
      (μ (Metric.ball (0 : ℝ) δ)ᶜ).toReal + (ν Kᶜ).toReal := by
    calc
      _ ≤ (μ (Metric.ball (0 : ℝ) δ)ᶜ * ν Set.univ + μ Set.univ * ν Kᶜ).toReal := hreal
      _ ≤ (μ (Metric.ball (0 : ℝ) δ)ᶜ * ν Set.univ).toReal +
          (μ Set.univ * ν Kᶜ).toReal := ENNReal.toReal_add_le
      _ = _ := by simp [hμone, hνone]
  dsimp [μ, ν] at hle
  linarith

/-- The preceding bound is a bound on the genuine ambient affine posterior,
restricted to the original zero-cover allocated tail. -/
theorem exists_eventual_zeroCover_actualAmbientPosterior_tail_lt
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (residualPosteriorMeasure affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon
        (affineSheetGlobalProductCoordinate ⁻¹'
          allocatedTail affineZeroCoverCell N)).toReal < eta := by
  obtain ⟨N, hN⟩ := exists_eventual_zeroCover_actualPosterior_tail_lt heta
  refine ⟨N, ?_⟩
  have hmeas : MeasurableSet (allocatedTail affineZeroCoverCell N) :=
    measurableSet_allocatedTail _ measurableSet_affineZeroCoverCell N
  filter_upwards [hN, self_mem_nhdsWithin] with epsilon hbound hepsilon
  have hmap := map_actualResidualPosterior_eq_normal_prod_tangent hepsilon
  have happ := congrArg (fun μ : Measure (ℝ × ℝ) =>
    μ (allocatedTail affineZeroCoverCell N)) hmap
  rw [Measure.map_apply
    continuous_affineSheetGlobalProductCoordinate.measurable hmeas] at happ
  rw [happ]
  exact hbound

/-- A finite head of the independent canonical zero-cover allocation
approximates the genuine affine posterior integral uniformly over unit-BL
tests. The head is kept as one measurable region in the original ambient
space. -/
theorem exists_eventual_zeroCover_actualPosterior_uniformBL_head
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∀ test : NSRSAmbient 2 → ℝ, IsUnitBoundedLipschitz test →
        dist (∫ z, test z ∂residualPosteriorMeasure affineSheetNSRSSkeleton
          affineSheetStandardGaussianPrior epsilon)
          (∫ z in affineSheetGlobalProductCoordinate ⁻¹'
              (⋃ n ∈ Finset.range N, affineZeroCoverCell n),
            test z ∂residualPosteriorMeasure affineSheetNSRSSkeleton
              affineSheetStandardGaussianPrior epsilon) < eta := by
  obtain ⟨N, hN⟩ := exists_eventual_zeroCover_actualPosterior_prefix_compl_lt heta
  refine ⟨N, ?_⟩
  let P : Set (ℝ × ℝ) := ⋃ n ∈ Finset.range N, affineZeroCoverCell n
  have hP : MeasurableSet P := by
    exact MeasurableSet.biUnion (Finset.countable_toSet (Finset.range N))
      (fun n _ => measurableSet_affineZeroCoverCell n)
  have hPA : MeasurableSet (affineSheetGlobalProductCoordinate ⁻¹' P) :=
    hP.preimage continuous_affineSheetGlobalProductCoordinate.measurable
  filter_upwards [hN, self_mem_nhdsWithin] with epsilon hmass hepsilon
  letI : IsProbabilityMeasure affineSheetStandardGaussianPrior :=
    affineSheet_standardGaussianPrior_isProbability
  letI : IsProbabilityMeasure (residualPosteriorMeasure affineSheetNSRSSkeleton
      affineSheetStandardGaussianPrior epsilon) :=
    residualPosteriorMeasure_isProbability affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetStandardGaussianPrior hepsilon
  have hmap := map_actualResidualPosterior_eq_normal_prod_tangent hepsilon
  have happ := congrArg (fun μ : Measure (ℝ × ℝ) => μ Pᶜ) hmap
  rw [Measure.map_apply continuous_affineSheetGlobalProductCoordinate.measurable
    hP.compl, preimage_compl] at happ
  have hamb : (residualPosteriorMeasure affineSheetNSRSSkeleton
      affineSheetStandardGaussianPrior epsilon
      (affineSheetGlobalProductCoordinate ⁻¹' P)ᶜ).toReal < eta := by
    rw [happ]
    exact hmass
  intro test htest
  have ht : Integrable test (residualPosteriorMeasure affineSheetNSRSSkeleton
      affineSheetStandardGaussianPrior epsilon) :=
    Integrable.of_bound htest.measurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => htest.1 z)
  have hsplit := (integral_add_compl hPA ht).symm
  rw [hsplit, dist_eq_norm]
  have h := norm_setIntegral_le_of_norm_le_const
    (μ := residualPosteriorMeasure affineSheetNSRSSkeleton
      affineSheetStandardGaussianPrior epsilon)
    (s := (affineSheetGlobalProductCoordinate ⁻¹' P)ᶜ)
    (f := test) (C := 1) (measure_lt_top _ _)
    (fun z _ => htest.1 z)
  have hle : ‖∫ z in (affineSheetGlobalProductCoordinate ⁻¹' P)ᶜ,
      test z ∂residualPosteriorMeasure affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon‖ ≤
      (residualPosteriorMeasure affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon
        (affineSheetGlobalProductCoordinate ⁻¹' P)ᶜ).toReal := by
    simpa only [one_mul, Measure.real_def] using h
  simpa [P, add_sub_cancel_left] using lt_of_le_of_lt hle hamb

end
end VPSP.N2AffineZeroCoverPosteriorTail20260927

#print axioms VPSP.N2AffineZeroCoverPosteriorTail20260927.exists_eventual_zeroCover_actualPosterior_tail_lt

#print axioms VPSP.N2AffineZeroCoverPosteriorTail20260927.exists_eventual_zeroCover_actualAmbientPosterior_tail_lt

#print axioms VPSP.N2AffineZeroCoverPosteriorTail20260927.exists_eventual_zeroCover_actualPosterior_prefix_compl_lt

#print axioms VPSP.N2AffineZeroCoverPosteriorTail20260927.exists_eventual_zeroCover_actualPosterior_uniformBL_head
