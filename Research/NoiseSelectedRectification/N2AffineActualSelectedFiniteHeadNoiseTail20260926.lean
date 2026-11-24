import Research.NoiseSelectedRectification.N2AffineActualNormalMarginalScale20260926
import Research.NoiseSelectedRectification.N2AffineSelectedCompactCoreSourceTube20260926

/-! Eventual normalized finite-head tail for the *actual* selected affine
physical allocation, in the common global product frame. -/

namespace VPSP.N2AffineActualSelectedFiniteHeadNoiseTail20260926

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open VPSP.N2AffineActualNormalMarginalScale20260926
open VPSP.N2AffineGlobalPhysicalProductDensity20260926
open VPSP.N2AffineSelectedCompactCoreSourceTube20260926
open VPSP.N2AffineSelectedGlobalCoordinateAllocation20260926
open VPSP.N2CommonFrameFiniteHeadProductTail20260926
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetGaussianPrior20260923
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalComplementSuppression

noncomputable section

private def normalScaleConstant : ℝ :=
  gaussianPDFReal 0 1 0 *
    (∫ a : ℝ, Real.exp (-‖a‖ ^ 2 / 2))

private theorem normalScaleConstant_nonneg : 0 ≤ normalScaleConstant := by
  unfold normalScaleConstant
  exact mul_nonneg (gaussianPDFReal_nonneg 0 1 0)
    (integral_nonneg fun _ => Real.exp_nonneg _)

/-- The probability-valued tangent marginal and the selected finite-head
geometry make the normalized later-cell product mass arbitrarily small for
all sufficiently small positive noise. -/
theorem exists_initial_head_eventually_normalized_product_tail_lt
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (((affineActualNormalLikelihoodFactor epsilon).prod (gaussianReal 0 1))
        (⋃ n ≥ N, affineSelectedGlobalCell hnonescape hne n)).toReal / epsilon < η := by
  let C := normalScaleConstant
  have hC : 0 ≤ C := normalScaleConstant_nonneg
  let θ : ℝ := η / (2 * (C + 1))
  have hθ : 0 < θ := by dsimp [θ]; positivity
  obtain ⟨K, hK, hKtail⟩ :=
    exists_compact_tangentGaussian_tail_le (ENNReal.ofReal_pos.mpr hθ)
  obtain ⟨N, δ, hδ, htube⟩ :=
    exists_initial_affine_selected_head_uniform_normal_tube hnonescape hne K hK
  refine ⟨N, ?_⟩
  have hout := normalFactor_outside_div_noise_tendsto_zero hδ
  have hevent : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (affineActualNormalLikelihoodFactor epsilon
        (Metric.ball (0 : ℝ) δ)ᶜ).toReal / epsilon < η / 2 :=
    (tendsto_order.mp hout).2 (η / 2) (by linarith)
  filter_upwards [self_mem_nhdsWithin, hevent] with epsilon hepsilon houtε
  let μ := affineActualNormalLikelihoodFactor epsilon
  let ν := gaussianReal 0 1
  let S := ⋃ n ≥ N, affineSelectedGlobalCell hnonescape hne n
  have hbound : (μ.prod ν) S ≤
      μ (Metric.ball (0 : ℝ) δ)ᶜ * ν Set.univ + μ Set.univ * ν Kᶜ :=
    measure_later_cells_le_product_tails μ ν
      (affineSelectedGlobalCell hnonescape hne)
      (pairwiseDisjoint_affineSelectedGlobalCell hnonescape hne)
      N (Metric.ball 0 δ) K htube
  have hμtop : μ Set.univ ≤ 1 := by
    simpa [μ] using normalFactor_measure_le_prior epsilon Set.univ MeasurableSet.univ
  have hμout : μ (Metric.ball (0 : ℝ) δ)ᶜ ≤ 1 := by
    exact (measure_mono (subset_univ _)).trans hμtop
  have hνtail : ν Kᶜ ≤ 1 := by
    calc ν Kᶜ ≤ ν Set.univ := measure_mono (subset_univ _)
      _ = 1 := by simp [ν]
  have hνone : ν Set.univ = 1 := by simp [ν]
  have hRtop : μ (Metric.ball (0 : ℝ) δ)ᶜ * ν Set.univ +
      μ Set.univ * ν Kᶜ ≠ ∞ := by
    apply ne_top_of_le_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    calc
      μ (Metric.ball (0 : ℝ) δ)ᶜ * ν Set.univ + μ Set.univ * ν Kᶜ ≤
          (1 : ℝ≥0∞) * 1 + 1 * 1 := by
            gcongr
            simp [hνone]
      _ = 2 := by norm_num
  have hreal := ENNReal.toReal_mono hRtop hbound
  have hreal' : ((μ.prod ν) S).toReal ≤
      (μ (Metric.ball (0 : ℝ) δ)ᶜ).toReal +
        (μ Set.univ).toReal * (ν Kᶜ).toReal := by
    calc
      ((μ.prod ν) S).toReal ≤
          (μ (Metric.ball (0 : ℝ) δ)ᶜ * ν Set.univ +
            μ Set.univ * ν Kᶜ).toReal := hreal
      _ ≤ (μ (Metric.ball (0 : ℝ) δ)ᶜ * ν Set.univ).toReal +
          (μ Set.univ * ν Kᶜ).toReal := ENNReal.toReal_add_le
      _ = (μ (Metric.ball (0 : ℝ) δ)ᶜ).toReal +
          (μ Set.univ).toReal * (ν Kᶜ).toReal := by
        simp [ENNReal.toReal_mul, hνone]
  have htotal : (μ Set.univ).toReal / epsilon ≤ C := by
    have h := normalFactor_total_toReal_le_noiseScale hepsilon
    dsimp [μ, C, normalScaleConstant] at h ⊢
    apply (div_le_iff₀ hepsilon).mpr
    nlinarith [h]
  have htangent : (ν Kᶜ).toReal ≤ θ := by
    have htop : ENNReal.ofReal θ ≠ ∞ := ENNReal.ofReal_ne_top
    exact (ENNReal.toReal_mono htop hKtail).trans_eq
      (ENNReal.toReal_ofReal hθ.le)
  have hnonneg : 0 ≤ (μ Set.univ).toReal / epsilon :=
    div_nonneg ENNReal.toReal_nonneg hepsilon.le
  have hdiv := div_le_div_of_nonneg_right hreal' hepsilon.le
  have hθsmall : C * θ < η / 2 := by
    change C * (η / (2 * (C + 1))) < η / 2
    have hden : 0 < 2 * (C + 1) := by positivity
    rw [← mul_div_assoc, div_lt_iff₀ hden]
    nlinarith
  have hrewrite :
      ((μ (Metric.ball (0 : ℝ) δ)ᶜ).toReal +
          (μ Set.univ).toReal * (ν Kᶜ).toReal) / epsilon =
        (μ (Metric.ball (0 : ℝ) δ)ᶜ).toReal / epsilon +
          ((μ Set.univ).toReal / epsilon) * (ν Kᶜ).toReal := by ring
  rw [hrewrite] at hdiv
  have hmul : ((μ Set.univ).toReal / epsilon) * (ν Kᶜ).toReal ≤ C * θ := by
    calc
      ((μ Set.univ).toReal / epsilon) * (ν Kᶜ).toReal ≤
          C * (ν Kᶜ).toReal :=
        mul_le_mul_of_nonneg_right htotal ENNReal.toReal_nonneg
      _ ≤ C * θ := mul_le_mul_of_nonneg_left htangent hC
  change ((μ.prod ν) S).toReal / epsilon < η
  linarith

/-- The same eventual estimate as a countable sum of the actual selected
cell masses, using disjointness in the common affine coordinate. -/
theorem exists_initial_head_eventually_normalized_cellMass_tsum_lt
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∑' n : {n : ℕ // N ≤ n},
        ((affineActualNormalLikelihoodFactor epsilon).prod (gaussianReal 0 1))
          (affineSelectedGlobalCell hnonescape hne n)).toReal / epsilon < η := by
  obtain ⟨N, hN⟩ := exists_initial_head_eventually_normalized_product_tail_lt
    hnonescape hne hη
  refine ⟨N, ?_⟩
  let C := affineSelectedGlobalCell hnonescape hne
  have hdis : Pairwise (Function.onFun Disjoint (fun n : {n : ℕ // N ≤ n} => C n)) := by
    intro i j hij
    exact pairwiseDisjoint_affineSelectedGlobalCell hnonescape hne
      (by intro h; exact hij (Subtype.ext h))
  have hmeas : ∀ n : {n : ℕ // N ≤ n}, MeasurableSet (C n) := by
    intro n
    exact measurableSet_affineSelectedGlobalCell hnonescape hne n
  have hunion : (⋃ n ≥ N, C n) = ⋃ n : {n : ℕ // N ≤ n}, C n := by
    ext p
    constructor
    · intro hp
      rcases Set.mem_iUnion.mp hp with ⟨n, hn⟩
      rcases Set.mem_iUnion.mp hn with ⟨hnge, hncell⟩
      exact Set.mem_iUnion.mpr ⟨⟨n, hnge⟩, hncell⟩
    · intro hp
      rcases Set.mem_iUnion.mp hp with ⟨n, hncell⟩
      exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨n.property, hncell⟩⟩
  filter_upwards [hN] with epsilon hε
  have hEq := measure_iUnion hdis hmeas
    (μ := (affineActualNormalLikelihoodFactor epsilon).prod (gaussianReal 0 1))
  rw [hunion, hEq] at hε
  exact hε

/-- Literal physical formulation: the sum of the genuine selected-cell
finite-noise likelihood integrals against the registered affine Gaussian
prior has an arbitrarily small eventual epsilon-normalized tail. -/
theorem exists_initial_head_eventually_normalized_physicalCell_likelihood_tail_lt
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∑' n : {n : ℕ // N ≤ n},
        ∫⁻ z in nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
          ENNReal.ofReal (residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z)
            ∂affineSheetStandardGaussianPrior).toReal / epsilon < η := by
  obtain ⟨N, hN⟩ := exists_initial_head_eventually_normalized_cellMass_tsum_lt
    hnonescape hne hη
  refine ⟨N, ?_⟩
  filter_upwards [hN] with epsilon hε
  have hEq : (∑' n : {n : ℕ // N ≤ n},
      ∫⁻ z in nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
        ENNReal.ofReal (residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z)
          ∂affineSheetStandardGaussianPrior) =
      ∑' n : {n : ℕ // N ≤ n},
        ((affineActualNormalLikelihoodFactor epsilon).prod (gaussianReal 0 1))
          (affineSelectedGlobalCell hnonescape hne n) := by
    apply tsum_congr
    intro n
    rw [lintegral_affine_actualSelectedCell_likelihood_eq_product_trace
      hnonescape hne n epsilon]
    rw [affineActualSelectedCellTrace_eq_globalCell]
  rw [hEq]
  exact hε

/-- Explicit small-noise interval form of the actual-cell finite-head tail. -/
theorem exists_initial_head_uniform_smallNoise_physicalCell_likelihood_tail_lt
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon < epsilon0 →
        (∑' n : {n : ℕ // N ≤ n},
          ∫⁻ z in nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
            affineSheetNSRSSkeleton_hasCleanStratumCompatibility
            affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
            ENNReal.ofReal (residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z)
              ∂affineSheetStandardGaussianPrior).toReal / epsilon < η := by
  obtain ⟨N, hN⟩ :=
    exists_initial_head_eventually_normalized_physicalCell_likelihood_tail_lt
      hnonescape hne hη
  obtain ⟨epsilon0, hepsilon0, hball⟩ :=
    Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp hN)
  refine ⟨N, epsilon0, hepsilon0, ?_⟩
  intro epsilon hepsilon hsmall
  have hmem : epsilon ∈ Metric.ball (0 : ℝ) epsilon0 := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hepsilon] using hsmall
  exact hball epsilon hmem hepsilon

end
end VPSP.N2AffineActualSelectedFiniteHeadNoiseTail20260926

#print axioms VPSP.N2AffineActualSelectedFiniteHeadNoiseTail20260926.exists_initial_head_eventually_normalized_product_tail_lt
#print axioms VPSP.N2AffineActualSelectedFiniteHeadNoiseTail20260926.exists_initial_head_eventually_normalized_cellMass_tsum_lt
#print axioms VPSP.N2AffineActualSelectedFiniteHeadNoiseTail20260926.exists_initial_head_eventually_normalized_physicalCell_likelihood_tail_lt
#print axioms VPSP.N2AffineActualSelectedFiniteHeadNoiseTail20260926.exists_initial_head_uniform_smallNoise_physicalCell_likelihood_tail_lt
