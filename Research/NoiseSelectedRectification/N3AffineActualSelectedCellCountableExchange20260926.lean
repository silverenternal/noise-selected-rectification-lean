import Research.NoiseSelectedRectification.N3AffineActualSelectedCellGaussianDCT20260926
import Research.NoiseSelectedRectification.N2FiniteHeadCellAssembly20260925
import Research.NoiseSelectedRectification.N2AffineActualSelectedFiniteHeadNoiseTail20260926

/-! Exchange of the actual affine selected-cell small-noise limits with the
countable sum. The zero-section coefficient series is proved summable from
physical disjointness. The *finite-noise* uniform normalized tail is an
explicit input, to be discharged by a separate physical estimate. -/

namespace VPSP.N3AffineActualSelectedCellCountableExchange20260926

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetGaussianPrior20260923
open VPSP.N2AffineSelectedGlobalCoordinateAllocation20260926
open VPSP.N2AffineGlobalPhysicalProductDensity20260926
open VPSP.N3AffineActualSelectedCellGaussianDCT20260926
open VPSP.N2FiniteHeadCellAssembly20260925
open VPSP.N2AffineActualSelectedFiniteHeadNoiseTail20260926
open VPSP.N2AffineActualNormalMarginalScale20260926
open VPSP.N1AffineHorizontalGaussianTransport20260924
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924

noncomputable section

def affineSelectedCellLimitCharge
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) : ℝ :=
  (gaussianPDFReal 0 1 0 *
    ∫ u : ℝ, Real.exp (-(u ^ 2) / 2)) *
    (∫ t in {t : ℝ | (0, t) ∈ affineSelectedGlobalCell hnonescape hne n},
      gaussianPDFReal 0 1 t)

def affineSelectedCellNormalizedMass
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (n : ℕ) (epsilon : ℝ) : ℝ :=
  (∫ z in nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
    residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
      ∂affineSheetStandardGaussianPrior) / epsilon

/-- Real cell integral and product-probability mass are the *same* physical
quantity, including after the exact global-coordinate transport. -/
theorem affineSelectedCellNormalizedMass_eq_productMeasure_toReal_div
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    affineSelectedCellNormalizedMass hnonescape hne n epsilon =
      ((((affineActualNormalLikelihoodFactor epsilon).prod (gaussianReal 0 1))
        (affineSelectedGlobalCell hnonescape hne n)).toReal / epsilon) := by
  let C := nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  let f := residualGaussianLikelihood affineSheetNSRSSkeleton epsilon
  have hC : MeasurableSet C := measurableSet_nearLevelCanonicalAllocatedCell _ _ _ hnonescape hne n
  have hint : IntegrableOn f C affineSheetStandardGaussianPrior := by
    letI : IsProbabilityMeasure affineSheetStandardGaussianPrior :=
      affineSheet_standardGaussianPrior_isProbability
    have h := VPSP.P1EnergyGapPosteriorTail.integrable_energyGapLikelihood
      affineSheetStandardGaussianPrior
      (VPSP.P2NSRSPromotedComplementTail.measurable_residualEnergy
        affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
      (VPSP.P2NSRSPromotedComplementTail.residualEnergy_nonneg
        affineSheetNSRSSkeleton) hepsilon
    rw [← VPSP.P2NSRSPromotedComplementTail.residualGaussianLikelihood_eq_energyGapLikelihood]
      at h
    exact h.integrableOn
  have hnonneg : 0 ≤ᵐ[affineSheetStandardGaussianPrior.restrict C] f :=
    Filter.Eventually.of_forall (fun _ => Real.exp_nonneg _)
  have hreal : ENNReal.ofReal (∫ z in C, f z ∂affineSheetStandardGaussianPrior) =
      ((affineActualNormalLikelihoodFactor epsilon).prod (gaussianReal 0 1))
        (affineSelectedGlobalCell hnonescape hne n) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint hnonneg]
    rw [lintegral_affine_actualSelectedCell_likelihood_eq_product_trace
      hnonescape hne n epsilon,
      affineActualSelectedCellTrace_eq_globalCell]
  have hrealnonneg : 0 ≤ ∫ z in C, f z ∂affineSheetStandardGaussianPrior :=
    integral_nonneg_of_ae hnonneg
  unfold affineSelectedCellNormalizedMass
  rw [← hreal]
  simp only [ENNReal.toReal_ofReal hrealnonneg]
  rfl

/-- Exact real prefix/tail decomposition for disjoint measurable cells of a
finite measure.  The tail remains the *single physical union*, matching the
geometric product-tail theorem. -/
theorem real_tsum_cellMeasure_sub_prefix_eq_laterUnion
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (hμ : μ Set.univ ≠ ∞) (C : ℕ → Set X)
    (hC : ∀ n, MeasurableSet (C n))
    (hdis : Pairwise (Function.onFun Disjoint C)) (N : ℕ) :
    (∑' n, (μ (C n)).toReal) -
      ∑ n ∈ Finset.range N, (μ (C n)).toReal =
      (μ (⋃ n ≥ N, C n)).toReal := by
  let f : ℕ → ℝ := fun n => (μ (C n)).toReal
  have hsumENN : ∑' n, μ (C n) ≠ ∞ := by
    rw [← measure_iUnion hdis hC]
    exact ne_top_of_le_ne_top hμ (measure_mono (subset_univ _))
  have hsum : Summable f := ENNReal.summable_toReal hsumENN
  have hshift : (⋃ n ≥ N, C n) = ⋃ k : ℕ, C (k + N) := by
    ext x
    constructor
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
      rcases Set.mem_iUnion.mp hn with ⟨hnge, hmem⟩
      refine Set.mem_iUnion.mpr ⟨n - N, ?_⟩
      simpa only [Nat.sub_add_cancel hnge] using hmem
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨k, hmem⟩
      exact Set.mem_iUnion.mpr ⟨k + N,
        Set.mem_iUnion.mpr ⟨Nat.le_add_left N k, hmem⟩⟩
  have hdisShift : Pairwise (Function.onFun Disjoint (fun k => C (k + N))) := by
    intro i j hij
    exact hdis (by intro heq; exact hij (Nat.add_right_cancel heq))
  have hmeasure : μ (⋃ n ≥ N, C n) = ∑' k, μ (C (k + N)) := by
    rw [hshift]
    exact measure_iUnion hdisShift (fun k => hC (k + N))
  have hsingle : ∀ k, μ (C (k + N)) ≠ ∞ := by
    intro k
    exact ne_top_of_le_ne_top hμ (measure_mono (subset_univ _))
  rw [hmeasure, ENNReal.tsum_toReal_eq hsingle]
  have hsplit := hsum.sum_add_tsum_nat_add N
  dsimp [f] at hsplit ⊢
  linarith

/-- The zero-normal sections of the actual disjoint selected cells have a
summable Gaussian tangent charge.  This is a genuine geometric summability
result and does not rely on a finite-noise tail assumption. -/
theorem summable_affineSelectedCellLimitCharge
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    Summable (affineSelectedCellLimitCharge hnonescape hne) := by
  let B : ℕ → Set ℝ := fun n =>
    {t : ℝ | (0, t) ∈ affineSelectedGlobalCell hnonescape hne n}
  have hB : ∀ n, MeasurableSet (B n) := by
    intro n
    exact (measurableSet_affineSelectedGlobalCell hnonescape hne n).preimage
      (by fun_prop : Measurable (fun t : ℝ => ((0 : ℝ), t)))
  have hdisj : Pairwise (Function.onFun Disjoint B) := by
    intro n m hnm
    exact ((pairwiseDisjoint_affineSelectedGlobalCell hnonescape hne) hnm).preimage
      (fun t : ℝ => ((0 : ℝ), t))
  have hsum : Summable (fun n : ℕ =>
      ∫ t in B n, gaussianPDFReal 0 1 t) :=
    (hasSum_integral_iUnion hB hdisj
      (integrable_gaussianPDFReal 0 1).integrableOn).summable
  exact Summable.mul_left
    (gaussianPDFReal 0 1 0 * ∫ u : ℝ, Real.exp (-(u ^ 2) / 2)) hsum

/-- A common eventual normalized finite-head tail is exactly the remaining
input needed to exchange the countable actual-cell sum with the proved
cellwise limits.  The target-side tail is derived here from disjoint
zero-section summability; it is not another hypothesis. -/
theorem tendsto_tsum_affineSelectedCellNormalizedMass_of_uniform_tail
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (htail : ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        dist (∑' n, affineSelectedCellNormalizedMass hnonescape hne n epsilon)
          (∑ n ∈ Finset.range N,
            affineSelectedCellNormalizedMass hnonescape hne n epsilon) < δ) :
    Tendsto (fun epsilon : ℝ =>
      ∑' n, affineSelectedCellNormalizedMass hnonescape hne n epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑' n, affineSelectedCellLimitCharge hnonescape hne n)) := by
  let mass := affineSelectedCellNormalizedMass hnonescape hne
  let charge := affineSelectedCellLimitCharge hnonescape hne
  have hcharge : Summable charge :=
    summable_affineSelectedCellLimitCharge hnonescape hne
  have hcell : ∀ n, Tendsto (mass n) (𝓝[>] (0 : ℝ)) (𝓝 (charge n)) := by
    intro n
    exact tendsto_affine_actualSelectedCell_likelihood_div_epsilon_eq_tangentCharge
      hnonescape hne n
  apply tendsto_of_finset_cell_tendsto_of_common_uniform_tail
    mass charge (fun epsilon => ∑' n, mass n epsilon) (∑' n, charge n) hcell
  intro δ hδ
  obtain ⟨N₀, htailN⟩ := htail δ hδ
  have htarget : ∀ᶠ N : ℕ in atTop,
      dist (∑' n, charge n) (∑ n ∈ Finset.range N, charge n) < δ := by
    have ht := hcharge.tendsto_sum_tsum_nat
    have hh := (Metric.tendsto_nhds.mp ht) δ hδ
    filter_upwards [hh] with N hN
    simpa only [dist_comm] using hN
  obtain ⟨N₁, hN₁⟩ := (eventually_atTop.1 htarget)
  let N := max N₀ N₁
  refine ⟨Finset.range N, ?_, ?_⟩
  · exact htailN N (le_max_left _ _)
  · exact hN₁ N (le_max_right _ _)

/-- The proved physical product-tail theorem discharges the sole remaining
finite-noise premise of the countable exchange theorem.  This gives the
actual selected-allocation mass limit; it does not include cemetery mass. -/
theorem tendsto_tsum_affine_actualSelectedCellNormalizedMass
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    Tendsto (fun epsilon : ℝ =>
      ∑' n, affineSelectedCellNormalizedMass hnonescape hne n epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑' n, affineSelectedCellLimitCharge hnonescape hne n)) := by
  let C := affineSelectedGlobalCell hnonescape hne
  have hC : ∀ n, MeasurableSet (C n) :=
    measurableSet_affineSelectedGlobalCell hnonescape hne
  have hdis : Pairwise (Function.onFun Disjoint C) :=
    pairwiseDisjoint_affineSelectedGlobalCell hnonescape hne
  have hμfinite (epsilon : ℝ) :
      ((affineActualNormalLikelihoodFactor epsilon).prod (gaussianReal 0 1))
        Set.univ ≠ ∞ := by
    let μ := (affineActualNormalLikelihoodFactor epsilon).prod (gaussianReal 0 1)
    have hn := normalFactor_measure_le_prior epsilon Set.univ MeasurableSet.univ
    have hle : μ Set.univ ≤ 1 := by
      simpa [μ, ← Set.univ_prod_univ, Measure.prod_prod] using hn
    exact ne_top_of_le_ne_top (by norm_num : (1 : ℝ≥0∞) ≠ ∞) hle
  apply tendsto_tsum_affineSelectedCellNormalizedMass_of_uniform_tail
    hnonescape hne
  intro δ hδ
  obtain ⟨N₀, htail₀⟩ :=
    exists_initial_head_eventually_normalized_product_tail_lt hnonescape hne hδ
  refine ⟨N₀, ?_⟩
  intro N hN
  filter_upwards [htail₀, self_mem_nhdsWithin] with epsilon htail hepsilon
  let μ := (affineActualNormalLikelihoodFactor epsilon).prod (gaussianReal 0 1)
  have hsubset : (⋃ n ≥ N, C n) ⊆ ⋃ n ≥ N₀, C n := by
    intro p hp
    rcases Set.mem_iUnion.mp hp with ⟨n, hn⟩
    rcases Set.mem_iUnion.mp hn with ⟨hnge, hcell⟩
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hN.trans hnge, hcell⟩⟩
  have htailBound : (μ (⋃ n ≥ N, C n)).toReal / epsilon < δ := by
    have hle : (μ (⋃ n ≥ N, C n)).toReal ≤
        (μ (⋃ n ≥ N₀, C n)).toReal :=
      ENNReal.toReal_mono
        (ne_top_of_le_ne_top (hμfinite epsilon)
          (measure_mono (subset_univ _))) (measure_mono hsubset)
    exact (div_le_div_of_nonneg_right hle hepsilon.le).trans_lt
      (by simpa only [μ, C] using htail)
  have hsplit := real_tsum_cellMeasure_sub_prefix_eq_laterUnion
    μ (hμfinite epsilon) C hC hdis N
  have hreal (n : ℕ) : affineSelectedCellNormalizedMass hnonescape hne n epsilon =
      (μ (C n)).toReal / epsilon :=
    affineSelectedCellNormalizedMass_eq_productMeasure_toReal_div
      hnonescape hne n hepsilon
  have hdist : dist (∑' n, affineSelectedCellNormalizedMass hnonescape hne n epsilon)
      (∑ n ∈ Finset.range N,
        affineSelectedCellNormalizedMass hnonescape hne n epsilon) =
      (μ (⋃ n ≥ N, C n)).toReal / epsilon := by
    simp_rw [hreal]
    rw [tsum_div_const, ← Finset.sum_div]
    rw [Real.dist_eq, ← sub_div, hsplit]
    exact abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hepsilon.le)
  rw [hdist]
  exact htailBound

/-- The same selected physical allocation covers every affine zero-fibre
point; its disjoint zero-normal tangent sections therefore reassemble the
entire tangent Gaussian probability, with no proxy fibre allocation. -/
theorem tsum_affineSelectedCellLimitCharge_eq_one
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    (∑' n, affineSelectedCellLimitCharge hnonescape hne n) = 1 := by
  let B : ℕ → Set ℝ := fun n =>
    {t : ℝ | (0, t) ∈ affineSelectedGlobalCell hnonescape hne n}
  have hB : ∀ n, MeasurableSet (B n) := by
    intro n
    exact (measurableSet_affineSelectedGlobalCell hnonescape hne n).preimage
      (by fun_prop : Measurable (fun t : ℝ => ((0 : ℝ), t)))
  have hdisj : Pairwise (Function.onFun Disjoint B) := by
    intro n m hnm
    exact ((pairwiseDisjoint_affineSelectedGlobalCell hnonescape hne) hnm).preimage
      (fun t : ℝ => ((0 : ℝ), t))
  have hcover : (⋃ n, B n) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    have hzero : affineSheetHorizontalParam t ∈ affineSheetNSRSSkeleton.zeroFibre := by
      rw [← range_affineSheetHorizontalParam_eq_zeroFibre]
      exact ⟨t, rfl⟩
    have hphys := zeroFibre_subset_nearLevelCanonicalAllocatedRegion
      affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne hzero
    change affineSheetHorizontalParam t ∈ ⋃ n,
      nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n at hphys
    rcases Set.mem_iUnion.mp hphys with ⟨n, hn⟩
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    change (0, t) ∈ affineSelectedGlobalCell hnonescape hne n
    refine ⟨affineSheetHorizontalParam t, hn, ?_⟩
    rw [affineSheetGlobalProductCoordinate,
      affineSheetHorizontalParam_eq_pairToPlane, planeToPair_pairToPlane]
  have hsum := hasSum_integral_iUnion hB hdisj
    (integrable_gaussianPDFReal 0 1).integrableOn
  have htangent : (∑' n, ∫ t in B n, gaussianPDFReal 0 1 t) = 1 := by
    have h := hsum.tsum_eq
    rw [hcover, setIntegral_univ] at h
    rw [integral_gaussianPDFReal_eq_one (μ := 0) (v := 1) (by norm_num)] at h
    exact h
  have hnormalPDF (u : ℝ) :
      gaussianPDFReal 0 1 u =
        gaussianPDFReal 0 1 0 * Real.exp (-(u ^ 2) / 2) := by
    simp [gaussianPDFReal]
  have hnormal : gaussianPDFReal 0 1 0 *
      (∫ u : ℝ, Real.exp (-(u ^ 2) / 2)) = 1 := by
    rw [← integral_const_mul]
    simp_rw [← hnormalPDF]
    exact integral_gaussianPDFReal_eq_one (μ := 0) (v := 1) (by norm_num)
  have hcharge : ∀ n, affineSelectedCellLimitCharge hnonescape hne n =
      ∫ t in B n, gaussianPDFReal 0 1 t := by
    intro n
    unfold affineSelectedCellLimitCharge
    rw [hnormal]
    simp [B]
  calc
    (∑' n, affineSelectedCellLimitCharge hnonescape hne n) =
        ∑' n, ∫ t in B n, gaussianPDFReal 0 1 t := tsum_congr hcharge
    _ = 1 := htangent

/-- The countable selected affine allocation carries asymptotically one
rank-one unit of likelihood mass against the registered Gaussian prior.
The assertion concerns the sum of selected cells, not the cemetery or any
posterior ratio. -/
theorem tendsto_tsum_affine_actualSelectedCellNormalizedMass_one
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    Tendsto (fun epsilon : ℝ =>
      ∑' n, affineSelectedCellNormalizedMass hnonescape hne n epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  rw [← tsum_affineSelectedCellLimitCharge_eq_one hnonescape hne]
  exact tendsto_tsum_affine_actualSelectedCellNormalizedMass hnonescape hne

end
end VPSP.N3AffineActualSelectedCellCountableExchange20260926

#print axioms VPSP.N3AffineActualSelectedCellCountableExchange20260926.summable_affineSelectedCellLimitCharge
#print axioms VPSP.N3AffineActualSelectedCellCountableExchange20260926.tendsto_tsum_affineSelectedCellNormalizedMass_of_uniform_tail
#print axioms VPSP.N3AffineActualSelectedCellCountableExchange20260926.affineSelectedCellNormalizedMass_eq_productMeasure_toReal_div
#print axioms VPSP.N3AffineActualSelectedCellCountableExchange20260926.real_tsum_cellMeasure_sub_prefix_eq_laterUnion
#print axioms VPSP.N3AffineActualSelectedCellCountableExchange20260926.tendsto_tsum_affine_actualSelectedCellNormalizedMass
#print axioms VPSP.N3AffineActualSelectedCellCountableExchange20260926.tsum_affineSelectedCellLimitCharge_eq_one
#print axioms VPSP.N3AffineActualSelectedCellCountableExchange20260926.tendsto_tsum_affine_actualSelectedCellNormalizedMass_one
