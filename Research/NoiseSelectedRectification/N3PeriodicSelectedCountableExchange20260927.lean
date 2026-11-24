import Research.NoiseSelectedRectification.N3PeriodicSelectedCoefficientAssembly20260927
import Research.NoiseSelectedRectification.N2FiniteHeadCellAssembly20260925

/-! Finite-noise reassembly for the original periodic canonical selected cells. -/

namespace VPSP.N3PeriodicSelectedCountableExchange20260927

open Set Filter Topology MeasureTheory
open scoped BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P1PeriodicMixedCodimensionRescaledSheet
open VPSP.N2ActualSelectedTailPriorMass20260926
open VPSP.N2PeriodicSelectedPhysicalTailNSRSTransport20260927
open VPSP.N2FiniteHeadCellAssembly20260925
open VPSP.N3PeriodicActualSelectedCellLikelihoodLimit20260927
open VPSP.N3PeriodicSelectedCoefficientAssembly20260927

noncomputable section

def periodicSelectedCellNormalizedMass
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (n : ℕ) (epsilon : ℝ) : ℝ :=
  (∫ x in nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
    residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
      gaussianDensityPrior periodicNSRSSkeleton
        (standardGaussianNormalizingConstant 2)) / epsilon

/-- Exact finite-head error for disjoint physical cells. -/
theorem tsum_cellIntegral_sub_head_eq_tail
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ)
    (hf : Integrable f μ) (C : ℕ → Set X)
    (hC : ∀ n, MeasurableSet (C n))
    (hdis : Pairwise (Function.onFun Disjoint C)) (N : ℕ) :
    (∑' n, ∫ x in C n, f x ∂μ) -
      ∑ n ∈ Finset.range N, ∫ x in C n, f x ∂μ =
      ∫ x in ⋃ n ≥ N, C n, f x ∂μ := by
  let a : ℕ → ℝ := fun n => ∫ x in C n, f x ∂μ
  have hs : Summable a :=
    (hasSum_integral_iUnion hC hdis hf.integrableOn).summable
  have hshift : (⋃ n ≥ N, C n) = ⋃ k : ℕ, C (k + N) := by
    ext x
    constructor
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
      rcases Set.mem_iUnion.mp hn with ⟨hnge, hmem⟩
      exact Set.mem_iUnion.mpr ⟨n - N, by
        simpa only [Nat.sub_add_cancel hnge] using hmem⟩
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨k, hmem⟩
      exact Set.mem_iUnion.mpr ⟨k + N,
        Set.mem_iUnion.mpr ⟨Nat.le_add_left N k, hmem⟩⟩
  have hdisShift : Pairwise (Function.onFun Disjoint (fun k => C (k + N))) := by
    intro i j hij
    exact hdis (by intro heq; exact hij (Nat.add_right_cancel heq))
  have htail : (∫ x in ⋃ n ≥ N, C n, f x ∂μ) = ∑' k, a (k + N) := by
    rw [hshift]
    exact integral_iUnion (fun k => hC (k + N)) hdisShift hf.integrableOn
  dsimp [a] at hs ⊢
  rw [htail]
  linarith [hs.sum_add_tsum_nat_add N]

/-- The finite-noise error is exactly the likelihood of the later cells in
the same canonical allocation, with no assumed cellwise tail budget. -/
theorem periodic_selectedCellTsum_sub_head_eq_tail
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (N : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∑' n, periodicSelectedCellNormalizedMass hnonescape hne n epsilon) -
      ∑ n ∈ Finset.range N,
        periodicSelectedCellNormalizedMass hnonescape hne n epsilon =
      (∫ x in allocatedTail
          (nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
            periodicNSRSSkeleton_hasCleanStratumCompatibility
            periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne) N,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
          gaussianDensityPrior periodicNSRSSkeleton
            (standardGaussianNormalizingConstant 2)) / epsilon := by
  let μ := gaussianDensityPrior periodicNSRSSkeleton
    (standardGaussianNormalizingConstant 2)
  let f := residualGaussianLikelihood periodicNSRSSkeleton epsilon
  let C := nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
  letI : IsProbabilityMeasure μ :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  have hf : Integrable f μ := by
    change Integrable (residualGaussianLikelihood periodicNSRSSkeleton epsilon) μ
    rw [residualGaussianLikelihood_eq_energyGapLikelihood]
    exact VPSP.P1EnergyGapPosteriorTail.integrable_energyGapLikelihood μ
      (measurable_residualEnergy periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility)
      (residualEnergy_nonneg periodicNSRSSkeleton) hepsilon
  have hC : ∀ n, MeasurableSet (C n) :=
    measurableSet_nearLevelCanonicalAllocatedCell _ _ _ hnonescape hne
  have hdis : Pairwise (Function.onFun Disjoint C) :=
    pairwiseDisjoint_nearLevelCanonicalAllocatedCell _ _ _ hnonescape hne
  have hsplit := tsum_cellIntegral_sub_head_eq_tail μ f hf C hC hdis N
  change (∑' n, (∫ x in C n, f x ∂μ) / epsilon) -
      ∑ n ∈ Finset.range N, (∫ x in C n, f x ∂μ) / epsilon =
      (∫ x in ⋃ n ≥ N, C n, f x ∂μ) / epsilon
  rw [tsum_div_const, ← Finset.sum_div, ← sub_div, hsplit]

/-- The original periodic selected likelihood series converges at the
normal scale to its exact same-allocation coefficient series. -/
theorem tendsto_tsum_periodicSelectedCellNormalizedMass
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Tendsto (fun epsilon : ℝ =>
      ∑' n, periodicSelectedCellNormalizedMass hnonescape hne n epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑' n, periodicSelectedPriorLimitCharge hnonescape hne n)) := by
  let mass := periodicSelectedCellNormalizedMass hnonescape hne
  let charge := periodicSelectedPriorLimitCharge hnonescape hne
  have hcharge : Summable charge :=
    (hasSum_periodicSelectedPriorLimitCharge_fullEvidence hnonescape hne).summable
  have hcell : ∀ n, Tendsto (mass n) (𝓝[>] (0 : ℝ)) (𝓝 (charge n)) := by
    intro n
    dsimp only [mass, charge, periodicSelectedCellNormalizedMass,
      periodicSelectedPriorLimitCharge, periodicSelectedPairLimitCharge]
    exact periodic_actualSelectedCell_priorLikelihood_div_epsilon_tendsto
      hnonescape hne n
  apply tendsto_of_finset_cell_tendsto_of_common_uniform_tail
    mass charge (fun epsilon => ∑' n, mass n epsilon) (∑' n, charge n) hcell
  intro δ hδ
  obtain ⟨N₀, htail₀⟩ :=
    exists_eventual_periodic_selectedTail_gaussianPrior_div_epsilon_lt
      hnonescape hne hδ
  have htarget : ∀ᶠ N : ℕ in atTop,
      dist (∑' n, charge n) (∑ n ∈ Finset.range N, charge n) < δ := by
    have ht := hcharge.tendsto_sum_tsum_nat
    have hh := (Metric.tendsto_nhds.mp ht) δ hδ
    filter_upwards [hh] with N hN
    simpa only [dist_comm] using hN
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 htarget
  let N := max N₀ N₁
  refine ⟨Finset.range N, ?_, ?_⟩
  · filter_upwards [htail₀, self_mem_nhdsWithin] with epsilon htail hepsilon
    let μ := gaussianDensityPrior periodicNSRSSkeleton
      (standardGaussianNormalizingConstant 2)
    let f := residualGaussianLikelihood periodicNSRSSkeleton epsilon
    let C := nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
    letI : IsProbabilityMeasure μ :=
      standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
    have hf : Integrable f μ := by
      change Integrable (residualGaussianLikelihood periodicNSRSSkeleton epsilon) μ
      rw [residualGaussianLikelihood_eq_energyGapLikelihood]
      exact VPSP.P1EnergyGapPosteriorTail.integrable_energyGapLikelihood μ
        (measurable_residualEnergy periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility)
        (residualEnergy_nonneg periodicNSRSSkeleton) hepsilon
    have hsubset : allocatedTail C N ⊆ allocatedTail C N₀ :=
      allocatedTail_antitone C (le_max_left N₀ N₁)
    have hmono : (∫ x in allocatedTail C N, f x ∂μ) ≤
        ∫ x in allocatedTail C N₀, f x ∂μ :=
      setIntegral_mono_set hf.integrableOn
        (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)
        (Filter.Eventually.of_forall hsubset)
    have htailN : (∫ x in allocatedTail C N, f x ∂μ) / epsilon < δ :=
      (div_le_div_of_nonneg_right hmono hepsilon.le).trans_lt htail
    have hnonneg : 0 ≤ (∫ x in allocatedTail C N, f x ∂μ) / epsilon :=
      div_nonneg (integral_nonneg fun _ => Real.exp_nonneg _) hepsilon.le
    have hsplit := periodic_selectedCellTsum_sub_head_eq_tail
      hnonescape hne N hepsilon
    change dist (∑' n, mass n epsilon)
      (∑ n ∈ Finset.range N, mass n epsilon) < δ
    rw [Real.dist_eq, hsplit, abs_of_nonneg hnonneg]
    exact htailN
  · exact hN₁ N (le_max_right N₀ N₁)

/-- The finite-noise countable selected allocation has the same leading
coefficient as the complete literal Euclidean Gaussian-prior evidence. -/
theorem tendsto_tsum_periodicSelectedCellNormalizedMass_fullEvidence
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Tendsto (fun epsilon : ℝ =>
      ∑' n, periodicSelectedCellNormalizedMass hnonescape hne n epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (standardGaussianNormalizingConstant 2 *
        ∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume)) := by
  rw [← (hasSum_periodicSelectedPriorLimitCharge_fullEvidence hnonescape hne).tsum_eq]
  exact tendsto_tsum_periodicSelectedCellNormalizedMass hnonescape hne

end
end VPSP.N3PeriodicSelectedCountableExchange20260927

#print axioms VPSP.N3PeriodicSelectedCountableExchange20260927.tsum_cellIntegral_sub_head_eq_tail
#print axioms VPSP.N3PeriodicSelectedCountableExchange20260927.periodic_selectedCellTsum_sub_head_eq_tail
#print axioms VPSP.N3PeriodicSelectedCountableExchange20260927.tendsto_tsum_periodicSelectedCellNormalizedMass
#print axioms VPSP.N3PeriodicSelectedCountableExchange20260927.tendsto_tsum_periodicSelectedCellNormalizedMass_fullEvidence
