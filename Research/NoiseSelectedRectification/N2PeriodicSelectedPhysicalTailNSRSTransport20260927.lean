import Research.NoiseSelectedRectification.N2PeriodicSelectedSheetTailGeometry20260927
import Research.NoiseSelectedRectification.P2NSRSPeriodicP1Calibration
import Research.NoiseSelectedRectification.N2ActualSelectedTailPriorMass20260926
import Research.NoiseSelectedRectification.P2NSRSFiniteHeadPosteriorSuppression
import Research.NoiseSelectedRectification.P2NSRSDerivedPosteriorComplement
import Research.NoiseSelectedRectification.P2N3LiteralPosteriorHeadTail20260926

/-! Exact set-restricted transport of the original periodic selected tail
from physical pair volume to the literal Euclidean NSR-S Gaussian prior. -/

namespace VPSP.N2PeriodicSelectedPhysicalTailNSRSTransport20260927

open Set MeasureTheory Filter Topology
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P1PeriodicMixedCodimensionRescaledSheet
open VPSP.P1EnergyGapPosteriorTail VPSP.P1EnergyGapComplement
open VPSP.P2NSRSFiniteHeadPosteriorSuppression
open VPSP.P2NSRSDerivedPosteriorComplement
open VPSP.P2N3LiteralPosteriorHeadTail20260926
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility
open VPSP.N2ActualSelectedTailPriorMass20260926
open VPSP.N2PeriodicSelectedSheetTailGeometry20260927

noncomputable section

/-- The pair-coordinate tail is exactly the preimage of the original
Euclidean canonical selected initial-index tail. -/
theorem periodicSelectedPhysicalTail_eq_preimage_allocatedTail
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (N : ℕ) :
    periodicSelectedPhysicalTail hnonescape hne N =
      pairToPlane ⁻¹' allocatedTail
        (nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne) N := by
  ext z
  simp only [periodicSelectedPhysicalTail, allocatedTail, mem_iUnion, mem_preimage]

/-- Volume-preserving `pairToPlane` transports a set-restricted genuine
NSR-S likelihood density to P1's literal physical pair density. -/
theorem periodic_volumeKernel_setIntegral_pairToPlane
    (region : Set Plane) (hregion : MeasurableSet region) (epsilon : ℝ) :
    (∫ x in region,
      periodicNSRSSkeleton.gaussianWeight x *
        residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂volume) =
      ∫ z in pairToPlane ⁻¹' region,
        periodicPosteriorDensity epsilon z ∂volume := by
  let f : Plane → ℝ := fun x => periodicNSRSSkeleton.gaussianWeight x *
    residualGaussianLikelihood periodicNSRSSkeleton epsilon x
  have hcov := measurePreserving_pairToPlane.integral_comp
    measurableEmbedding_pairToPlane (region.indicator f)
  have hpre : MeasurableSet (pairToPlane ⁻¹' region) :=
    hregion.preimage measurableEmbedding_pairToPlane.measurable
  calc
    (∫ x in region, f x ∂volume) =
        ∫ x : Plane, region.indicator f x ∂volume :=
      (integral_indicator hregion).symm
    _ = ∫ z : ℝ × ℝ, region.indicator f (pairToPlane z) ∂volume := hcov.symm
    _ = ∫ z : ℝ × ℝ,
        (pairToPlane ⁻¹' region).indicator (fun z => f (pairToPlane z)) z ∂volume := by
      apply integral_congr_ae
      filter_upwards with z
      by_cases hz : pairToPlane z ∈ region <;>
        simp [Set.indicator, hz]
    _ = ∫ z in pairToPlane ⁻¹' region, f (pairToPlane z) ∂volume :=
      integral_indicator hpre
    _ = ∫ z in pairToPlane ⁻¹' region,
        periodicPosteriorDensity epsilon z ∂volume := by
      apply setIntegral_congr_fun hpre
      intro z hz
      exact periodicNSRS_volumeKernel_pairToPlane epsilon z

/-- Exact finite-noise restricted Gaussian-prior identity, retaining the
normalizing constant and the *same original selected tail*. -/
theorem periodic_selectedTail_gaussianPrior_likelihood_eq_pairDensity
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (N : ℕ) (epsilon : ℝ) :
    (∫ x in allocatedTail
        (nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne) N,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
          gaussianDensityPrior periodicNSRSSkeleton
            (standardGaussianNormalizingConstant 2)) =
      standardGaussianNormalizingConstant 2 *
        ∫ z in periodicSelectedPhysicalTail hnonescape hne N,
          periodicPosteriorDensity epsilon z ∂volume := by
  let C := allocatedTail
    (nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne) N
  have hC : MeasurableSet C := measurableSet_allocatedTail _
    (measurableSet_nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne) N
  let prior := standardGaussianDensityPriorCompatibility periodicNSRSSkeleton
  have hprior := prior.setIntegral_residualGaussianLikelihood_eq_gaussianWeighted_volume
    C hC epsilon
  change (∫ x in C, residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
      gaussianDensityPrior periodicNSRSSkeleton (standardGaussianNormalizingConstant 2)) = _
  rw [hprior]
  have hconstant : prior.normalizingConstant = standardGaussianNormalizingConstant 2 := rfl
  rw [hconstant]
  calc
    (∫ x in C,
      (standardGaussianNormalizingConstant 2 *
        periodicNSRSSkeleton.gaussianWeight x) *
          residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂volume) =
      ∫ x in C,
      standardGaussianNormalizingConstant 2 *
        (periodicNSRSSkeleton.gaussianWeight x *
          residualGaussianLikelihood periodicNSRSSkeleton epsilon x) ∂volume := by
      apply setIntegral_congr_fun hC
      intro x hx
      ring
    _ = standardGaussianNormalizingConstant 2 *
          ∫ x in C, periodicNSRSSkeleton.gaussianWeight x *
            residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂volume := by
      rw [integral_const_mul]
    _ = standardGaussianNormalizingConstant 2 *
          ∫ z in periodicSelectedPhysicalTail hnonescape hne N,
            periodicPosteriorDensity epsilon z ∂volume := by
      rw [periodic_volumeKernel_setIntegral_pairToPlane C hC epsilon,
        ← periodicSelectedPhysicalTail_eq_preimage_allocatedTail hnonescape hne N]

/-- The original canonical selected tail is negligible at the physical
normal scale for the literal Euclidean NSR-S Gaussian prior. The conclusion
retains the canonical nonescape hypothesis of the geometric input. -/
theorem exists_eventual_periodic_selectedTail_gaussianPrior_div_epsilon_lt
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ x in allocatedTail
          (nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
            periodicNSRSSkeleton_hasCleanStratumCompatibility
            periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne) N,
          residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
            gaussianDensityPrior periodicNSRSSkeleton
              (standardGaussianNormalizingConstant 2)) / epsilon < η := by
  have hconst : 0 < standardGaussianNormalizingConstant 2 :=
    (standardGaussianDensityPriorCompatibility periodicNSRSSkeleton).normalizingConstant_pos
  obtain ⟨N, htail⟩ :=
    exists_eventual_periodic_selectedPhysicalTail_div_epsilon_lt
      hnonescape hne (div_pos hη hconst)
  refine ⟨N, ?_⟩
  filter_upwards [htail] with epsilon hε
  rw [periodic_selectedTail_gaussianPrior_likelihood_eq_pairDensity
    hnonescape hne N epsilon]
  calc
    (standardGaussianNormalizingConstant 2 *
      ∫ z in periodicSelectedPhysicalTail hnonescape hne N,
        periodicPosteriorDensity epsilon z ∂volume) / epsilon =
        standardGaussianNormalizingConstant 2 *
          ((∫ z in periodicSelectedPhysicalTail hnonescape hne N,
            periodicPosteriorDensity epsilon z ∂volume) / epsilon) := by ring
    _ < standardGaussianNormalizingConstant 2 *
          (η / standardGaussianNormalizingConstant 2) :=
      mul_lt_mul_of_pos_left hε hconst
    _ = η := by field_simp

/-- The full Euclidean Gaussian-prior evidence is the same standard
normalizer times the P1 physical pair evidence. -/
theorem periodic_full_gaussianPrior_likelihood_eq_pairEvidence (epsilon : ℝ) :
    (∫ x : Plane, residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
      gaussianDensityPrior periodicNSRSSkeleton
        (standardGaussianNormalizingConstant 2)) =
      standardGaussianNormalizingConstant 2 * periodicEvidence epsilon := by
  let prior := standardGaussianDensityPriorCompatibility periodicNSRSSkeleton
  have hprior := prior.setIntegral_residualGaussianLikelihood_eq_gaussianWeighted_volume
    Set.univ MeasurableSet.univ epsilon
  simp only [setIntegral_univ] at hprior
  rw [hprior]
  change (∫ x : Plane,
    (standardGaussianNormalizingConstant 2 * periodicNSRSSkeleton.gaussianWeight x) *
      residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂volume) = _
  calc
    (∫ x : Plane,
      (standardGaussianNormalizingConstant 2 * periodicNSRSSkeleton.gaussianWeight x) *
        residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂volume) =
      standardGaussianNormalizingConstant 2 *
        ∫ x : Plane, periodicNSRSSkeleton.gaussianWeight x *
          residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂volume := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      ring
    _ = standardGaussianNormalizingConstant 2 * periodicEvidence epsilon := by
      rw [← setIntegral_univ (f := fun x : Plane =>
        periodicNSRSSkeleton.gaussianWeight x *
          residualGaussianLikelihood periodicNSRSSkeleton epsilon x),
        periodic_volumeKernel_setIntegral_pairToPlane Set.univ MeasurableSet.univ epsilon]
      simp [periodicEvidence]

/-- The exact full-evidence transport also transfers P1's proved leading
coefficient to the literal Euclidean NSR-S Gaussian prior. -/
theorem periodic_full_gaussianPrior_evidence_div_epsilon_tendsto :
    Tendsto (fun epsilon : ℝ => epsilon⁻¹ *
      ∫ x : Plane, residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
        gaussianDensityPrior periodicNSRSSkeleton
          (standardGaussianNormalizingConstant 2))
      (𝓝[>] (0 : ℝ))
      (𝓝 (standardGaussianNormalizingConstant 2 *
        ∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume)) := by
  have h := inv_mul_periodicEvidence_tendsto_periodicSheetRescaledLimit.const_mul
    (standardGaussianNormalizingConstant 2)
  convert h using 1
  ext epsilon
  rw [periodic_full_gaussianPrior_likelihood_eq_pairEvidence]
  ring

/-- For this concrete periodic witness, the literal full-evidence-normalized
Gaussian-prior posterior assigns arbitrarily little mass to the entire later
original selected tail, under canonical nonescape. -/
theorem exists_eventual_periodic_selectedTail_fullPosteriorRatio_lt
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ((∫ x in allocatedTail
          (nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
            periodicNSRSSkeleton_hasCleanStratumCompatibility
            periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne) N,
          residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
            gaussianDensityPrior periodicNSRSSkeleton
              (standardGaussianNormalizingConstant 2)) /
        (∫ x : Plane, residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
          gaussianDensityPrior periodicNSRSSkeleton
            (standardGaussianNormalizingConstant 2))) < η := by
  let K : ℝ := standardGaussianNormalizingConstant 2 *
    (2 * Real.exp (-(15 / 8 : ℝ)))
  have hCpos : 0 < standardGaussianNormalizingConstant 2 :=
    (standardGaussianDensityPriorCompatibility periodicNSRSSkeleton).normalizingConstant_pos
  have hKpos : 0 < K := by
    dsimp [K]
    positivity
  obtain ⟨N, htail⟩ :=
    exists_eventual_periodic_selectedTail_gaussianPrior_div_epsilon_lt
      hnonescape hne (mul_pos hη hKpos)
  refine ⟨N, ?_⟩
  filter_upwards [htail, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)]
    with epsilon htailε hepsilon
  have hfloor : K * epsilon ≤
      ∫ x : Plane, residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
        gaussianDensityPrior periodicNSRSSkeleton
          (standardGaussianNormalizingConstant 2) := by
    rw [periodic_full_gaussianPrior_likelihood_eq_pairEvidence]
    have h := mul_le_mul_of_nonneg_left
      (periodicEvidence_lower_linear hepsilon.1 hepsilon.2) hCpos.le
    dsimp [K]
    nlinarith
  have hdenpos : 0 <
      ∫ x : Plane, residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
        gaussianDensityPrior periodicNSRSSkeleton
          (standardGaussianNormalizingConstant 2) :=
    lt_of_lt_of_le (mul_pos hKpos hepsilon.1) hfloor
  apply (div_lt_iff₀ hdenpos).2
  have hnum := (div_lt_iff₀ hepsilon.1).1 htailε
  have hscaled := mul_le_mul_of_nonneg_left hfloor hη.le
  nlinarith

/-- The same result in the repository's literal full-evidence posterior
region-weight API. No surrogate selected-atlas normalizer is used. -/
theorem exists_eventual_periodic_selectedTail_literalPosteriorRegionWeight_lt
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      energyGapPosteriorRegionWeight
        (gaussianDensityPrior periodicNSRSSkeleton
          (standardGaussianNormalizingConstant 2))
        (residualEnergy periodicNSRSSkeleton) epsilon
        (allocatedTail
          (nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
            periodicNSRSSkeleton_hasCleanStratumCompatibility
            periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne) N) < η := by
  obtain ⟨N, hN⟩ :=
    exists_eventual_periodic_selectedTail_fullPosteriorRatio_lt hnonescape hne hη
  refine ⟨N, ?_⟩
  filter_upwards [hN] with epsilon hε
  simpa [energyGapPosteriorRegionWeight, energyGapEvidence,
    energyGapLikelihood, residualEnergy, residualGaussianLikelihood] using hε

/-- The same selected tail has small mass under the literal Euclidean
`withDensity` posterior measure, represented as a finite real mass. -/
theorem exists_eventual_periodic_selectedTail_residualPosteriorMass_lt
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (residualPosteriorMeasure periodicNSRSSkeleton
        (gaussianDensityPrior periodicNSRSSkeleton
          (standardGaussianNormalizingConstant 2)) epsilon
        (allocatedTail
          (nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
            periodicNSRSSkeleton_hasCleanStratumCompatibility
            periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne) N)).toReal < η := by
  letI : IsProbabilityMeasure
      (gaussianDensityPrior periodicNSRSSkeleton
        (standardGaussianNormalizingConstant 2)) :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  obtain ⟨N, hN⟩ :=
    exists_eventual_periodic_selectedTail_literalPosteriorRegionWeight_lt
      hnonescape hne hη
  refine ⟨N, ?_⟩
  filter_upwards [hN, self_mem_nhdsWithin] with epsilon htail hepsilon
  have hS := measurableSet_allocatedTail _
    (measurableSet_nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne) N
  rw [residualPosteriorMeasure_toReal_apply periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    (gaussianDensityPrior periodicNSRSSkeleton
      (standardGaussianNormalizingConstant 2)) _ hS hepsilon]
  simpa [energyGapPosteriorRegionWeight, energyGapEvidence,
    energyGapLikelihood, residualEnergy, residualGaussianLikelihood] using htail

/-- The first `N` cells of the original canonical selected allocation. -/
def periodicSelectedPhysicalHead
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (N : ℕ) : Set Plane :=
  ⋃ n ∈ Finset.range N,
    nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n

theorem measurableSet_periodicSelectedPhysicalHead
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (N : ℕ) :
    MeasurableSet (periodicSelectedPhysicalHead hnonescape hne N) := by
  unfold periodicSelectedPhysicalHead
  exact (Finset.range N).measurableSet_biUnion fun n hn =>
    measurableSet_nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n

/-- A point outside the finite selected head lies in the later selected
tail or in the complement of the original near-level allocation. -/
theorem periodicSelectedPhysicalHead_compl_subset_tail_union_region_compl
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (N : ℕ) :
    (periodicSelectedPhysicalHead hnonescape hne N)ᶜ ⊆
      allocatedTail
        (nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne) N ∪
      (nearLevelCanonicalAllocatedRegion periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne)ᶜ := by
  intro x hx
  by_cases hr : x ∈ nearLevelCanonicalAllocatedRegion periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
  · rcases Set.mem_iUnion.mp hr with ⟨n, hn⟩
    have hN : N ≤ n := by
      by_contra hnot
      have hlt : n < N := Nat.lt_of_not_ge hnot
      apply hx
      exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr
        ⟨Finset.mem_range.mpr hlt, hn⟩⟩
    exact Or.inl (Set.mem_iUnion.mpr ⟨n,
      Set.mem_iUnion.mpr ⟨hN, hn⟩⟩)
  · exact Or.inr hr

/-- Under the original canonical nonescape premise, some finite initial
selected head eventually carries almost all of the literal Euclidean
Gaussian-prior posterior. This does not assert fixed-cell limits. -/
theorem exists_eventual_periodic_selectedHead_residualPosteriorMass_gt
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      1 - η < (residualPosteriorMeasure periodicNSRSSkeleton
        (gaussianDensityPrior periodicNSRSSkeleton
          (standardGaussianNormalizingConstant 2)) epsilon
        (periodicSelectedPhysicalHead hnonescape hne N)).toReal := by
  let prior := gaussianDensityPrior periodicNSRSSkeleton
    (standardGaussianNormalizingConstant 2)
  letI : IsProbabilityMeasure prior :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  obtain ⟨N, htail⟩ :=
    exists_eventual_periodic_selectedTail_residualPosteriorMass_lt
      hnonescape hne (show 0 < η / 2 by positivity)
  have hcomp := (tendsto_residualPosteriorMeasure_complement_toReal_zero
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hne prior
    (standardGaussianDensityPriorCompatibility periodicNSRSSkeleton)
    hnonescape).eventually (Iio_mem_nhds (show (0 : ℝ) < η / 2 by positivity))
  refine ⟨N, ?_⟩
  filter_upwards [htail, hcomp, self_mem_nhdsWithin]
    with epsilon htailε hcompε hepsilon
  let μ := residualPosteriorMeasure periodicNSRSSkeleton prior epsilon
  letI : IsProbabilityMeasure μ :=
    residualPosteriorMeasure_isProbability periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility prior hepsilon
  let H := periodicSelectedPhysicalHead hnonescape hne N
  let T := allocatedTail
    (nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne) N
  let C := (nearLevelCanonicalAllocatedRegion periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne)ᶜ
  have hH : MeasurableSet H := measurableSet_periodicSelectedPhysicalHead hnonescape hne N
  have hsub : Hᶜ ⊆ T ∪ C :=
    periodicSelectedPhysicalHead_compl_subset_tail_union_region_compl hnonescape hne N
  have hle : μ Hᶜ ≤ μ T + μ C :=
    (measure_mono hsub).trans (measure_union_le T C)
  have hreal : (μ Hᶜ).toReal ≤ (μ T).toReal + (μ C).toReal := by
    have := ENNReal.toReal_mono (by finiteness : μ T + μ C ≠ ⊤) hle
    simpa only [ENNReal.toReal_add (measure_ne_top μ T) (measure_ne_top μ C)] using this
  have hmass := probReal_add_probReal_compl (μ := μ) hH
  change (μ H).toReal + (μ Hᶜ).toReal = 1 at hmass
  change (μ T).toReal < η / 2 at htailε
  change (μ C).toReal < η / 2 at hcompε
  change 1 - η < (μ H).toReal
  linarith

/-- One original finite selected head uniformly approximates the complete
literal posterior on every unit bounded-Lipschitz test at small noise. -/
theorem exists_eventual_periodic_selectedHead_uniformBL_error_lt
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∀ test : Plane → ℝ, IsUnitBoundedLipschitz test →
        dist (∫ x, test x ∂residualPosteriorMeasure periodicNSRSSkeleton
          (gaussianDensityPrior periodicNSRSSkeleton
            (standardGaussianNormalizingConstant 2)) epsilon)
          (∑ n ∈ Finset.range N,
            ∫ x in nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
                periodicNSRSSkeleton_hasCleanStratumCompatibility
                periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
              test x ∂residualPosteriorMeasure periodicNSRSSkeleton
                (gaussianDensityPrior periodicNSRSSkeleton
                  (standardGaussianNormalizingConstant 2)) epsilon) < η := by
  let prior := gaussianDensityPrior periodicNSRSSkeleton
    (standardGaussianNormalizingConstant 2)
  letI : IsProbabilityMeasure prior :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  obtain ⟨N, hhead⟩ :=
    exists_eventual_periodic_selectedHead_residualPosteriorMass_gt hnonescape hne hη
  refine ⟨N, ?_⟩
  filter_upwards [hhead, self_mem_nhdsWithin] with epsilon hmass hepsilon
  let μ := residualPosteriorMeasure periodicNSRSSkeleton prior epsilon
  letI : IsProbabilityMeasure μ :=
    residualPosteriorMeasure_isProbability periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility prior hepsilon
  let H := periodicSelectedPhysicalHead hnonescape hne N
  have hH : MeasurableSet H := measurableSet_periodicSelectedPhysicalHead hnonescape hne N
  have hsum := probReal_add_probReal_compl (μ := μ) hH
  change (μ H).toReal + (μ Hᶜ).toReal = 1 at hsum
  have houtside : (μ Hᶜ).toReal < η := by
    change 1 - η < (μ H).toReal at hmass
    linarith
  intro test htest
  have hdist := dist_literalPosterior_head_le_complement_mass
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne prior
    (Finset.range N) test htest hepsilon
  change dist _ _ ≤ (μ Hᶜ).toReal at hdist
  exact lt_of_le_of_lt hdist houtside

end
end VPSP.N2PeriodicSelectedPhysicalTailNSRSTransport20260927

#print axioms VPSP.N2PeriodicSelectedPhysicalTailNSRSTransport20260927.periodicSelectedPhysicalTail_eq_preimage_allocatedTail
#print axioms VPSP.N2PeriodicSelectedPhysicalTailNSRSTransport20260927.periodic_volumeKernel_setIntegral_pairToPlane
#print axioms VPSP.N2PeriodicSelectedPhysicalTailNSRSTransport20260927.periodic_selectedTail_gaussianPrior_likelihood_eq_pairDensity
#print axioms VPSP.N2PeriodicSelectedPhysicalTailNSRSTransport20260927.exists_eventual_periodic_selectedTail_gaussianPrior_div_epsilon_lt
#print axioms VPSP.N2PeriodicSelectedPhysicalTailNSRSTransport20260927.periodic_full_gaussianPrior_likelihood_eq_pairEvidence
#print axioms VPSP.N2PeriodicSelectedPhysicalTailNSRSTransport20260927.periodic_full_gaussianPrior_evidence_div_epsilon_tendsto
#print axioms VPSP.N2PeriodicSelectedPhysicalTailNSRSTransport20260927.exists_eventual_periodic_selectedTail_fullPosteriorRatio_lt
#print axioms VPSP.N2PeriodicSelectedPhysicalTailNSRSTransport20260927.exists_eventual_periodic_selectedTail_literalPosteriorRegionWeight_lt
#print axioms VPSP.N2PeriodicSelectedPhysicalTailNSRSTransport20260927.exists_eventual_periodic_selectedTail_residualPosteriorMass_lt
#print axioms VPSP.N2PeriodicSelectedPhysicalTailNSRSTransport20260927.measurableSet_periodicSelectedPhysicalHead
#print axioms VPSP.N2PeriodicSelectedPhysicalTailNSRSTransport20260927.periodicSelectedPhysicalHead_compl_subset_tail_union_region_compl
#print axioms VPSP.N2PeriodicSelectedPhysicalTailNSRSTransport20260927.exists_eventual_periodic_selectedHead_residualPosteriorMass_gt
#print axioms VPSP.N2PeriodicSelectedPhysicalTailNSRSTransport20260927.exists_eventual_periodic_selectedHead_uniformBL_error_lt
