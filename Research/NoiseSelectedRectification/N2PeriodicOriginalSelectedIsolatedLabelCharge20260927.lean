import Research.NoiseSelectedRectification.N2PeriodicOriginalIsolatedFullSourceLikelihood20260927

/-! Isolated-labelled cells of the original canonical disjointified
allocation inherit the full original least-grid isolated-source budget. -/

namespace VPSP.N2PeriodicOriginalSelectedIsolatedLabelCharge20260927

open Set MeasureTheory ProbabilityTheory
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.N2PeriodicIsolatedOriginalSourceUniformity20260927
open VPSP.N2PeriodicOriginalIsolatedFullSourceLikelihood20260927
open VPSP.N2PeriodicSheetCanonicalIncidenceCharge20260927
open VPSP.P2SublevelEvidencePowerLaw

noncomputable section

/-- An isolated-labelled canonical index uses exactly the original source
at that isolated root. This source-level statement has no nonescape premise. -/
theorem canonicalSourceOfIsolatedIndex_subset_fullIsolatedSource
    (i : CanonicalSourceIndex periodicNSRSSkeleton) (k : ℤ)
    (hlabel : i.1 = Sum.inr k) :
    canonicalSourceOfIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership i ⊆
      originalIsolatedGridFullSource := by
  cases i with
  | mk alpha x =>
    cases alpha with
    | inl u => cases hlabel
    | inr j =>
      have hjk : j = k := by simpa using hlabel
      subst j
      have hx : x = isolatedRootStratumPoint k := by
        apply Subtype.ext
        exact x.property
      subst x
      intro z hz
      exact Set.mem_iUnion.mpr ⟨k, hz⟩

/-- The isolated-label subunion keeps the **same indices and physical cells**
of the original disjointified near-level canonical allocation. -/
def originalSelectedIsolatedLabelUnion
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) : Set Plane :=
  ⋃ n : ℕ, ⋃ k : ℤ,
    {z | nearLevelCanonicalAllocationLabel periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n =
        Sum.inr k ∧
      z ∈ nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n}

theorem measurableSet_originalSelectedIsolatedLabelUnion
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    MeasurableSet (originalSelectedIsolatedLabelUnion hnonescape hne) := by
  unfold originalSelectedIsolatedLabelUnion
  apply MeasurableSet.iUnion
  intro n
  apply MeasurableSet.iUnion
  intro k
  by_cases hlabel : nearLevelCanonicalAllocationLabel periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n =
        Sum.inr k
  · simpa [hlabel] using
      (measurableSet_nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)
  · simp [hlabel]

theorem originalSelectedIsolatedLabelUnion_subset_allocatedRegion
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    originalSelectedIsolatedLabelUnion hnonescape hne ⊆
      nearLevelCanonicalAllocatedRegion periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne := by
  intro z hz
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hn
  exact Set.mem_iUnion.mpr ⟨n, hk.2⟩

/-- Every isolated-labelled disjointified selected cell lies in its original
least-grid source, hence in the full isolated source union. -/
theorem originalSelectedIsolatedLabelUnion_subset_fullSource
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    originalSelectedIsolatedLabelUnion hnonescape hne ⊆
      originalIsolatedGridFullSource := by
  intro z hz
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hn
  have hsource := nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n hk.2
  exact canonicalSourceOfIsolatedIndex_subset_fullIsolatedSource
    (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)
    k hk.1 hsource

/-- The actual original disjointified isolated-label subunion has one
countable `O(epsilon²)` likelihood budget. It does not include sheet-labelled
cells and does not identify this subunion with all selected cells. -/
theorem originalSelectedIsolatedLabelUnion_likelihood_rankTwo
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ z in originalSelectedIsolatedLabelUnion hnonescape hne,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
        periodicStandardGaussianPrior) ≤
      (powerShellConstant 2 *
        (16 * ((2 * gaussianPDFReal 0 1 0) *
          (2 * gaussianPDFReal 0 1 0 * Real.exp (1 / 32) *
            ∑' i : ℕ, periodicIsolatedGaussianBudget i))) + 512) *
        epsilon ^ 2 := by
  letI : IsProbabilityMeasure periodicStandardGaussianPrior :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  have hf : Integrable (residualGaussianLikelihood periodicNSRSSkeleton epsilon)
      periodicStandardGaussianPrior := by
    have hmeas : AEStronglyMeasurable
        (residualGaussianLikelihood periodicNSRSSkeleton epsilon)
        periodicStandardGaussianPrior :=
      (continuous_residualGaussianLikelihood periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility epsilon).aestronglyMeasurable
    refine (integrable_const (1 : ℝ)).mono' hmeas ?_
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (residualGaussianLikelihood_nonneg_le_one
          periodicNSRSSkeleton hepsilon z).1]
      exact (residualGaussianLikelihood_nonneg_le_one
        periodicNSRSSkeleton hepsilon z).2
  have hmono : (∫ z in originalSelectedIsolatedLabelUnion hnonescape hne,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
        periodicStandardGaussianPrior) ≤
      ∫ z in originalIsolatedGridFullSource,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          periodicStandardGaussianPrior := by
    apply setIntegral_mono_set hf.integrableOn
      (Filter.Eventually.of_forall fun z =>
        (residualGaussianLikelihood_nonneg_le_one periodicNSRSSkeleton hepsilon z).1)
      (Filter.Eventually.of_forall
        (originalSelectedIsolatedLabelUnion_subset_fullSource hnonescape hne))
  exact hmono.trans (originalIsolatedGridFullSource_likelihood_rankTwo hepsilon)

#print axioms canonicalSourceOfIsolatedIndex_subset_fullIsolatedSource
#print axioms originalSelectedIsolatedLabelUnion_subset_fullSource
#print axioms originalSelectedIsolatedLabelUnion_subset_allocatedRegion
#print axioms originalSelectedIsolatedLabelUnion_likelihood_rankTwo

end
end VPSP.N2PeriodicOriginalSelectedIsolatedLabelCharge20260927
