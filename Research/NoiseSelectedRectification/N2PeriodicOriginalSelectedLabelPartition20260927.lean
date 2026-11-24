import Research.NoiseSelectedRectification.N2PeriodicOriginalSelectedIsolatedLabelCharge20260927
import Research.NoiseSelectedRectification.N2PeriodicSharpSheetSelectedBudget20260927
import Research.NoiseSelectedRectification.N2PeriodicFullCanonicalOwnerIncidenceSplit20260927

/-! The label split of the actual periodic canonical allocation is exact.
This keeps the original disjointified physical cells and their indices; it
does not replace them by the explicit Plane atlas. -/

namespace VPSP.N2PeriodicOriginalSelectedLabelPartition20260927

open Set MeasureTheory ProbabilityTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.N2PeriodicOriginalSelectedIsolatedLabelCharge20260927
open VPSP.N2PeriodicSharpSheetSelectedBudget20260927
open VPSP.N2PeriodicFullCanonicalOwnerIncidenceSplit20260927
open VPSP.N2PeriodicSheetCanonicalIncidenceCharge20260927
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2SublevelEvidencePowerLaw
open VPSP.N2PeriodicIsolatedOriginalSourceUniformity20260927

noncomputable section

/-- Sheet-labelled subunion of the same original selected cells. -/
def originalSelectedSheetLabelUnion
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) : Set Plane :=
  ⋃ n : ℕ,
    {z | nearLevelCanonicalAllocationLabel periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n =
        Sum.inl () ∧
      z ∈ nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n}

theorem measurableSet_originalSelectedSheetLabelUnion
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    MeasurableSet (originalSelectedSheetLabelUnion hnonescape hne) := by
  unfold originalSelectedSheetLabelUnion
  apply MeasurableSet.iUnion
  intro n
  by_cases hlabel : nearLevelCanonicalAllocationLabel periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n = Sum.inl ()
  · simpa [hlabel] using
      (measurableSet_nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)
  · simp [hlabel]

/-- At each noise level the promoted selected region is exactly the sheet
and isolated label subunions. No quantitative approximation is involved. -/
theorem originalSelected_region_eq_sheet_union_isolated
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    nearLevelCanonicalAllocatedRegion periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne =
      originalSelectedSheetLabelUnion hnonescape hne ∪
        originalSelectedIsolatedLabelUnion hnonescape hne := by
  ext z
  constructor
  · intro hz
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
    let label := nearLevelCanonicalAllocationLabel periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
    cases hlabel : label with
    | inl u =>
        left
        have hu : u = () := Subsingleton.elim _ _
        subst u
        exact Set.mem_iUnion.mpr ⟨n, ⟨hlabel, hn⟩⟩
    | inr k =>
        right
        exact Set.mem_iUnion.mpr ⟨n,
          Set.mem_iUnion.mpr ⟨k, ⟨hlabel, hn⟩⟩⟩
  · rintro (hz | hz)
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
      exact Set.mem_iUnion.mpr ⟨n, hn.2⟩
    · exact originalSelectedIsolatedLabelUnion_subset_allocatedRegion
        hnonescape hne hz

/-- The disjointification prevents a point from receiving both kinds of
owner labels, even though the corresponding raw source balls may overlap. -/
theorem originalSelected_sheet_disjoint_isolated
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Disjoint (originalSelectedSheetLabelUnion hnonescape hne)
      (originalSelectedIsolatedLabelUnion hnonescape hne) := by
  rw [Set.disjoint_left]
  intro z hzsheet hzisolated
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hzsheet
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hzisolated
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hm
  have hnm : n = m := by
    by_contra hne_nm
    exact Set.disjoint_left.mp
      (pairwiseDisjoint_nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne hne_nm)
      hn.2 hk.2
  subst m
  cases hn.1.symm.trans hk.1

/-- Exact likelihood reassembly on the original disjointified selected cells. -/
theorem originalSelected_likelihood_eq_sheet_add_isolated
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ z in nearLevelCanonicalAllocatedRegion periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
        periodicStandardGaussianPrior) =
    (∫ z in originalSelectedSheetLabelUnion hnonescape hne,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
        periodicStandardGaussianPrior) +
    (∫ z in originalSelectedIsolatedLabelUnion hnonescape hne,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
        periodicStandardGaussianPrior) := by
  letI : IsProbabilityMeasure periodicStandardGaussianPrior :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  have hf : Integrable
      (residualGaussianLikelihood periodicNSRSSkeleton epsilon)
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
  rw [originalSelected_region_eq_sheet_union_isolated hnonescape hne]
  exact setIntegral_union
    (originalSelected_sheet_disjoint_isolated hnonescape hne)
    (measurableSet_originalSelectedIsolatedLabelUnion hnonescape hne)
    hf.integrableOn hf.integrableOn

/-- The actual sheet-labelled part, restricted to the literal sheet tube,
has a one-time Gaussian likelihood budget; this bound is independent of
the number of selected cells and their least reciprocal-grid indices. -/
theorem originalSelected_sheetLabel_in_sheetTube_likelihood_le
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ z in originalSelectedSheetLabelUnion hnonescape hne ∩
        (planeToPair ⁻¹' periodicSheetTube),
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
        periodicStandardGaussianPrior) ≤
      standardGaussianNormalizingConstant 2 *
        (epsilon * periodicSharpSheetGaussianBudget) := by
  letI : IsProbabilityMeasure periodicStandardGaussianPrior :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  have hf : Integrable
      (residualGaussianLikelihood periodicNSRSSkeleton epsilon)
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
  have hmono : (∫ z in originalSelectedSheetLabelUnion hnonescape hne ∩
        (planeToPair ⁻¹' periodicSheetTube),
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
        periodicStandardGaussianPrior) ≤
      ∫ z in planeToPair ⁻¹' periodicSheetTube,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          periodicStandardGaussianPrior := by
    apply setIntegral_mono_set hf.integrableOn
      (Filter.Eventually.of_forall fun z =>
        (residualGaussianLikelihood_nonneg_le_one periodicNSRSSkeleton hepsilon z).1)
      (Filter.Eventually.of_forall fun z hz => hz.2)
  have hregion : MeasurableSet (planeToPair ⁻¹' periodicSheetTube) :=
    measurableSet_periodicSheetTube.preimage continuous_planeToPair.measurable
  have hpre : pairToPlane ⁻¹' (planeToPair ⁻¹' periodicSheetTube) =
      periodicSheetTube := by ext p; simp [planeToPair_pairToPlane]
  rw [periodic_gaussianPrior_setIntegral_eq_pairDensity _ hregion epsilon,
    hpre] at hmono
  have hC : 0 ≤ standardGaussianNormalizingConstant 2 :=
    (standardGaussianNormalizingConstant_pos 2).le
  exact hmono.trans (mul_le_mul_of_nonneg_left
    (periodic_sheetTube_mass_le_sharpGaussianBudget hepsilon) hC)

/-- Finite-noise all-cell estimate for the *original* selected allocation.
The only uncharged term is the sheet-labelled part lying outside the literal
sheet tube; it is retained explicitly rather than identified with `G_q`. -/
theorem originalSelected_likelihood_le_sheet_plus_isolated_plus_offSheet
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ z in nearLevelCanonicalAllocatedRegion periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
        periodicStandardGaussianPrior) ≤
      standardGaussianNormalizingConstant 2 *
        (epsilon * periodicSharpSheetGaussianBudget) +
      (powerShellConstant 2 *
        (16 * ((2 * gaussianPDFReal 0 1 0) *
          (2 * gaussianPDFReal 0 1 0 * Real.exp (1 / 32) *
            ∑' i : ℕ, periodicIsolatedGaussianBudget i))) + 512) *
          epsilon ^ 2 +
      (∫ z in planeToPair ⁻¹' periodicSheetTubeᶜ,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          periodicStandardGaussianPrior) := by
  letI : IsProbabilityMeasure periodicStandardGaussianPrior :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  let S := originalSelectedSheetLabelUnion hnonescape hne
  let T := planeToPair ⁻¹' periodicSheetTube
  let f := residualGaussianLikelihood periodicNSRSSkeleton epsilon
  have hf : Integrable f periodicStandardGaussianPrior := by
    have hmeas : AEStronglyMeasurable f periodicStandardGaussianPrior :=
      (continuous_residualGaussianLikelihood periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility epsilon).aestronglyMeasurable
    refine (integrable_const (1 : ℝ)).mono' hmeas ?_
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (residualGaussianLikelihood_nonneg_le_one
          periodicNSRSSkeleton hepsilon z).1]
      exact (residualGaussianLikelihood_nonneg_le_one
        periodicNSRSSkeleton hepsilon z).2
  have hT : MeasurableSet T :=
    measurableSet_periodicSheetTube.preimage continuous_planeToPair.measurable
  have hsplit : (∫ z in S, f z ∂periodicStandardGaussianPrior) =
      (∫ z in S ∩ T, f z ∂periodicStandardGaussianPrior) +
      (∫ z in S ∩ Tᶜ, f z ∂periodicStandardGaussianPrior) := by
    have hset : S = (S ∩ T) ∪ (S ∩ Tᶜ) := by ext z; simp
    conv_lhs => rw [hset]
    exact setIntegral_union (Set.disjoint_left.mpr (by
      intro z hz₁ hz₂
      exact hz₂.2 hz₁.2))
      ((measurableSet_originalSelectedSheetLabelUnion hnonescape hne).inter hT.compl)
      hf.integrableOn hf.integrableOn
  have htail : (∫ z in S ∩ Tᶜ, f z ∂periodicStandardGaussianPrior) ≤
      ∫ z in Tᶜ, f z ∂periodicStandardGaussianPrior := by
    apply setIntegral_mono_set hf.integrableOn
      (Filter.Eventually.of_forall fun z =>
        (residualGaussianLikelihood_nonneg_le_one periodicNSRSSkeleton hepsilon z).1)
      (Filter.Eventually.of_forall fun z hz => hz.2)
  have hsheet := originalSelected_sheetLabel_in_sheetTube_likelihood_le
    hnonescape hne hepsilon
  have hiso := originalSelectedIsolatedLabelUnion_likelihood_rankTwo
    hnonescape hne hepsilon
  rw [originalSelected_likelihood_eq_sheet_add_isolated hnonescape hne hepsilon]
  change (∫ z in S, f z ∂periodicStandardGaussianPrior) +
      (∫ z in originalSelectedIsolatedLabelUnion hnonescape hne,
        f z ∂periodicStandardGaussianPrior) ≤ _
  rw [hsplit]
  change (∫ z in S ∩ T, f z ∂periodicStandardGaussianPrior) ≤ _ at hsheet
  simpa only [Set.preimage_compl] using (show
    (∫ z in S ∩ T, f z ∂periodicStandardGaussianPrior) +
      (∫ z in S ∩ Tᶜ, f z ∂periodicStandardGaussianPrior) +
      (∫ z in originalSelectedIsolatedLabelUnion hnonescape hne,
        f z ∂periodicStandardGaussianPrior) ≤ _ by
      linarith [hsheet, htail, hiso])

end
end VPSP.N2PeriodicOriginalSelectedLabelPartition20260927

#print axioms VPSP.N2PeriodicOriginalSelectedLabelPartition20260927.originalSelected_region_eq_sheet_union_isolated
#print axioms VPSP.N2PeriodicOriginalSelectedLabelPartition20260927.originalSelected_sheet_disjoint_isolated
#print axioms VPSP.N2PeriodicOriginalSelectedLabelPartition20260927.originalSelected_likelihood_eq_sheet_add_isolated
#print axioms VPSP.N2PeriodicOriginalSelectedLabelPartition20260927.originalSelected_sheetLabel_in_sheetTube_likelihood_le
#print axioms VPSP.N2PeriodicOriginalSelectedLabelPartition20260927.originalSelected_likelihood_le_sheet_plus_isolated_plus_offSheet
