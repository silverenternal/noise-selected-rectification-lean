import Research.NoiseSelectedRectification.N3PeriodicCanonicalSelectedPosteriorComposition20260927
import Research.NoiseSelectedRectification.N3PeriodicTaggedJointSelectedImage20260927
import Research.NoiseSelectedRectification.N2PeriodicFullCanonicalOwnerIncidenceSplit20260927
import Research.NoiseSelectedRectification.N2PeriodicTaggedJointSelectedImageAssembly20260927

/-! The sheet-labelled portion of the original canonical selected allocation
outside the literal sheet tube, and its relation to the tagged chart image. -/

namespace VPSP.N3PeriodicOriginalSelectedOffTubeTaggedBridge20260927

open Set Filter Topology MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P2NSRSPeriodicGenericPosteriorBridge
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1PeriodicMixedCodimensionRescaledSheet
open VPSP.N2PeriodicExplicitRarePosteriorRate20260927
open VPSP.N2PeriodicExplicitFullEvidenceSecondOrder20260927
open VPSP.N2PeriodicOriginalSelectedLabelPartition20260927
open VPSP.N2PeriodicOriginalSelectedIsolatedLabelCharge20260927
open VPSP.N2PeriodicFullCanonicalOwnerIncidenceSplit20260927
open VPSP.N2PeriodicSelectedPhysicalTailNSRSTransport20260927
open VPSP.N2PeriodicTaggedJointSelectedImageAssembly20260927
open VPSP.N2PeriodicExplicitIsolatedCountableImageAssembly20260927
open VPSP.N2PeriodicExplicitIsolatedOriginalAllocationCOVBridge20260927
open VPSP.N2PeriodicSharpSheetSelectedBudget20260927
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.N3PeriodicCanonicalSelectedPosteriorComposition20260927
open VPSP.N3PeriodicTaggedJointSelectedImage20260927
open VPSP.N3PeriodicSelectedComplementLimit20260927

noncomputable section

def originalSelectedSheetOffTube
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) : Set Plane :=
  originalSelectedSheetLabelUnion hnonescape hne ∩
    (planeToPair ⁻¹' periodicSheetTubeᶜ)

theorem measurableSet_originalSelectedSheetOffTube
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    MeasurableSet (originalSelectedSheetOffTube hnonescape hne) :=
  (measurableSet_originalSelectedSheetLabelUnion hnonescape hne).inter
    (measurableSet_periodicSheetTube.compl.preimage continuous_planeToPair.measurable)

def originalSelectedSheetOffTubeLikelihood
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (epsilon : ℝ) : ℝ :=
  ∫ z in originalSelectedSheetOffTube hnonescape hne,
    residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
      periodicStandardGaussianPrior

theorem originalSelectedSheetOffTubeLikelihood_le_global
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    originalSelectedSheetOffTubeLikelihood hnonescape hne epsilon ≤
      ∫ z in planeToPair ⁻¹' periodicSheetTubeᶜ,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          periodicStandardGaussianPrior := by
  letI : IsProbabilityMeasure periodicStandardGaussianPrior :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  have hf : Integrable
      (residualGaussianLikelihood periodicNSRSSkeleton epsilon)
      periodicStandardGaussianPrior := by
    rw [residualGaussianLikelihood_eq_energyGapLikelihood]
    exact VPSP.P1EnergyGapPosteriorTail.integrable_energyGapLikelihood _
      (measurable_residualEnergy periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility)
      (residualEnergy_nonneg periodicNSRSSkeleton) hepsilon
  change (∫ z in originalSelectedSheetOffTube hnonescape hne,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
        periodicStandardGaussianPrior) ≤ _
  apply setIntegral_mono_set hf.integrableOn
    (Filter.Eventually.of_forall fun z => Real.exp_nonneg _)
    (Filter.Eventually.of_forall fun z hz => hz.2)

theorem tendsto_originalSelectedSheetOffTubeLikelihood_div_epsilon_zero
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Tendsto (fun epsilon : ℝ =>
      originalSelectedSheetOffTubeLikelihood hnonescape hne epsilon / epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hnonneg : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ originalSelectedSheetOffTubeLikelihood hnonescape hne epsilon /
        epsilon := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact div_nonneg (integral_nonneg fun _ => Real.exp_nonneg _) hepsilon.le
  have hupper : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      originalSelectedSheetOffTubeLikelihood hnonescape hne epsilon /
        epsilon ≤
      (∫ z in planeToPair ⁻¹' periodicSheetTubeᶜ,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          periodicStandardGaussianPrior) / epsilon := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact div_le_div_of_nonneg_right
      (originalSelectedSheetOffTubeLikelihood_le_global hnonescape hne hepsilon)
      hepsilon.le
  exact squeeze_zero' hnonneg hupper
    periodicPlane_sheetTube_compl_likelihood_div_epsilon_tendsto_zero

def originalSelectedSheetOffTubePosteriorMass
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (epsilon : ℝ) : ℝ :=
  (explicitGaussianPosterior epsilon
    (originalSelectedSheetOffTube hnonescape hne)).toReal

theorem tendsto_originalSelectedSheetOffTubePosteriorMass_zero
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Tendsto (originalSelectedSheetOffTubePosteriorMass hnonescape hne)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let L := standardGaussianNormalizingConstant 2 *
    ∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume
  have hL : L ≠ 0 := ne_of_gt (mul_pos
    (standardGaussianNormalizingConstant_pos 2)
    periodicSheetRescaledLimitDensity_integral_pos)
  have hfull : Tendsto (fun epsilon : ℝ =>
      explicitFullGaussianEvidence epsilon / epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    convert periodic_full_gaussianPrior_evidence_div_epsilon_tendsto using 1
    ext epsilon
    unfold explicitFullGaussianEvidence
    rw [residualGaussianLikelihood_eq_energyGapLikelihood]
    ring
  have hquot :=
    (tendsto_originalSelectedSheetOffTubeLikelihood_div_epsilon_zero
      hnonescape hne).div hfull hL
  have heq : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      originalSelectedSheetOffTubePosteriorMass hnonescape hne epsilon =
        (originalSelectedSheetOffTubeLikelihood hnonescape hne epsilon /
          epsilon) / (explicitFullGaussianEvidence epsilon / epsilon) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    have hratio := explicitGaussianPosterior_eventMass_eq_ratio hepsilon
      (originalSelectedSheetOffTube hnonescape hne)
      (measurableSet_originalSelectedSheetOffTube hnonescape hne)
    change originalSelectedSheetOffTubePosteriorMass hnonescape hne epsilon =
      originalSelectedSheetOffTubeLikelihood hnonescape hne epsilon /
        explicitFullGaussianEvidence epsilon at hratio
    rw [hratio]
    exact (div_div_div_cancel_right₀ (show epsilon ≠ 0 from
      ne_of_gt hepsilon) _ _).symm
  have htarget : Tendsto (originalSelectedSheetOffTubePosteriorMass hnonescape hne)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 / L)) := by
    apply hquot.congr'
    filter_upwards [heq] with epsilon hε
    exact hε.symm
  simpa only [zero_div] using htarget

/-- The 2026-09-27 tagged evidence is exactly the scalar normalizer times the
separately established tagged physical-image mass. This equality preserves
both owner tags and the distinct coordinate densities. -/
theorem taggedJointImageEvidence_eq_normalizer_mul_taggedJointImageMass
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (epsilon : ℝ) :
    VPSP.N3PeriodicTaggedJointSelectedImage20260927.taggedJointImageEvidence
      hnonescape hne epsilon =
      standardGaussianNormalizingConstant 2 *
        taggedJointImageMass hnonescape hne epsilon := by
  unfold VPSP.N3PeriodicTaggedJointSelectedImage20260927.taggedJointImageEvidence
    taggedJointImageMass
  simp only [VPSP.N3PeriodicTaggedJointSelectedImage20260927.taggedCoordinatePosteriorDensity]
  rw [← selectedSheetImage_integral_eq_originalOwner_tsum hnonescape hne epsilon,
    originalIsolatedOwnerPairCell_image_integral_tsum hnonescape hne epsilon]
  rfl

theorem selectedSheetPhysicalUnion_eq_region_inter_tube
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    selectedSheetPhysicalUnion hnonescape hne =
      (pairToPlane ⁻¹' nearLevelCanonicalAllocatedRegion periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne) ∩
          periodicSheetTube := by
  ext p
  constructor
  · intro hp
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hp
    exact ⟨Set.mem_iUnion.mpr ⟨n, hn.1⟩, hn.2⟩
  · rintro ⟨hpA, hpT⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hpA
    exact Set.mem_iUnion.mpr ⟨n, ⟨hn, hpT⟩⟩

/-- The only part of the original selected region absent from the tagged
physical chart union is the sheet-labelled part outside the sheet tube. -/
theorem originalSelected_pairRegion_eq_taggedPhysical_union_offTube
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    (pairToPlane ⁻¹' nearLevelCanonicalAllocatedRegion periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne) =
      (selectedSheetPhysicalUnion hnonescape hne ∪
        originalSelectedIsolatedPairSet hnonescape hne) ∪
        (pairToPlane ⁻¹' originalSelectedSheetOffTube hnonescape hne) := by
  let A := nearLevelCanonicalAllocatedRegion periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
  let S := originalSelectedSheetLabelUnion hnonescape hne
  let I := originalSelectedIsolatedLabelUnion hnonescape hne
  have hA : A = S ∪ I :=
    originalSelected_region_eq_sheet_union_isolated hnonescape hne
  rw [selectedSheetPhysicalUnion_eq_region_inter_tube hnonescape hne]
  ext p
  change (pairToPlane p ∈ A) ↔
    ((pairToPlane p ∈ A ∧ p ∈ periodicSheetTube) ∨
      pairToPlane p ∈ I) ∨
      pairToPlane p ∈ S ∧ planeToPair (pairToPlane p) ∈ periodicSheetTubeᶜ
  rw [hA]
  simp only [planeToPair_pairToPlane]
  constructor
  · intro hp
    by_cases ht : p ∈ periodicSheetTube
    · exact Or.inl (Or.inl ⟨hp, ht⟩)
    · rcases hp with hs | hi
      · exact Or.inr ⟨hs, ht⟩
      · exact Or.inl (Or.inr hi)
  · rintro ((⟨hp, _⟩ | hi) | ⟨hs, _⟩)
    · exact hp
    · exact Or.inr hi
    · exact Or.inl hs

theorem originalSelected_taggedPhysical_disjoint_offTube
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Disjoint (selectedSheetPhysicalUnion hnonescape hne ∪
      originalSelectedIsolatedPairSet hnonescape hne)
      (pairToPlane ⁻¹' originalSelectedSheetOffTube hnonescape hne) := by
  apply Set.disjoint_left.mpr
  intro p hp hoff
  rcases hp with hpS | hpI
  · have ht := selectedSheetPhysicalUnion_subset_tube hnonescape hne hpS
    exact hoff.2 ht
  · exact Set.disjoint_left.mp
      (originalSelected_sheet_disjoint_isolated hnonescape hne)
      hoff.1 hpI

/-- Exact finite-noise identity between the literal original selected-region
likelihood and the two-branch tagged image. The explicit remainder is precisely
the original sheet-labelled mass outside the sheet tube. -/
theorem originalSelected_likelihood_eq_taggedImageEvidence_add_offTube
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (epsilon : ℝ) :
    (∫ z in nearLevelCanonicalAllocatedRegion periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
        periodicStandardGaussianPrior) =
      VPSP.N3PeriodicTaggedJointSelectedImage20260927.taggedJointImageEvidence
        hnonescape hne epsilon +
      originalSelectedSheetOffTubeLikelihood hnonescape hne epsilon := by
  let A := nearLevelCanonicalAllocatedRegion periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
  let U := selectedSheetPhysicalUnion hnonescape hne ∪
    originalSelectedIsolatedPairSet hnonescape hne
  let O := pairToPlane ⁻¹' originalSelectedSheetOffTube hnonescape hne
  let c := standardGaussianNormalizingConstant 2
  have hA : MeasurableSet A := measurableSet_nearLevelCanonicalAllocatedRegion
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
  have hO : MeasurableSet O :=
    (measurableSet_originalSelectedSheetOffTube hnonescape hne).preimage
      measurableEmbedding_pairToPlane.measurable
  have hpair : (∫ p in pairToPlane ⁻¹' A,
      periodicPosteriorDensity epsilon p ∂volume) =
      (∫ p in U, periodicPosteriorDensity epsilon p ∂volume) +
      (∫ p in O, periodicPosteriorDensity epsilon p ∂volume) := by
    rw [originalSelected_pairRegion_eq_taggedPhysical_union_offTube
      hnonescape hne]
    exact setIntegral_union
      (originalSelected_taggedPhysical_disjoint_offTube hnonescape hne)
      hO (integrable_periodicPosteriorDensity epsilon).integrableOn
      (integrable_periodicPosteriorDensity epsilon).integrableOn
  have hregion := periodic_gaussianPrior_setIntegral_eq_pairDensity A hA epsilon
  have hoff := periodic_gaussianPrior_setIntegral_eq_pairDensity
    (originalSelectedSheetOffTube hnonescape hne)
    (measurableSet_originalSelectedSheetOffTube hnonescape hne) epsilon
  have htag := taggedJointImageEvidence_eq_normalizer_mul_taggedJointImageMass
    hnonescape hne epsilon
  have hphys := taggedJointImageMass_eq_originalPhysicalUnion
    hnonescape hne epsilon
  change (∫ z in A, residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
      periodicStandardGaussianPrior) = _
  rw [hregion, hpair, htag, hphys]
  change c * ((∫ p in U, periodicPosteriorDensity epsilon p ∂volume) +
      (∫ p in O, periodicPosteriorDensity epsilon p ∂volume)) =
    c * (∫ p in U, periodicPosteriorDensity epsilon p ∂volume) +
      (∫ z in originalSelectedSheetOffTube hnonescape hne,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          periodicStandardGaussianPrior)
  rw [hoff]
  ring

/-- The tagged chart image has the same leading evidence coefficient as the
entire original Gaussian-prior posterior model. The exact discrepancy is the
selected complement plus the literal original sheet-label off-tube part. -/
theorem tendsto_taggedJointImageEvidence_div_epsilon_fullCoefficient
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Tendsto (fun epsilon : ℝ =>
      VPSP.N3PeriodicTaggedJointSelectedImage20260927.taggedJointImageEvidence
        hnonescape hne epsilon / epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (standardGaussianNormalizingConstant 2 *
        ∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume)) := by
  let μ := periodicStandardGaussianPrior
  let A := nearLevelCanonicalAllocatedRegion periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
  let full : ℝ → ℝ := fun epsilon =>
    (∫ z : Plane, residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂μ) /
      epsilon
  let comp : ℝ → ℝ := periodicSelectedComplementNormalizedMass hnonescape hne
  let off : ℝ → ℝ := fun epsilon =>
    originalSelectedSheetOffTubeLikelihood hnonescape hne epsilon / epsilon
  let tag : ℝ → ℝ := fun epsilon =>
    VPSP.N3PeriodicTaggedJointSelectedImage20260927.taggedJointImageEvidence
      hnonescape hne epsilon / epsilon
  let L := standardGaussianNormalizingConstant 2 *
    ∫ p : ℝ × ℝ, periodicSheetRescaledLimitDensity p ∂volume
  have hfull : Tendsto full (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    convert periodic_full_gaussianPrior_evidence_div_epsilon_tendsto using 1
    ext epsilon
    ring
  have hcomp : Tendsto comp (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_periodicSelectedComplementNormalizedMass_zero hnonescape hne
  have hoff : Tendsto off (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_originalSelectedSheetOffTubeLikelihood_div_epsilon_zero hnonescape hne
  have heq : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      tag epsilon = full epsilon - comp epsilon - off epsilon := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    letI : IsProbabilityMeasure μ :=
      standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
    have hf : Integrable
        (residualGaussianLikelihood periodicNSRSSkeleton epsilon) μ := by
      rw [residualGaussianLikelihood_eq_energyGapLikelihood]
      exact VPSP.P1EnergyGapPosteriorTail.integrable_energyGapLikelihood _
        (measurable_residualEnergy periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility)
        (residualEnergy_nonneg periodicNSRSSkeleton) hepsilon
    have hA : MeasurableSet A := measurableSet_nearLevelCanonicalAllocatedRegion
      periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
    have hsplit := (integral_add_compl hA hf).symm
    change (∫ z : Plane,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂μ) =
      (∫ z in A,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂μ) +
      (∫ z in Aᶜ,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂μ) at hsplit
    have htag := originalSelected_likelihood_eq_taggedImageEvidence_add_offTube
      hnonescape hne epsilon
    change tag epsilon = full epsilon - comp epsilon - off epsilon
    dsimp only [tag, full, comp, off, periodicSelectedComplementNormalizedMass]
    rw [← sub_div, ← sub_div]
    have hraw : (∫ z : Plane,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂μ) -
      (∫ z in Aᶜ,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂μ) -
      originalSelectedSheetOffTubeLikelihood hnonescape hne epsilon =
      VPSP.N3PeriodicTaggedJointSelectedImage20260927.taggedJointImageEvidence
        hnonescape hne epsilon := by
      change (∫ z : Plane,
          residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂μ) =
        (∫ z in A,
          residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂μ) +
        (∫ z in Aᶜ,
          residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂μ) at hsplit
      change (∫ z in A,
          residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂μ) =
        VPSP.N3PeriodicTaggedJointSelectedImage20260927.taggedJointImageEvidence
          hnonescape hne epsilon +
          originalSelectedSheetOffTubeLikelihood hnonescape hne epsilon at htag
      linarith
    exact (congrArg (fun t : ℝ => t / epsilon) hraw).symm
  have hlim : Tendsto tag (𝓝[>] (0 : ℝ)) (𝓝 (L - 0 - 0)) := by
    apply ((hfull.sub hcomp).sub hoff).congr'
    filter_upwards [heq] with epsilon hε
    exact hε.symm
  simpa only [sub_zero] using hlim

end
end VPSP.N3PeriodicOriginalSelectedOffTubeTaggedBridge20260927

#print axioms VPSP.N3PeriodicOriginalSelectedOffTubeTaggedBridge20260927.tendsto_originalSelectedSheetOffTubeLikelihood_div_epsilon_zero
#print axioms VPSP.N3PeriodicOriginalSelectedOffTubeTaggedBridge20260927.tendsto_originalSelectedSheetOffTubePosteriorMass_zero
#print axioms VPSP.N3PeriodicOriginalSelectedOffTubeTaggedBridge20260927.taggedJointImageEvidence_eq_normalizer_mul_taggedJointImageMass
#print axioms VPSP.N3PeriodicOriginalSelectedOffTubeTaggedBridge20260927.originalSelected_likelihood_eq_taggedImageEvidence_add_offTube
#print axioms VPSP.N3PeriodicOriginalSelectedOffTubeTaggedBridge20260927.tendsto_taggedJointImageEvidence_div_epsilon_fullCoefficient
