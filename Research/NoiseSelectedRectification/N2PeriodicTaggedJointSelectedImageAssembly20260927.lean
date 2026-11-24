import Research.NoiseSelectedRectification.N2PeriodicExplicitIsolatedCountableImageAssembly20260927
import Research.NoiseSelectedRectification.N1PeriodicExplicitNonlinearSheetInverseDensity20260927
import Research.NoiseSelectedRectification.N2PeriodicOriginalSelectedIsolatedPosteriorRate20260927

/-!
The actual selected sheet and isolated-label physical subunions use distinct
explicit nonlinear coordinate charts.  Their images are therefore kept in a
tagged `Sum` space; no untagged image-density addition is asserted.
-/

namespace VPSP.N2PeriodicTaggedJointSelectedImageAssembly20260927

open Set MeasureTheory ProbabilityTheory
open VPSP.N1PeriodicExplicitNonlinearSheetCOV20260927
open VPSP.N1PeriodicExplicitSheetOriginalAllocationCOVBridge20260927
open VPSP.N1PeriodicExplicitNonlinearSheetInverseDensity20260927
open VPSP.N2PeriodicExplicitIsolatedCOV20260927
open VPSP.N2PeriodicExplicitIsolatedOriginalAllocationCOVBridge20260927
open VPSP.N2PeriodicExplicitIsolatedInverseDensity20260927
open VPSP.N2PeriodicExplicitIsolatedCountableImageAssembly20260927
open VPSP.N2PeriodicSharpSheetSelectedBudget20260927
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P2SublevelEvidencePowerLaw
open VPSP.P1TwoVariableTubeJacobian
open VPSP.N2PeriodicOriginalSelectedIsolatedPosteriorRate20260927

noncomputable section

def selectedSheetPhysicalUnion
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) : Set (ℝ × ℝ) :=
  ⋃ n : ℕ, periodicSelectedSheetCell hnonescape hne n

def selectedSheetOpenUnion
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) : Set (ℝ × ℝ) :=
  ⋃ n : ℕ, originalSelectedOpenSheetCell hnonescape hne n

def selectedSheetImage
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) : Set (ℝ × ℝ) :=
  nonlinearSheetChart '' selectedSheetOpenUnion hnonescape hne

def selectedIsolatedImage
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) : Set (ℝ × ℝ) :=
  isolatedCOVChart '' originalSelectedIsolatedPairSet hnonescape hne

def taggedJointImage
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Set ((ℝ × ℝ) ⊕ (ℝ × ℝ)) :=
  (Sum.inl '' selectedSheetImage hnonescape hne) ∪
    (Sum.inr '' selectedIsolatedImage hnonescape hne)

def taggedJointDensity (epsilon : ℝ) : ((ℝ × ℝ) ⊕ (ℝ × ℝ)) → ℝ :=
  Sum.elim (nonlinearSheetCoordinatePosteriorDensity epsilon)
    (isolatedCOVCoordinatePosteriorDensity epsilon)

def taggedJointVolume : Measure ((ℝ × ℝ) ⊕ (ℝ × ℝ)) :=
  Measure.map Sum.inl (volume : Measure (ℝ × ℝ)) +
    Measure.map Sum.inr (volume : Measure (ℝ × ℝ))

theorem taggedJointImage_components_disjoint
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Disjoint (Sum.inl '' selectedSheetImage hnonescape hne)
      (Sum.inr '' selectedIsolatedImage hnonescape hne) := by
  apply Set.disjoint_left.mpr
  intro z hzS hzI
  obtain ⟨s, _, rfl⟩ := hzS
  obtain ⟨i, _, h⟩ := hzI
  cases h

theorem selectedSheetPhysicalUnion_measurable
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    MeasurableSet (selectedSheetPhysicalUnion hnonescape hne) := by
  apply MeasurableSet.iUnion
  intro n
  exact ((measurableSet_nearLevelCanonicalAllocatedCell _ _ _ hnonescape hne n).preimage
    measurableEmbedding_pairToPlane.measurable).inter measurableSet_periodicSheetTube

theorem selectedSheetOpenUnion_measurable
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    MeasurableSet (selectedSheetOpenUnion hnonescape hne) := by
  exact MeasurableSet.iUnion fun n =>
    originalSelectedOpenSheetCell_measurable hnonescape hne n

theorem selectedSheetOpenUnion_subset_source
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    selectedSheetOpenUnion hnonescape hne ⊆ nonlinearSheetSource := by
  intro z hz
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
  exact hn.2

theorem selectedSheetImage_measurable
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    MeasurableSet (selectedSheetImage hnonescape hne) := by
  exact measurable_image_of_fderivWithin
    (selectedSheetOpenUnion_measurable hnonescape hne)
    (fun z _ => (nonlinearSheetChart_hasFDerivAt z).hasFDerivWithinAt)
    (nonlinearSheetChart_injOn.mono
      (selectedSheetOpenUnion_subset_source hnonescape hne))

theorem selectedIsolatedImage_measurable
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    MeasurableSet (selectedIsolatedImage hnonescape hne) := by
  exact measurable_image_of_fderivWithin
    (originalSelectedIsolatedPairSet_measurable hnonescape hne)
    (fun z _ => (isolatedCOVChart_hasFDerivAt z).hasFDerivWithinAt)
    (isolatedCOVChart_injOn.mono
      (originalSelectedIsolatedPairSet_subset_explicit_source hnonescape hne))

theorem taggedJointImage_measurable
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    MeasurableSet (taggedJointImage hnonescape hne) :=
  (MeasurableSet.inl_image (selectedSheetImage_measurable hnonescape hne)).union
    (MeasurableSet.inr_image (selectedIsolatedImage_measurable hnonescape hne))

theorem selectedSheetPhysicalUnion_subset_tube
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    selectedSheetPhysicalUnion hnonescape hne ⊆ periodicSheetTube := by
  intro z hz
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
  exact hn.2

theorem selectedSheet_isolated_physical_disjoint
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Disjoint (selectedSheetPhysicalUnion hnonescape hne)
      (originalSelectedIsolatedPairSet hnonescape hne) := by
  apply Set.disjoint_left.mpr
  intro z hzS hzI
  have hsheet := selectedSheetPhysicalUnion_subset_tube hnonescape hne hzS
  have hiso := originalSelectedIsolatedPairSet_subset_explicit_source
    hnonescape hne hzI
  exact (not_lt_of_ge hsheet.2.2) hiso.1

theorem selectedSheetOpenUnion_ae_eq_physicalUnion
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    selectedSheetOpenUnion hnonescape hne =ᵐ[volume]
      selectedSheetPhysicalUnion hnonescape hne := by
  have hset : selectedSheetOpenUnion hnonescape hne =
      selectedSheetPhysicalUnion hnonescape hne ∩ nonlinearSheetSource := by
    exact originalSelectedOpenSheetCell_union_eq hnonescape hne
  rw [hset]
  convert (ae_eq_refl (selectedSheetPhysicalUnion hnonescape hne)).inter
    nonlinearSheetSource_ae_eq_periodicSheetTube using 1
  exact (Set.inter_eq_left.mpr
    (selectedSheetPhysicalUnion_subset_tube hnonescape hne)).symm

theorem selectedSheetImage_density_integrableOn
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (epsilon : ℝ) :
    IntegrableOn (nonlinearSheetCoordinatePosteriorDensity epsilon)
      (selectedSheetImage hnonescape hne) volume := by
  let C := selectedSheetOpenUnion hnonescape hne
  have hC : MeasurableSet C := selectedSheetOpenUnion_measurable hnonescape hne
  have hsub : C ⊆ nonlinearSheetSource :=
    selectedSheetOpenUnion_subset_source hnonescape hne
  change IntegrableOn (nonlinearSheetCoordinatePosteriorDensity epsilon)
    (nonlinearSheetChart '' C) volume
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_mul
    nonlinearSheetChart (fun z => fderiv ℝ nonlinearSheetChart z)
    C hC
    (fun z _ => (nonlinearSheetChart_hasFDerivAt z).hasFDerivWithinAt)
    (nonlinearSheetChart_injOn.mono hsub)
    (nonlinearSheetCoordinatePosteriorDensity epsilon)]
  exact (integrable_periodicPosteriorDensity epsilon).integrableOn.congr_fun
    (fun z hz => by
      rw [nonlinearSheetChart_abs_det_eq z (hsub hz)]
      exact (nonlinearSheetCoordinatePosterior_pullback epsilon (hsub hz)).symm)
    hC

theorem selectedSheetImage_posterior_integral_eq_physicalUnion
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (epsilon : ℝ) :
    (∫ w in selectedSheetImage hnonescape hne,
      nonlinearSheetCoordinatePosteriorDensity epsilon w) =
      ∫ z in selectedSheetPhysicalUnion hnonescape hne,
        periodicPosteriorDensity epsilon z := by
  have hCOV := nonlinearSheetChart_integralOn_image_eq_explicit
    (selectedSheetOpenUnion hnonescape hne)
    (selectedSheetOpenUnion_measurable hnonescape hne)
    (selectedSheetOpenUnion_subset_source hnonescape hne)
    (nonlinearSheetCoordinatePosteriorDensity epsilon)
  change (∫ w in nonlinearSheetChart '' selectedSheetOpenUnion hnonescape hne,
    nonlinearSheetCoordinatePosteriorDensity epsilon w) = _
  rw [hCOV]
  calc
    (∫ z in selectedSheetOpenUnion hnonescape hne,
      (1 - 2 * z.2) * nonlinearSheetCoordinatePosteriorDensity epsilon
        (nonlinearSheetChart z)) =
      ∫ z in selectedSheetOpenUnion hnonescape hne,
        periodicPosteriorDensity epsilon z := by
      apply setIntegral_congr_fun
        (selectedSheetOpenUnion_measurable hnonescape hne)
      intro z hz
      exact nonlinearSheetCoordinatePosterior_pullback epsilon
        (selectedSheetOpenUnion_subset_source hnonescape hne hz)
    _ = _ := setIntegral_congr_set
      (selectedSheetOpenUnion_ae_eq_physicalUnion hnonescape hne)

theorem selectedSheetImage_integral_eq_originalOwner_tsum
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (epsilon : ℝ) :
    (∫ w in selectedSheetImage hnonescape hne,
      nonlinearSheetCoordinatePosteriorDensity epsilon w) =
      ∑' n : ℕ, ∫ w in nonlinearSheetChart ''
        originalSelectedOpenSheetCell hnonescape hne n,
        nonlinearSheetCoordinatePosteriorDensity epsilon w := by
  have himage : selectedSheetImage hnonescape hne =
      ⋃ n : ℕ, nonlinearSheetChart ''
        originalSelectedOpenSheetCell hnonescape hne n := by
    unfold selectedSheetImage selectedSheetOpenUnion
    exact Set.image_iUnion
  rw [himage]
  exact integral_iUnion
    (fun n => originalSelectedOpenSheetCell_nonlinearImage_measurable hnonescape hne n)
    (originalSelectedOpenSheetCell_nonlinearImages_pairwise_disjoint hnonescape hne)
    (by simpa only [← himage] using
      selectedSheetImage_density_integrableOn hnonescape hne epsilon)

theorem selectedSheetImage_mass_le_sharpBudget
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ w in selectedSheetImage hnonescape hne,
      nonlinearSheetCoordinatePosteriorDensity epsilon w) ≤
      epsilon * periodicSharpSheetGaussianBudget := by
  rw [selectedSheetImage_integral_eq_originalOwner_tsum hnonescape hne epsilon]
  exact originalSelectedSheet_nonlinearImage_tsum_mass_le_sharpBudget
    hnonescape hne hepsilon

/-- The numerical tagged integral is the sum of the two integrals over
disjoint *tagged* coordinate branches, never an untagged common density. -/
def taggedJointImageMass
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (epsilon : ℝ) : ℝ :=
  (∫ w in selectedSheetImage hnonescape hne,
      nonlinearSheetCoordinatePosteriorDensity epsilon w) +
    ∫ w in selectedIsolatedImage hnonescape hne,
      isolatedCOVCoordinatePosteriorDensity epsilon w

theorem taggedJointImageMass_eq_originalPhysicalUnion
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (epsilon : ℝ) :
    taggedJointImageMass hnonescape hne epsilon =
      ∫ z in selectedSheetPhysicalUnion hnonescape hne ∪
          originalSelectedIsolatedPairSet hnonescape hne,
        periodicPosteriorDensity epsilon z := by
  unfold taggedJointImageMass selectedIsolatedImage
  rw [selectedSheetImage_posterior_integral_eq_physicalUnion hnonescape hne epsilon]
  rw [← originalSelectedIsolatedPairSet_posterior_integral_eq_explicitImage
    hnonescape hne epsilon]
  exact (setIntegral_union
    (selectedSheet_isolated_physical_disjoint hnonescape hne)
    (originalSelectedIsolatedPairSet_measurable hnonescape hne)
    (integrable_periodicPosteriorDensity epsilon).integrableOn
    (integrable_periodicPosteriorDensity epsilon).integrableOn).symm

def isolatedTaggedImageBudgetConstant : ℝ :=
  selectedIsolatedLikelihoodConstant / standardGaussianNormalizingConstant 2

theorem taggedJointImageMass_le_sheet_plus_isolated_budget
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    taggedJointImageMass hnonescape hne epsilon ≤
      epsilon * periodicSharpSheetGaussianBudget +
        isolatedTaggedImageBudgetConstant * epsilon ^ 2 := by
  have hS := selectedSheetImage_mass_le_sharpBudget hnonescape hne hepsilon
  have hI := originalSelectedIsolated_explicitImage_likelihood_rankTwo
    hnonescape hne hepsilon
  have hI' :
      (∫ w in selectedIsolatedImage hnonescape hne,
        isolatedCOVCoordinatePosteriorDensity epsilon w) ≤
        isolatedTaggedImageBudgetConstant * epsilon ^ 2 := by
    have hc : 0 < standardGaussianNormalizingConstant 2 :=
      standardGaussianNormalizingConstant_pos 2
    unfold isolatedTaggedImageBudgetConstant
    have hbound : standardGaussianNormalizingConstant 2 *
        (∫ w in selectedIsolatedImage hnonescape hne,
          isolatedCOVCoordinatePosteriorDensity epsilon w) ≤
        selectedIsolatedLikelihoodConstant * epsilon ^ 2 := by
      simpa only [selectedIsolatedImage, selectedIsolatedLikelihoodConstant] using hI
    calc
      (∫ w in selectedIsolatedImage hnonescape hne,
        isolatedCOVCoordinatePosteriorDensity epsilon w) ≤
          (selectedIsolatedLikelihoodConstant * epsilon ^ 2) /
            standardGaussianNormalizingConstant 2 := by
        apply (le_div_iff₀ hc).mpr
        nlinarith
      _ = (selectedIsolatedLikelihoodConstant /
          standardGaussianNormalizingConstant 2) * epsilon ^ 2 := by ring
  unfold taggedJointImageMass
  exact add_le_add hS hI'

end
end VPSP.N2PeriodicTaggedJointSelectedImageAssembly20260927
