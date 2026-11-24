import Research.NoiseSelectedRectification.N2PeriodicExplicitIsolatedOriginalAllocationCOVBridge20260927
import Research.NoiseSelectedRectification.N2PeriodicSelectedPhysicalTailNSRSTransport20260927

/-! Explicit inverse and posterior-density transport for the actual
disjointified isolated-label allocation in the nonlinear upper-strip chart. -/

namespace VPSP.N2PeriodicExplicitIsolatedInverseDensity20260927

open Set MeasureTheory ProbabilityTheory
open VPSP.N2PeriodicExplicitIsolatedCOV20260927
open VPSP.N2PeriodicExplicitIsolatedOriginalAllocationCOVBridge20260927
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.N2PeriodicSelectedPhysicalTailNSRSTransport20260927
open VPSP.N2PeriodicOriginalSelectedIsolatedLabelCharge20260927
open VPSP.N2PeriodicSheetCanonicalIncidenceCharge20260927
open VPSP.P2SublevelEvidencePowerLaw
open VPSP.P1TwoVariableTubeJacobian

noncomputable section

def isolatedCOVImage : Set (ℝ × ℝ) :=
  Set.univ ×ˢ Set.Ioo (-(1 / 4 : ℝ)) (3 / 4)

def isolatedCOVInverse (w : ℝ × ℝ) : ℝ × ℝ :=
  (w.1, (1 + Real.sqrt (1 + 4 * w.2)) / 2)

theorem isolatedCOVInverse_mem_source
    {w : ℝ × ℝ} (hw : w ∈ isolatedCOVImage) :
    isolatedCOVInverse w ∈ isolatedCOVSource := by
  have hq : -(1 / 4 : ℝ) < w.2 ∧ w.2 < 3 / 4 := hw.2
  have hrad : 0 < 1 + 4 * w.2 := by linarith
  have hrootpos : 0 < Real.sqrt (1 + 4 * w.2) := Real.sqrt_pos.2 hrad
  have hrootsq : (Real.sqrt (1 + 4 * w.2)) ^ 2 = 1 + 4 * w.2 :=
    Real.sq_sqrt hrad.le
  have hrootlt : Real.sqrt (1 + 4 * w.2) < 2 := by nlinarith
  exact ⟨by dsimp [isolatedCOVInverse]; linarith,
    by dsimp [isolatedCOVInverse]; linarith⟩

theorem isolatedCOVChart_leftInverse_on_image
    {w : ℝ × ℝ} (hw : w ∈ isolatedCOVImage) :
    isolatedCOVChart (isolatedCOVInverse w) = w := by
  have hq : -(1 / 4 : ℝ) < w.2 := hw.2.1
  have hrad : 0 ≤ 1 + 4 * w.2 := by linarith
  have hrootsq : (Real.sqrt (1 + 4 * w.2)) ^ 2 = 1 + 4 * w.2 :=
    Real.sq_sqrt hrad
  apply Prod.ext
  · rfl
  · dsimp [isolatedCOVChart, isolatedCOVInverse]
    nlinarith

theorem isolatedCOVChart_mem_image
    {z : ℝ × ℝ} (hz : z ∈ isolatedCOVSource) :
    isolatedCOVChart z ∈ isolatedCOVImage := by
  change z.1 ∈ Set.univ ∧
    z.2 * (z.2 - 1) ∈ Set.Ioo (-(1 / 4 : ℝ)) (3 / 4)
  have hlow_sq : 0 < (z.2 - 1 / 2) ^ 2 :=
    sq_pos_of_pos (by linarith [hz.1])
  have hupper_prod : 0 < (3 / 2 - z.2) * (z.2 + 1 / 2) :=
    mul_pos (by linarith [hz.2]) (by linarith [hz.1])
  refine ⟨trivial, ?_⟩
  constructor <;> nlinarith

theorem isolatedCOVInverse_rightInverse_on_source
    {z : ℝ × ℝ} (hz : z ∈ isolatedCOVSource) :
    isolatedCOVInverse (isolatedCOVChart z) = z := by
  have hleft := isolatedCOVChart_leftInverse_on_image
    (isolatedCOVChart_mem_image hz)
  exact isolatedCOVChart_injOn
    (isolatedCOVInverse_mem_source (isolatedCOVChart_mem_image hz))
    hz hleft

theorem isolatedCOVChart_image_source_eq :
    isolatedCOVChart '' isolatedCOVSource = isolatedCOVImage := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact isolatedCOVChart_mem_image hz
  · intro hw
    exact ⟨isolatedCOVInverse w, isolatedCOVInverse_mem_source hw,
      isolatedCOVChart_leftInverse_on_image hw⟩

def isolatedCOVInverseJacobian (w : ℝ × ℝ) : ℝ :=
  1 / Real.sqrt (1 + 4 * w.2)

theorem isolatedCOV_forward_absJacobian_at_inverse
    {w : ℝ × ℝ} (hw : w ∈ isolatedCOVImage) :
    |(fderiv ℝ isolatedCOVChart (isolatedCOVInverse w)).det| =
      Real.sqrt (1 + 4 * w.2) := by
  rw [isolatedCOVChart_abs_det_eq (isolatedCOVInverse_mem_source hw)]
  dsimp [isolatedCOVInverse]
  ring

def isolatedCOVCoordinatePosteriorDensity (epsilon : ℝ) (w : ℝ × ℝ) : ℝ :=
  periodicPosteriorDensity epsilon (isolatedCOVInverse w) *
    isolatedCOVInverseJacobian w

theorem isolatedCOVCoordinatePosterior_pullback
    (epsilon : ℝ) {z : ℝ × ℝ} (hz : z ∈ isolatedCOVSource) :
    (2 * z.2 - 1) *
      isolatedCOVCoordinatePosteriorDensity epsilon (isolatedCOVChart z) =
        periodicPosteriorDensity epsilon z := by
  have hw := isolatedCOVChart_mem_image hz
  have hinv := isolatedCOVInverse_rightInverse_on_source hz
  have hJ : isolatedCOVInverseJacobian (isolatedCOVChart z) =
      1 / (2 * z.2 - 1) := by
    unfold isolatedCOVInverseJacobian
    have hroot := isolatedCOV_forward_absJacobian_at_inverse hw
    rw [hinv, isolatedCOVChart_abs_det_eq hz] at hroot
    rw [← hroot]
  unfold isolatedCOVCoordinatePosteriorDensity
  rw [hinv, hJ]
  have ha : 2 * z.2 - 1 ≠ 0 := by linarith [hz.1]
  field_simp [ha]

/-- The actual original isolated-label physical subunion has an exact
finite-noise image-density identity under the new explicit chart. -/
theorem originalSelectedIsolatedPairSet_posterior_integral_eq_explicitImage
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (epsilon : ℝ) :
    (∫ z in originalSelectedIsolatedPairSet hnonescape hne,
      periodicPosteriorDensity epsilon z) =
      ∫ w in isolatedCOVChart '' originalSelectedIsolatedPairSet hnonescape hne,
        isolatedCOVCoordinatePosteriorDensity epsilon w := by
  have hCOV := originalSelectedIsolatedPairSet_explicitCOV
    hnonescape hne (isolatedCOVCoordinatePosteriorDensity epsilon)
  rw [hCOV]
  apply setIntegral_congr_fun
    (originalSelectedIsolatedPairSet_measurable hnonescape hne)
  intro z hz
  exact (isolatedCOVCoordinatePosterior_pullback epsilon
    (originalSelectedIsolatedPairSet_subset_explicit_source hnonescape hne hz)).symm

/-- The transformed density is integrable on the exact image of the original
isolated-label subunion, a prerequisite for countable image reassembly. -/
theorem originalSelectedIsolated_explicitImage_density_integrableOn
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (epsilon : ℝ) :
    IntegrableOn (isolatedCOVCoordinatePosteriorDensity epsilon)
      (isolatedCOVChart '' originalSelectedIsolatedPairSet hnonescape hne)
      volume := by
  let C := originalSelectedIsolatedPairSet hnonescape hne
  have hC : MeasurableSet C := originalSelectedIsolatedPairSet_measurable hnonescape hne
  have hsub : C ⊆ isolatedCOVSource :=
    originalSelectedIsolatedPairSet_subset_explicit_source hnonescape hne
  change IntegrableOn (isolatedCOVCoordinatePosteriorDensity epsilon)
    (isolatedCOVChart '' C) volume
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_mul
    isolatedCOVChart (fun z => fderiv ℝ isolatedCOVChart z)
    C hC
    (fun z _ => (isolatedCOVChart_hasFDerivAt z).hasFDerivWithinAt)
    (isolatedCOVChart_injOn.mono hsub)
    (isolatedCOVCoordinatePosteriorDensity epsilon)]
  exact (integrable_periodicPosteriorDensity epsilon).integrableOn.congr_fun
    (fun z hz => by
      rw [isolatedCOVChart_abs_det_eq (hsub hz)]
      exact (isolatedCOVCoordinatePosterior_pullback epsilon (hsub hz)).symm)
    hC

/-- The *existing* original isolated-label `O(ε²)` likelihood charge is
transported to the new explicit nonlinear image, with the genuine Gaussian
normalization constant displayed. This is a charge on the same original
disjointified subunion, not a new all-label allocation theorem. -/
theorem originalSelectedIsolated_explicitImage_likelihood_rankTwo
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    standardGaussianNormalizingConstant 2 *
      (∫ w in isolatedCOVChart '' originalSelectedIsolatedPairSet hnonescape hne,
        isolatedCOVCoordinatePosteriorDensity epsilon w) ≤
      (powerShellConstant 2 *
        (16 * ((2 * gaussianPDFReal 0 1 0) *
          (2 * gaussianPDFReal 0 1 0 * Real.exp (1 / 32) *
            ∑' i : ℕ, periodicIsolatedGaussianBudget i))) + 512) *
        epsilon ^ 2 := by
  let region := originalSelectedIsolatedLabelUnion hnonescape hne
  have hregion : MeasurableSet region :=
    measurableSet_originalSelectedIsolatedLabelUnion hnonescape hne
  let prior := standardGaussianDensityPriorCompatibility periodicNSRSSkeleton
  have hprior := prior.setIntegral_residualGaussianLikelihood_eq_gaussianWeighted_volume
    region hregion epsilon
  have hnorm : prior.normalizingConstant = standardGaussianNormalizingConstant 2 := rfl
  rw [hnorm] at hprior
  have hvol := periodic_volumeKernel_setIntegral_pairToPlane region hregion epsilon
  have hphysical :
      (∫ x in region,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂
          periodicStandardGaussianPrior) =
      standardGaussianNormalizingConstant 2 *
        (∫ w in isolatedCOVChart '' originalSelectedIsolatedPairSet hnonescape hne,
          isolatedCOVCoordinatePosteriorDensity epsilon w) := by
    rw [show periodicStandardGaussianPrior =
        gaussianDensityPrior periodicNSRSSkeleton
          (standardGaussianNormalizingConstant 2) by rfl]
    rw [hprior]
    calc
      (∫ x in region,
        (standardGaussianNormalizingConstant 2 * periodicNSRSSkeleton.gaussianWeight x) *
          residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂volume) =
          standardGaussianNormalizingConstant 2 *
            ∫ x in region, periodicNSRSSkeleton.gaussianWeight x *
              residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂volume := by
        rw [← integral_const_mul]
        apply setIntegral_congr_fun hregion
        intro x _
        ring
      _ = standardGaussianNormalizingConstant 2 *
            ∫ z in originalSelectedIsolatedPairSet hnonescape hne,
              periodicPosteriorDensity epsilon z ∂volume := by
        exact congrArg (fun t : ℝ => standardGaussianNormalizingConstant 2 * t)
          (by simpa only [originalSelectedIsolatedPairSet] using hvol)
      _ = _ := by
        exact congrArg (fun t : ℝ => standardGaussianNormalizingConstant 2 * t)
          (originalSelectedIsolatedPairSet_posterior_integral_eq_explicitImage
            hnonescape hne epsilon)
  rw [← hphysical]
  exact originalSelectedIsolatedLabelUnion_likelihood_rankTwo
    hnonescape hne hepsilon

end
end VPSP.N2PeriodicExplicitIsolatedInverseDensity20260927

#print axioms VPSP.N2PeriodicExplicitIsolatedInverseDensity20260927.isolatedCOVChart_image_source_eq
#print axioms VPSP.N2PeriodicExplicitIsolatedInverseDensity20260927.originalSelectedIsolatedPairSet_posterior_integral_eq_explicitImage
#print axioms VPSP.N2PeriodicExplicitIsolatedInverseDensity20260927.originalSelectedIsolated_explicitImage_likelihood_rankTwo
