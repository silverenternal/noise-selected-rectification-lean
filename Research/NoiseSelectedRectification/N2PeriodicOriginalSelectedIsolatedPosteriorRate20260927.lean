import Research.NoiseSelectedRectification.N2PeriodicOriginalSelectedIsolatedLabelCharge20260927
import Research.NoiseSelectedRectification.N2PeriodicExplicitRarePosteriorRate20260927

/-! Explicit rare-probability bound for isolated-labelled cells of the
original canonical disjointified allocation under the actual full posterior. -/

namespace VPSP.N2PeriodicOriginalSelectedIsolatedPosteriorRate20260927

open Set MeasureTheory ProbabilityTheory
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.N2PeriodicSheetCanonicalIncidenceCharge20260927
open VPSP.N2PeriodicOriginalSelectedIsolatedLabelCharge20260927
open VPSP.N2PeriodicExplicitFullEvidenceSecondOrder20260927
open VPSP.N2PeriodicExplicitRarePosteriorRate20260927
open VPSP.P2SublevelEvidencePowerLaw

noncomputable section

/-- The coefficient in the checked full-source isolated likelihood charge. -/
def selectedIsolatedLikelihoodConstant : ℝ :=
  powerShellConstant 2 *
    (16 * ((2 * gaussianPDFReal 0 1 0) *
      (2 * gaussianPDFReal 0 1 0 * Real.exp (1 / 32) *
        ∑' i : ℕ, periodicIsolatedGaussianBudget i))) + 512

/-- The literal sheet-box floor for the actual full Gaussian-prior evidence,
valid for `0 < epsilon ≤ 1/2`. -/
def periodicFullEvidenceFloorConstant : ℝ :=
  2 * standardGaussianNormalizingConstant 2 * Real.exp (-(15 / 8 : ℝ))

def selectedIsolatedPosteriorRateConstant : ℝ :=
  selectedIsolatedLikelihoodConstant / periodicFullEvidenceFloorConstant

theorem selectedIsolatedLikelihoodConstant_nonneg :
    0 ≤ selectedIsolatedLikelihoodConstant := by
  have hsum : 0 ≤ ∑' i : ℕ, periodicIsolatedGaussianBudget i :=
    tsum_nonneg periodicIsolatedGaussianBudget_nonneg
  have hP := (powerShellConstant_pos 2).le
  have hpdf := gaussianPDFReal_nonneg 0 1 0
  unfold selectedIsolatedLikelihoodConstant
  positivity

theorem selectedIsolatedLikelihoodConstant_pos :
    0 < selectedIsolatedLikelihoodConstant := by
  have hsum : 0 ≤ ∑' i : ℕ, periodicIsolatedGaussianBudget i :=
    tsum_nonneg periodicIsolatedGaussianBudget_nonneg
  have hP := (powerShellConstant_pos 2).le
  have hpdf := gaussianPDFReal_nonneg 0 1 0
  unfold selectedIsolatedLikelihoodConstant
  positivity

theorem periodicFullEvidenceFloorConstant_pos :
    0 < periodicFullEvidenceFloorConstant := by
  unfold periodicFullEvidenceFloorConstant
  exact mul_pos (mul_pos (by norm_num)
    (standardGaussianNormalizingConstant_pos 2)) (Real.exp_pos _)

theorem selectedIsolatedPosteriorRateConstant_pos :
    0 < selectedIsolatedPosteriorRateConstant := by
  unfold selectedIsolatedPosteriorRateConstant
  exact div_pos selectedIsolatedLikelihoodConstant_pos
    periodicFullEvidenceFloorConstant_pos

/-- Unlike an asymptotic lower bound, this uses the actual explicit
finite-noise sheet box and fixes the threshold `epsilon₀ = 1/2`. -/
theorem periodicFullGaussianEvidence_explicit_linear_floor
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hsmall : epsilon ≤ 1 / 2) :
    periodicFullEvidenceFloorConstant * epsilon ≤
      explicitFullGaussianEvidence epsilon := by
  have hP := periodicEvidence_lower_linear hepsilon hsmall
  have hZ : 0 ≤ standardGaussianNormalizingConstant 2 :=
    (standardGaussianNormalizingConstant_pos 2).le
  calc
    periodicFullEvidenceFloorConstant * epsilon =
        standardGaussianNormalizingConstant 2 *
          (2 * epsilon * Real.exp (-(15 / 8 : ℝ))) := by
            unfold periodicFullEvidenceFloorConstant
            ring
    _ ≤ standardGaussianNormalizingConstant 2 * periodicEvidence epsilon :=
      mul_le_mul_of_nonneg_left hP hZ
    _ = explicitFullGaussianEvidence epsilon := by
      unfold explicitFullGaussianEvidence
      rw [periodicNSRS_standardGaussianEvidence_eq_normalizingConstant_mul_periodicEvidence]

/-- The Bayes-measure interface is the actual full-evidence-normalized
`withDensity` posterior, evaluated on the original selected subunion. -/
def originalSelectedIsolatedPosteriorMass
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (epsilon : ℝ) : ℝ :=
  (explicitGaussianPosterior epsilon
    (originalSelectedIsolatedLabelUnion hnonescape hne)).toReal

theorem originalSelectedIsolatedPosteriorMass_eq_fullEvidenceRatio
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    originalSelectedIsolatedPosteriorMass hnonescape hne epsilon =
      (∫ z in originalSelectedIsolatedLabelUnion hnonescape hne,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          periodicStandardGaussianPrior) /
        explicitFullGaussianEvidence epsilon := by
  unfold originalSelectedIsolatedPosteriorMass
  exact explicitGaussianPosterior_eventMass_eq_ratio hepsilon _
    (measurableSet_originalSelectedIsolatedLabelUnion hnonescape hne)

/-- Actual full posterior probability of the isolated-labelled selected
subunion is at most an explicit constant times noise, for `epsilon ≤ 1/2`.
No G_q, generic allocation equality, or new nonescape premise enters. -/
theorem originalSelectedIsolatedPosteriorMass_le_linear
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hsmall : epsilon ≤ 1 / 2) :
    originalSelectedIsolatedPosteriorMass hnonescape hne epsilon ≤
      selectedIsolatedPosteriorRateConstant * epsilon := by
  let A := selectedIsolatedLikelihoodConstant
  let B := periodicFullEvidenceFloorConstant
  have hA : 0 ≤ A := selectedIsolatedLikelihoodConstant_nonneg
  have hB : 0 < B := periodicFullEvidenceFloorConstant_pos
  have hE : 0 < explicitFullGaussianEvidence epsilon :=
    explicitFullGaussianEvidence_pos epsilon
  have hfloor : B * epsilon ≤ explicitFullGaussianEvidence epsilon :=
    periodicFullGaussianEvidence_explicit_linear_floor hepsilon hsmall
  have hnumerator : (∫ z in originalSelectedIsolatedLabelUnion hnonescape hne,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
        periodicStandardGaussianPrior) ≤ A * epsilon ^ 2 :=
    originalSelectedIsolatedLabelUnion_likelihood_rankTwo hnonescape hne hepsilon
  rw [originalSelectedIsolatedPosteriorMass_eq_fullEvidenceRatio
    hnonescape hne hepsilon]
  apply (div_le_iff₀ hE).2
  have hcoef : 0 ≤ (A / B) * epsilon :=
    mul_nonneg (div_nonneg hA hB.le) hepsilon.le
  have hmul := mul_le_mul_of_nonneg_left hfloor hcoef
  have heq : ((A / B) * epsilon) * (B * epsilon) = A * epsilon ^ 2 := by
    field_simp [hB.ne']
  change (∫ z in originalSelectedIsolatedLabelUnion hnonescape hne,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
        periodicStandardGaussianPrior) ≤
      ((A / B) * epsilon) * explicitFullGaussianEvidence epsilon
  exact hnumerator.trans (heq ▸ hmul)

#print axioms periodicFullGaussianEvidence_explicit_linear_floor
#print axioms originalSelectedIsolatedPosteriorMass_eq_fullEvidenceRatio
#print axioms originalSelectedIsolatedPosteriorMass_le_linear

end
end VPSP.N2PeriodicOriginalSelectedIsolatedPosteriorRate20260927
