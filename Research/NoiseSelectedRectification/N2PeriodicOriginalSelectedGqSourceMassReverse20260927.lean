import Research.NoiseSelectedRectification.N2PeriodicOriginalSheetCommonDensityBound20260927
import Research.NoiseSelectedRectification.N2SelectedCellIntegratedGaussian20260926

/-! On a safe original selected sheet cell, the literal projected Gq density
can also be bounded *from above* by the actual source Gaussian prior. This
retains its horizontal Gaussian decay and avoids replacing all cells by a
common unweighted image-space constant. -/

namespace VPSP.N2PeriodicOriginalSelectedGqSourceMassReverse20260927

open Set
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.P2NSRSPeriodicSheetEnvelope
open VPSP.P2NSRSPeriodicBudgetReduction
open VPSP.P2NSRSClosedGridTaylor
open VPSP.N2SelectedCellGapGeometry20260926
open VPSP.N2PeriodicFrozenProjectionDistortion20260927
open VPSP.N2PeriodicCanonicalSelectedSafeWindow20260927
open VPSP.N2PeriodicCanonicalSelectedGqDeterminantInterface20260927
open VPSP.N2PeriodicOriginalSheetCommonDensityBound20260927

noncomputable section

/-- In a normal strip of half-width `1/8`, removing the normal Gaussian
coordinate costs at most the universal factor `exp(1/128)`. -/
theorem periodic_sheetGaussian_le_actualGaussian_of_height
    (s h : ℝ) (hh : |h| ≤ 1 / 8) :
    Real.exp (-(s ^ 2) / 2) ≤
      Real.exp (1 / 128) * periodicGaussianPrior (s, h) := by
  unfold periodicGaussianPrior
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : h ^ 2 ≤ 1 / 64 := by
    nlinarith [sq_nonneg (1 / 8 - h), sq_nonneg (1 / 8 + h),
      (abs_le.mp hh).1, (abs_le.mp hh).2]
  nlinarith

/-- The literal Gq at the actual inverse's horizontal projection is charged
by the Gaussian prior at that very inverse. The constant is independent of
selected cell index, horizontal location, and noise. -/
theorem originalSelectedSheet_projectedGq_le_sourceGaussian
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (s₀ : ℝ)
    (hcentre : (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 =
        pairToPlane (s₀, 0))
    (hrheight : periodicOriginalSelectedRadius hnonescape hne n ≤ 1 / 8)
    (hrphase : periodicOriginalSelectedRadius hnonescape hne n ≤
      1 / (4 * Real.pi))
    {w : Plane}
    (hw : w ∈ selectedCellChartImage periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n) :
    closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
      periodicNSRSSkeleton_contDiff
      (pairToPlane ((planeToPair
        (periodicOriginalSelectedInverse hnonescape hne n w)).1, 0)) ≤
      ((1 + (108 : ℝ) ^ q + (54 : ℝ) ^ q + (162 : ℝ) ^ q) *
        Real.exp (1 / 128)) *
        periodicNSRSSkeleton.gaussianWeight
          (periodicOriginalSelectedInverse hnonescape hne n w) := by
  let z := periodicOriginalSelectedInverse hnonescape hne n w
  let s := (planeToPair z).1
  let h := (planeToPair z).2
  have hz := periodicOriginalSelectedInverse_mem_cell hnonescape hne n hw
  have hh := (periodic_originalSelectedSheetCell_fside_window
    hnonescape hne n s₀ hcentre hrheight hrphase hz).2
  have hGq := periodicSheet_closedGridIntrinsicGq_le_gaussianEnvelope q s
  have hgauss := periodic_sheetGaussian_le_actualGaussian_of_height s h hh
  have hC : 0 ≤ (1 + (108 : ℝ) ^ q + (54 : ℝ) ^ q + (162 : ℝ) ^ q) := by
    positivity
  change closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
      periodicNSRSSkeleton_contDiff (pairToPlane (s, 0)) ≤
    ((1 + (108 : ℝ) ^ q + (54 : ℝ) ^ q + (162 : ℝ) ^ q) *
      Real.exp (1 / 128)) * periodicNSRSSkeleton.gaussianWeight z
  rw [show z = pairToPlane (s, h) from (pairToPlane_planeToPair z).symm,
    periodicNSRS_gaussianWeight_pairToPlane]
  calc
    closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
      periodicNSRSSkeleton_contDiff (pairToPlane (s, 0)) ≤
      (1 + (108 : ℝ) ^ q + (54 : ℝ) ^ q + (162 : ℝ) ^ q) *
        Real.exp (-(s ^ 2) / 2) := by simpa [periodicSheetPoint] using hGq
    _ ≤ (1 + (108 : ℝ) ^ q + (54 : ℝ) ^ q + (162 : ℝ) ^ q) *
        (Real.exp (1 / 128) * periodicGaussianPrior (s, h)) :=
      mul_le_mul_of_nonneg_left hgauss hC
    _ = _ := by ring

/-- The actual selected inverse Jacobian has a uniform *lower* bound on the
safe sheet window. This prevents the projected Gq charge from hiding in a
vanishing COV factor. -/
theorem originalSelectedSheet_inverseJacobian_ge_four_ninths
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (s₀ : ℝ)
    (hcentre : (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 =
        pairToPlane (s₀, 0))
    (hrheight : periodicOriginalSelectedRadius hnonescape hne n ≤ 1 / 8)
    (hrphase : periodicOriginalSelectedRadius hnonescape hne n ≤
      1 / (4 * Real.pi))
    {w : Plane}
    (hw : w ∈ selectedCellChartImage periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n) :
    4 / 9 ≤ periodicOriginalSelectedJacobian hnonescape hne n w := by
  let z := periodicOriginalSelectedInverse hnonescape hne n w
  let s := (planeToPair z).1
  let h := (planeToPair z).2
  let D := periodicFrozenNormalProjectionNumerator s₀ s h
  let G := 1 + Real.sin (Real.pi * s₀) ^ 2
  have hz := periodicOriginalSelectedInverse_mem_cell hnonescape hne n hw
  have hh := (periodic_originalSelectedSheetCell_fside_window
    hnonescape hne n s₀ hcentre hrheight hrphase hz).2
  have hDpos := periodicOriginalSelectedInverse_frozenD_pos
    hnonescape hne n s₀ hcentre hrheight hrphase hw
  have ha := Real.abs_sin_le_one (Real.pi * s₀)
  have hb := Real.abs_sin_le_one (Real.pi * s)
  have hDle : D ≤ 9 / 4 := by
    unfold D periodicFrozenNormalProjectionNumerator
    have hprod : Real.sin (Real.pi * s₀) * Real.sin (Real.pi * s) ≤ 1 := by
      have habs : |Real.sin (Real.pi * s₀) * Real.sin (Real.pi * s)| ≤ 1 := by
        rw [abs_mul]
        nlinarith [abs_nonneg (Real.sin (Real.pi * s₀)),
          abs_nonneg (Real.sin (Real.pi * s))]
      exact (le_abs_self _).trans habs
    nlinarith [(abs_le.mp hh).1]
  have hGge : 1 ≤ G := by dsimp [G]; nlinarith [sq_nonneg (Real.sin (Real.pi * s₀))]
  have hJ := VPSP.N2PeriodicCanonicalChartDetGerm20260927.periodicOriginalSelectedJacobian_eq_G_div_D_of_sheet_centre
    hnonescape hne n s₀ hcentre hw
  change periodicOriginalSelectedJacobian hnonescape hne n w = G / D at hJ
  rw [hJ]
  apply (le_div_iff₀ hDpos).2
  nlinarith

/-- The project-defined Gq at the actual inverse's horizontal projection is
bounded by a fixed multiple of the *actual COV Gaussian density* on the same
selected chart image. The noise likelihood may be multiplied on both sides.
This route carries source Gaussian decay and does not require a common
unweighted image-space occupancy bound. -/
theorem originalSelectedSheet_projectedGq_le_actualCOVGaussian
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (s₀ : ℝ)
    (hcentre : (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 =
        pairToPlane (s₀, 0))
    (hrheight : periodicOriginalSelectedRadius hnonescape hne n ≤ 1 / 8)
    (hrphase : periodicOriginalSelectedRadius hnonescape hne n ≤
      1 / (4 * Real.pi))
    {w : Plane}
    (hw : w ∈ selectedCellChartImage periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n) :
    closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
      periodicNSRSSkeleton_contDiff
      (pairToPlane ((planeToPair
        (periodicOriginalSelectedInverse hnonescape hne n w)).1, 0)) ≤
      ((9 / 4 : ℝ) *
        ((1 + (108 : ℝ) ^ q + (54 : ℝ) ^ q + (162 : ℝ) ^ q) *
          Real.exp (1 / 128))) *
        (periodicOriginalSelectedJacobian hnonescape hne n w *
          periodicNSRSSkeleton.gaussianWeight
            (periodicOriginalSelectedInverse hnonescape hne n w)) := by
  let C : ℝ := (1 + (108 : ℝ) ^ q + (54 : ℝ) ^ q + (162 : ℝ) ^ q) *
    Real.exp (1 / 128)
  let J := periodicOriginalSelectedJacobian hnonescape hne n w
  let W := periodicNSRSSkeleton.gaussianWeight
    (periodicOriginalSelectedInverse hnonescape hne n w)
  have hGq := originalSelectedSheet_projectedGq_le_sourceGaussian
    q hnonescape hne n s₀ hcentre hrheight hrphase hw
  have hJ := originalSelectedSheet_inverseJacobian_ge_four_ninths
    hnonescape hne n s₀ hcentre hrheight hrphase hw
  have hW : 0 ≤ W := by unfold W NSRSFibreSkeleton.gaussianWeight; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  change _ ≤ C * W at hGq
  change (4 / 9 : ℝ) ≤ J at hJ
  change _ ≤ ((9 / 4 : ℝ) * C) * (J * W)
  calc
    _ ≤ C * W := hGq
    _ ≤ ((9 / 4 : ℝ) * C) * (J * W) := by
      have hscale : W ≤ (9 / 4 : ℝ) * (J * W) := by nlinarith
      nlinarith


open MeasureTheory
open scoped ENNReal
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.N2SelectedCellPhysicalInverseCOV20260926
open VPSP.N2SelectedCellIntegratedGaussian20260926
open VPSP.N2NearLevelCanonicalSubcellCOVAssembly20260926

open VPSP.N2SelectedCellProjectedGaussian20260926
open VPSP.N2SelectedCellInverseJacobianLocalBound20260926

/-- The genuine selected-cell COV density is integrable on every bounded
actual chart image at positive noise. This discharges the analytic premise
used by the reverse Gq transport below. -/
theorem periodicOriginalSelected_COVDensity_integrableOn
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ)
    {mu : Measure Plane} (prior : GaussianPriorCompatibility periodicNSRSSkeleton mu)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    IntegrableOn
      (selectedCellCOVDensity periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n prior epsilon)
      (selectedCellChartImage periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n) volume := by
  let S := selectedCellChartImage periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  let F := selectedCellCOVDensity periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n prior epsilon
  let G := selectedCellProjectedGaussian periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n epsilon
  let C := (selectedCellDeterminantFloor periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)⁻¹ *
      prior.normalizingConstant
  have hS : MeasurableSet S :=
    measurableSet_nearLevelCanonicalAllocatedCell_chart_image
      periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  have hSfinite : volume S < ∞ :=
    (isBounded_selectedCellChartImage periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).measure_lt_top
  have hFcont : ContinuousOn F S :=
    selectedCellCOVDensity_continuousOn periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n prior epsilon
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (inv_nonneg.mpr
      (selectedCellDeterminantFloor_pos periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).le)
      prior.normalizingConstant_pos.le
  apply IntegrableOn.of_bound hSfinite (hFcont.aestronglyMeasurable hS) C
  filter_upwards [ae_restrict_mem hS] with w hw
  have hFnonneg : 0 ≤ F w := by
    have hJ : 0 ≤ periodicOriginalSelectedJacobian hnonescape hne n w := by
      unfold periodicOriginalSelectedJacobian selectedCellInverseJacobian
      positivity
    have hW : 0 ≤ periodicNSRSSkeleton.gaussianWeight
        (periodicOriginalSelectedInverse hnonescape hne n w) := by
      unfold NSRSFibreSkeleton.gaussianWeight; positivity
    have hL : 0 ≤ residualGaussianLikelihood periodicNSRSSkeleton epsilon
        (periodicOriginalSelectedInverse hnonescape hne n w) := by
      unfold residualGaussianLikelihood; positivity
    change 0 ≤ periodicOriginalSelectedJacobian hnonescape hne n w *
      ((prior.normalizingConstant * periodicNSRSSkeleton.gaussianWeight
        (periodicOriginalSelectedInverse hnonescape hne n w)) *
      residualGaussianLikelihood periodicNSRSSkeleton epsilon
        (periodicOriginalSelectedInverse hnonescape hne n w))
    exact mul_nonneg hJ (mul_nonneg (mul_nonneg prior.normalizingConstant_pos.le hW) hL)
  have hbound : F w ≤ C * G w := by
    have h := selectedCell_inverseCOV_integrand_le_projectedGaussian
      periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n prior w hw hepsilon
    simpa only [F, C, G, selectedCellCOVDensity, selectedCellProjectedGaussian,
      mul_assoc] using h
  have hGle : G w ≤ 1 := by
    unfold G selectedCellProjectedGaussian
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hFC : F w ≤ C := (hbound.trans (by simpa using mul_le_mul_of_nonneg_left hGle hC))
  simpa only [Real.norm_eq_abs, abs_of_nonneg hFnonneg] using hFC

/-- Integrated same-cell reverse Gq charge through the *actual* selected
inverse COV. The explicit `hFint` is the Bochner integrability of the genuine
COV density on this bounded image; it is not an occupancy or source-budget
hypothesis. No epsilon gain is claimed by this comparison alone. -/
theorem originalSelectedSheet_projectedGq_lintegral_le_sourceLikelihood
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (s₀ : ℝ)
    (hcentre : (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 =
        pairToPlane (s₀, 0))
    (hrheight : periodicOriginalSelectedRadius hnonescape hne n ≤ 1 / 8)
    (hrphase : periodicOriginalSelectedRadius hnonescape hne n ≤
      1 / (4 * Real.pi))
    {mu : Measure Plane} (prior : GaussianPriorCompatibility periodicNSRSSkeleton mu)
    (epsilon : ℝ)
    (hFint : IntegrableOn
      (selectedCellCOVDensity periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n prior epsilon)
      (selectedCellChartImage periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n) volume) :
    (∫⁻ w in selectedCellChartImage periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
      ENNReal.ofReal (prior.normalizingConstant *
        (closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
          periodicNSRSSkeleton_contDiff
          (pairToPlane ((planeToPair
            (periodicOriginalSelectedInverse hnonescape hne n w)).1, 0)) *
        residualGaussianLikelihood periodicNSRSSkeleton epsilon
          (periodicOriginalSelectedInverse hnonescape hne n w))) ∂volume) ≤
      ENNReal.ofReal ((9 / 4 : ℝ) *
        ((1 + (108 : ℝ) ^ q + (54 : ℝ) ^ q + (162 : ℝ) ^ q) *
          Real.exp (1 / 128))) *
        ENNReal.ofReal
          (∫ z in nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
            periodicNSRSSkeleton_hasCleanStratumCompatibility
            periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
            residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂mu) := by
  let S := selectedCellChartImage periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  let F := selectedCellCOVDensity periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n prior epsilon
  let K : ℝ := (9 / 4 : ℝ) *
    ((1 + (108 : ℝ) ^ q + (54 : ℝ) ^ q + (162 : ℝ) ^ q) * Real.exp (1 / 128))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hS : MeasurableSet S :=
    measurableSet_nearLevelCanonicalAllocatedCell_chart_image
      periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  have hFnonneg : ∀ w ∈ S, 0 ≤ F w := by
    intro w hw
    have hJ : 0 ≤ periodicOriginalSelectedJacobian hnonescape hne n w := by
      unfold periodicOriginalSelectedJacobian selectedCellInverseJacobian
      positivity
    have hW : 0 ≤ periodicNSRSSkeleton.gaussianWeight
        (periodicOriginalSelectedInverse hnonescape hne n w) := by
      unfold NSRSFibreSkeleton.gaussianWeight
      positivity
    have hL : 0 ≤ residualGaussianLikelihood periodicNSRSSkeleton epsilon
        (periodicOriginalSelectedInverse hnonescape hne n w) := by
      unfold residualGaussianLikelihood
      positivity
    change 0 ≤ periodicOriginalSelectedJacobian hnonescape hne n w *
      ((prior.normalizingConstant * periodicNSRSSkeleton.gaussianWeight
        (periodicOriginalSelectedInverse hnonescape hne n w)) *
      residualGaussianLikelihood periodicNSRSSkeleton epsilon
        (periodicOriginalSelectedInverse hnonescape hne n w))
    exact mul_nonneg hJ (mul_nonneg (mul_nonneg prior.normalizingConstant_pos.le hW) hL)
  have hpoint : ∀ w ∈ S,
      prior.normalizingConstant *
        (closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
          periodicNSRSSkeleton_contDiff
          (pairToPlane ((planeToPair
            (periodicOriginalSelectedInverse hnonescape hne n w)).1, 0)) *
        residualGaussianLikelihood periodicNSRSSkeleton epsilon
          (periodicOriginalSelectedInverse hnonescape hne n w)) ≤ K * F w := by
    intro w hw
    have hGq := originalSelectedSheet_projectedGq_le_actualCOVGaussian
        q hnonescape hne n s₀ hcentre hrheight hrphase hw
    have hL : 0 ≤ residualGaussianLikelihood periodicNSRSSkeleton epsilon
        (periodicOriginalSelectedInverse hnonescape hne n w) := by
      unfold residualGaussianLikelihood; positivity
    have hmul := mul_le_mul_of_nonneg_right hGq hL
    have hN : 0 ≤ prior.normalizingConstant := prior.normalizingConstant_pos.le
    have hmul2 := mul_le_mul_of_nonneg_left hmul hN
    change _ ≤ K * (periodicOriginalSelectedJacobian hnonescape hne n w *
      ((prior.normalizingConstant * periodicNSRSSkeleton.gaussianWeight
        (periodicOriginalSelectedInverse hnonescape hne n w)) *
      residualGaussianLikelihood periodicNSRSSkeleton epsilon
        (periodicOriginalSelectedInverse hnonescape hne n w)))
    calc
      _ ≤ prior.normalizingConstant *
          (((9 / 4 : ℝ) *
            ((1 + (108 : ℝ) ^ q + (54 : ℝ) ^ q + (162 : ℝ) ^ q) *
              Real.exp (1 / 128))) *
              (periodicOriginalSelectedJacobian hnonescape hne n w *
                periodicNSRSSkeleton.gaussianWeight
                  (periodicOriginalSelectedInverse hnonescape hne n w)) *
              residualGaussianLikelihood periodicNSRSSkeleton epsilon
                (periodicOriginalSelectedInverse hnonescape hne n w)) := hmul2
      _ = K * (periodicOriginalSelectedJacobian hnonescape hne n w *
          ((prior.normalizingConstant * periodicNSRSSkeleton.gaussianWeight
            (periodicOriginalSelectedInverse hnonescape hne n w)) *
            residualGaussianLikelihood periodicNSRSSkeleton epsilon
              (periodicOriginalSelectedInverse hnonescape hne n w))) := by
            dsimp [K]
            ring
  have hmono :
      (∫⁻ w in S,
        ENNReal.ofReal (prior.normalizingConstant *
          (closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
            periodicNSRSSkeleton_contDiff
            (pairToPlane ((planeToPair
              (periodicOriginalSelectedInverse hnonescape hne n w)).1, 0)) *
          residualGaussianLikelihood periodicNSRSSkeleton epsilon
            (periodicOriginalSelectedInverse hnonescape hne n w))) ∂volume) ≤
        ∫⁻ w in S, ENNReal.ofReal (K * F w) ∂volume := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hS] with w hw
    exact ENNReal.ofReal_le_ofReal (hpoint w hw)
  have hFae : 0 ≤ᵐ[volume.restrict S] F := by
    filter_upwards [ae_restrict_mem hS] with w hw
    exact hFnonneg w hw
  have hFint' : Integrable F (volume.restrict S) := hFint
  have hcast : (∫⁻ w in S, ENNReal.ofReal (F w) ∂volume) =
      ENNReal.ofReal (∫ w in S, F w ∂volume) :=
    (ofReal_integral_eq_lintegral_ofReal hFint' hFae).symm
  have hfactor : (∫⁻ w in S, ENNReal.ofReal (K * F w) ∂volume) =
      ENNReal.ofReal K * ENNReal.ofReal (∫ w in S, F w ∂volume) := by
    simp_rw [ENNReal.ofReal_mul hK]
    rw [lintegral_const_mul' (ENNReal.ofReal K) _ ENNReal.ofReal_ne_top]
    exact congrArg (fun t => ENNReal.ofReal K * t) hcast
  calc
    _ ≤ (∫⁻ w in S, ENNReal.ofReal (K * F w) ∂volume) := hmono
    _ = ENNReal.ofReal K * ENNReal.ofReal (∫ w in S, F w ∂volume) := hfactor
    _ = _ := by
      rw [selectedCell_gaussianLikelihood_inverseCOV
        periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n prior epsilon]
      rfl


open VPSP.P2NSRSGaussianDensityPrior

/-- The literal projected-Gq image charge of one original canonical cell,
with the same Gaussian normalising constant as the actual prior. -/
def periodicOriginalSelectedProjectedGqCharge
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (epsilon : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ w in selectedCellChartImage periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
    ENNReal.ofReal (standardGaussianNormalizingConstant 2 *
      (closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
        periodicNSRSSkeleton_contDiff
        (pairToPlane ((planeToPair
          (periodicOriginalSelectedInverse hnonescape hne n w)).1, 0)) *
      residualGaussianLikelihood periodicNSRSSkeleton epsilon
        (periodicOriginalSelectedInverse hnonescape hne n w))) ∂volume

/-- On each safe sheet-centred original selected cell, the projected-Gq
image charge is bounded by the genuine source likelihood of that same cell.
No epsilon factor has been gained here. -/
theorem periodicOriginalSelectedProjectedGqCharge_le_cellLikelihood
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (s₀ : ℝ)
    (hcentre : (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 =
        pairToPlane (s₀, 0))
    (hrheight : periodicOriginalSelectedRadius hnonescape hne n ≤ 1 / 8)
    (hrphase : periodicOriginalSelectedRadius hnonescape hne n ≤
      1 / (4 * Real.pi))
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    periodicOriginalSelectedProjectedGqCharge q hnonescape hne epsilon n ≤
      ENNReal.ofReal ((9 / 4 : ℝ) *
        ((1 + (108 : ℝ) ^ q + (54 : ℝ) ^ q + (162 : ℝ) ^ q) *
          Real.exp (1 / 128))) *
      ENNReal.ofReal
        (∫ z in nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
          residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
            gaussianDensityPrior periodicNSRSSkeleton
              (standardGaussianNormalizingConstant 2)) := by
  let prior := standardGaussianDensityPriorCompatibility periodicNSRSSkeleton
  have hFint := periodicOriginalSelected_COVDensity_integrableOn
    hnonescape hne n prior hepsilon
  have h := originalSelectedSheet_projectedGq_lintegral_le_sourceLikelihood
    q hnonescape hne n s₀ hcentre hrheight hrphase prior epsilon hFint
  simpa only [periodicOriginalSelectedProjectedGqCharge, prior,
    standardGaussianDensityPriorCompatibility, gaussianDensityPriorCompatibility] using h

/-- Same-allocation countable charge on **any** safe sheet-centred subfamily.
The allocated source cells, unlike their local chart images, are disjoint.
The result keeps the full evidence on the right; its small-noise order is a
separate previously proved asymptotic statement. -/
theorem periodicOriginalSelectedProjectedGqCharge_safeFamily_le_evidence
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (S : Set ℕ) (s₀ : S → ℝ)
    (hcentre : ∀ i : S,
      (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne i.1).2 =
          pairToPlane (s₀ i, 0))
    (hsafe : ∀ i : S,
      periodicOriginalSelectedRadius hnonescape hne i.1 ≤ 1 / 8 ∧
      periodicOriginalSelectedRadius hnonescape hne i.1 ≤ 1 / (4 * Real.pi))
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∑' i : S, periodicOriginalSelectedProjectedGqCharge q hnonescape hne epsilon i.1) ≤
      ENNReal.ofReal ((9 / 4 : ℝ) *
        ((1 + (108 : ℝ) ^ q + (54 : ℝ) ^ q + (162 : ℝ) ^ q) *
          Real.exp (1 / 128))) *
        ENNReal.ofReal
          (standardGaussianNormalizingConstant 2 * periodicEvidence epsilon) := by
  let μ : Measure Plane := gaussianDensityPrior periodicNSRSSkeleton
    (standardGaussianNormalizingConstant 2)
  let L : Plane → ℝ := residualGaussianLikelihood periodicNSRSSkeleton epsilon
  let C : ℕ → Set Plane := nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
  let K : ℝ≥0∞ := ENNReal.ofReal ((9 / 4 : ℝ) *
    ((1 + (108 : ℝ) ^ q + (54 : ℝ) ^ q + (162 : ℝ) ^ q) * Real.exp (1 / 128)))
  letI : IsProbabilityMeasure μ :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  have hLint : Integrable L μ := by
    have hmeas : AEStronglyMeasurable L μ :=
      (continuous_residualGaussianLikelihood periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility epsilon).aestronglyMeasurable
    refine (integrable_const (1 : ℝ)).mono' hmeas ?_
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (residualGaussianLikelihood_nonneg_le_one
          periodicNSRSSkeleton hepsilon z).1]
      exact (residualGaussianLikelihood_nonneg_le_one
        periodicNSRSSkeleton hepsilon z).2
  have hLnonneg : 0 ≤ᵐ[μ] L :=
    Filter.Eventually.of_forall fun z =>
      (residualGaussianLikelihood_nonneg_le_one periodicNSRSSkeleton hepsilon z).1
  have hCmeas : ∀ i : S, MeasurableSet (C i.1) := by
    intro i
    exact measurableSet_nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne i.1
  have hCdis : Pairwise (Function.onFun Disjoint (fun i : S => C i.1)) := by
    intro i j hij
    apply pairwiseDisjoint_nearLevelCanonicalAllocatedCell
      periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
    intro heq
    exact hij (Subtype.ext heq)
  have hcellcast : ∀ i : S,
      ENNReal.ofReal (∫ z in C i.1, L z ∂μ) =
      ∫⁻ z in C i.1, ENNReal.ofReal (L z) ∂μ := by
    intro i
    exact ofReal_integral_eq_lintegral_ofReal
      hLint.integrableOn (Filter.Eventually.of_forall fun z =>
        (residualGaussianLikelihood_nonneg_le_one periodicNSRSSkeleton hepsilon z).1)
  have hsource :
      (∑' i : S, ENNReal.ofReal (∫ z in C i.1, L z ∂μ)) ≤
        ENNReal.ofReal (∫ z, L z ∂μ) := by
    simp_rw [hcellcast]
    rw [← lintegral_iUnion hCmeas hCdis]
    calc
      (∫⁻ z in ⋃ i : S, C i.1, ENNReal.ofReal (L z) ∂μ) ≤
          ∫⁻ z, ENNReal.ofReal (L z) ∂μ :=
            by simpa only [MeasureTheory.setLIntegral_univ] using
              (lintegral_mono_set (Set.subset_univ
                (⋃ i : S, C i.1) : (⋃ i : S, C i.1) ⊆ Set.univ) :
                (∫⁻ z in ⋃ i : S, C i.1, ENNReal.ofReal (L z) ∂μ) ≤
                  ∫⁻ z in Set.univ, ENNReal.ofReal (L z) ∂μ)
      _ = ENNReal.ofReal (∫ z, L z ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hLint hLnonneg).symm
  have hcells : ∀ i : S,
      periodicOriginalSelectedProjectedGqCharge q hnonescape hne epsilon i.1 ≤
        K * ENNReal.ofReal (∫ z in C i.1, L z ∂μ) := by
    intro i
    exact periodicOriginalSelectedProjectedGqCharge_le_cellLikelihood
      q hnonescape hne i.1 (s₀ i) (hcentre i)
      (hsafe i).1 (hsafe i).2 hepsilon
  calc
    (∑' i : S, periodicOriginalSelectedProjectedGqCharge q hnonescape hne epsilon i.1) ≤
        ∑' i : S, K * ENNReal.ofReal (∫ z in C i.1, L z ∂μ) :=
          ENNReal.tsum_le_tsum hcells
    _ = K * (∑' i : S, ENNReal.ofReal (∫ z in C i.1, L z ∂μ)) :=
      ENNReal.tsum_mul_left
    _ ≤ K * ENNReal.ofReal (∫ z, L z ∂μ) :=
      mul_le_mul_right hsource K
    _ = _ := by
      rw [periodicNSRS_standardGaussianEvidence_eq_normalizingConstant_mul_periodicEvidence]


end
end VPSP.N2PeriodicOriginalSelectedGqSourceMassReverse20260927

#print axioms VPSP.N2PeriodicOriginalSelectedGqSourceMassReverse20260927.periodic_sheetGaussian_le_actualGaussian_of_height
#print axioms VPSP.N2PeriodicOriginalSelectedGqSourceMassReverse20260927.originalSelectedSheet_projectedGq_le_sourceGaussian

#print axioms VPSP.N2PeriodicOriginalSelectedGqSourceMassReverse20260927.originalSelectedSheet_inverseJacobian_ge_four_ninths
#print axioms VPSP.N2PeriodicOriginalSelectedGqSourceMassReverse20260927.originalSelectedSheet_projectedGq_le_actualCOVGaussian

#print axioms VPSP.N2PeriodicOriginalSelectedGqSourceMassReverse20260927.originalSelectedSheet_projectedGq_lintegral_le_sourceLikelihood

#print axioms VPSP.N2PeriodicOriginalSelectedGqSourceMassReverse20260927.periodicOriginalSelected_COVDensity_integrableOn
#print axioms VPSP.N2PeriodicOriginalSelectedGqSourceMassReverse20260927.periodicOriginalSelectedProjectedGqCharge_le_cellLikelihood
#print axioms VPSP.N2PeriodicOriginalSelectedGqSourceMassReverse20260927.periodicOriginalSelectedProjectedGqCharge_safeFamily_le_evidence
