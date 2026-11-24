import Research.NoiseSelectedRectification.N2PeriodicOriginalSelectedGqSourceMassReverse20260927

/-! Every original sheet-labelled selected cell admits a source-Gaussian Gq
charge without a lower bound on its least-grid index. The canonical
certificate itself supplies positive determinant; radius is always at most 1.
-/

namespace VPSP.N2PeriodicOriginalSelectedAllSheetGqSourceCharge20260927

open Set Metric MeasureTheory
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
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSLocalCOVCell
open VPSP.N2SelectedCellGapGeometry20260926
open VPSP.N2PeriodicFrozenProjectionDistortion20260927
open VPSP.N2PeriodicCanonicalSelectedSafeWindow20260927
open VPSP.N2PeriodicCanonicalSelectedGqDeterminantInterface20260927
open VPSP.N2PeriodicOriginalSelectedGqSourceMassReverse20260927

noncomputable section

/-- An actual sheet label forces its selected allocation base to lie on the
literal physical sheet; the centre is extracted, not assumed. -/
theorem originalSelected_sheetLabel_has_sheetCentre
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ)
    (hlabel : nearLevelCanonicalAllocationLabel periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n = Sum.inl ()) :
    ∃ s₀ : ℝ,
      (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 =
          pairToPlane (s₀, 0) := by
  let i := nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  let x : Plane := i.2
  have hx : (planeToPair x).2 = 0 := by
    have hmem := i.2.property
    have hi : i.1 = Sum.inl () := hlabel
    change x ∈ periodicPlaneStratum i.1 at hmem
    rw [hi] at hmem
    exact hmem
  refine ⟨(planeToPair x).1, ?_⟩
  change x = pairToPlane ((planeToPair x).1, 0)
  rw [← hx, pairToPlane_planeToPair]

/-- The original least-grid source radius is at most one, for every selected
index and without any asymptotic relation between enumeration index and grid
index. -/
theorem originalSelected_radius_le_one
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    periodicOriginalSelectedRadius hnonescape hne n ≤ 1 := by
  let i := nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  let k := reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership i.1 i.2
  change 1 / ((k : ℝ) + 1) ≤ (1 : ℝ)
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  nlinarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hk]

/-- On every sheet-centred original selected cell, the actual inverse has
normal height below one. This follows from the cell's *original* source ball.
-/
theorem originalSelected_sheetInverse_height_lt_one
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (s₀ : ℝ)
    (hcentre : (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 =
        pairToPlane (s₀, 0))
    {w : Plane}
    (hw : w ∈ selectedCellChartImage periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n) :
    |(planeToPair (periodicOriginalSelectedInverse hnonescape hne n w)).2| < 1 := by
  let z := periodicOriginalSelectedInverse hnonescape hne n w
  have hz := periodicOriginalSelectedInverse_mem_cell hnonescape hne n hw
  have hsrc := nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n hz
  have hball : dist z (pairToPlane (s₀, 0)) <
      periodicOriginalSelectedRadius hnonescape hne n := by
    simpa only [z, hcentre, canonicalSourceOfIndex,
      reciprocalGridCanonicalOwnedCOVCellSource, localCOVCellSource,
      Metric.mem_ball, periodicOriginalSelectedRadius] using hsrc
  have hcoord := periodic_sheetCentre_ball_coordinates
    (p := planeToPair z) (by simpa only [pairToPlane_planeToPair] using hball)
  exact lt_of_lt_of_le hcoord.2 (originalSelected_radius_le_one hnonescape hne n)

/-- Across the entire original sheet-centred selected cell, the projected
sheet Gaussian loses at most `exp(1/2)` against the same source Gaussian. -/
theorem originalSelected_sheetGaussian_le_sourceGaussian
    (s h : ℝ) (hh : |h| < 1) :
    Real.exp (-(s ^ 2) / 2) ≤ Real.exp (1 / 2) * periodicGaussianPrior (s, h) := by
  unfold periodicGaussianPrior
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : h ^ 2 ≤ 1 := by nlinarith [(abs_lt.mp hh).1, (abs_lt.mp hh).2]
  nlinarith

/-- Radius-free inverse-Jacobian floor from the actual canonical determinant
certificate, not from the numerical safe-window index condition. -/
theorem originalSelected_sheetInverseJacobian_ge_quarter
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (s₀ : ℝ)
    (hcentre : (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 =
        pairToPlane (s₀, 0))
    {w : Plane}
    (hw : w ∈ selectedCellChartImage periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n) :
    1 / 4 ≤ periodicOriginalSelectedJacobian hnonescape hne n w := by
  let z := periodicOriginalSelectedInverse hnonescape hne n w
  let s := (planeToPair z).1
  let h := (planeToPair z).2
  let D := periodicFrozenNormalProjectionNumerator s₀ s h
  let G := 1 + Real.sin (Real.pi * s₀) ^ 2
  have hh := originalSelected_sheetInverse_height_lt_one hnonescape hne n s₀ hcentre hw
  have hDpos := VPSP.N2PeriodicCanonicalChartDetGerm20260927.periodicOriginalSelected_frozenD_pos_of_sheet_centre
    hnonescape hne n s₀ hcentre hw
  have ha := Real.abs_sin_le_one (Real.pi * s₀)
  have hb := Real.abs_sin_le_one (Real.pi * s)
  have hDle : D ≤ 4 := by
    have hprod : Real.sin (Real.pi * s₀) * Real.sin (Real.pi * s) ≤ 1 := by
      have habs : |Real.sin (Real.pi * s₀) * Real.sin (Real.pi * s)| ≤ 1 := by
        rw [abs_mul]
        nlinarith [abs_nonneg (Real.sin (Real.pi * s₀)),
          abs_nonneg (Real.sin (Real.pi * s))]
      exact (le_abs_self _).trans habs
    unfold D periodicFrozenNormalProjectionNumerator
    nlinarith [(abs_lt.mp hh).1]
  have hGge : 1 ≤ G := by dsimp [G]; nlinarith [sq_nonneg (Real.sin (Real.pi * s₀))]
  have hJ := VPSP.N2PeriodicCanonicalChartDetGerm20260927.periodicOriginalSelectedJacobian_eq_G_div_D_of_sheet_centre
    hnonescape hne n s₀ hcentre hw
  change periodicOriginalSelectedJacobian hnonescape hne n w = G / D at hJ
  rw [hJ]
  apply (le_div_iff₀ hDpos).2
  nlinarith

/-- Every actual sheet-centred selected chart image, including low least-grid
indices, has a projected-Gq source-density charge with a universal q-dependent
constant. No enumeration-tail assumption appears. -/
theorem originalSelected_allSheet_projectedGq_le_actualCOVGaussian
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (s₀ : ℝ)
    (hcentre : (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 =
        pairToPlane (s₀, 0))
    {w : Plane}
    (hw : w ∈ selectedCellChartImage periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n) :
    closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
      periodicNSRSSkeleton_contDiff
      (pairToPlane ((planeToPair
        (periodicOriginalSelectedInverse hnonescape hne n w)).1, 0)) ≤
      (4 * ((1 + (108 : ℝ) ^ q + (54 : ℝ) ^ q + (162 : ℝ) ^ q) *
        Real.exp (1 / 2))) *
        (periodicOriginalSelectedJacobian hnonescape hne n w *
          periodicNSRSSkeleton.gaussianWeight
            (periodicOriginalSelectedInverse hnonescape hne n w)) := by
  let z := periodicOriginalSelectedInverse hnonescape hne n w
  let s := (planeToPair z).1
  let h := (planeToPair z).2
  let A : ℝ := 1 + (108 : ℝ) ^ q + (54 : ℝ) ^ q + (162 : ℝ) ^ q
  let J := periodicOriginalSelectedJacobian hnonescape hne n w
  let W := periodicNSRSSkeleton.gaussianWeight z
  have hh := originalSelected_sheetInverse_height_lt_one hnonescape hne n s₀ hcentre hw
  have hGq := periodicSheet_closedGridIntrinsicGq_le_gaussianEnvelope q s
  have hgauss := originalSelected_sheetGaussian_le_sourceGaussian s h hh
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hJW := originalSelected_sheetInverseJacobian_ge_quarter
    hnonescape hne n s₀ hcentre hw
  have hW : 0 ≤ W := by unfold W NSRSFibreSkeleton.gaussianWeight; positivity
  have hEW : 0 ≤ Real.exp (1 / 2) := Real.exp_nonneg _
  have hproj : closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
      periodicNSRSSkeleton_contDiff (pairToPlane (s, 0)) ≤
      (A * Real.exp (1 / 2)) * W := by
    have hupper : A * Real.exp (-(s ^ 2) / 2) ≤
        A * (Real.exp (1 / 2) * periodicGaussianPrior (s, h)) :=
      mul_le_mul_of_nonneg_left hgauss hA
    have hz : z = pairToPlane (s, h) := (pairToPlane_planeToPair z).symm
    change closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
      periodicNSRSSkeleton_contDiff (pairToPlane (s, 0)) ≤
        (A * Real.exp (1 / 2)) *
          periodicNSRSSkeleton.gaussianWeight z
    rw [hz, periodicNSRS_gaussianWeight_pairToPlane]
    calc
      _ ≤ A * Real.exp (-(s ^ 2) / 2) := by simpa [A, periodicSheetPoint] using hGq
      _ ≤ _ := by nlinarith [hupper]
  change _ ≤ (4 * (A * Real.exp (1 / 2))) * (J * W)
  have hscale : W ≤ 4 * (J * W) := by
    change (1 / 4 : ℝ) ≤ J at hJW
    nlinarith
  calc
    _ ≤ (A * Real.exp (1 / 2)) * W := hproj
    _ ≤ (4 * (A * Real.exp (1 / 2))) * (J * W) := by
      nlinarith [mul_nonneg hA hEW]


open scoped ENNReal
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.N2SelectedCellPhysicalInverseCOV20260926
open VPSP.N2SelectedCellIntegratedGaussian20260926
open VPSP.N2NearLevelCanonicalSubcellCOVAssembly20260926

/-- Integrated same-cell reverse Gq charge through the *actual* selected
inverse COV. The explicit `hFint` is the Bochner integrability of the genuine
COV density on this bounded image; it is not an occupancy or source-budget
hypothesis. No epsilon gain is claimed by this comparison alone. -/
theorem originalSelected_allSheet_projectedGq_lintegral_le_sourceLikelihood
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (s₀ : ℝ)
    (hcentre : (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 =
        pairToPlane (s₀, 0))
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
      ENNReal.ofReal ((4 : ℝ) *
        ((1 + (108 : ℝ) ^ q + (54 : ℝ) ^ q + (162 : ℝ) ^ q) *
          Real.exp (1 / 2))) *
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
  let K : ℝ := (4 : ℝ) *
    ((1 + (108 : ℝ) ^ q + (54 : ℝ) ^ q + (162 : ℝ) ^ q) * Real.exp (1 / 2))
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
    have hGq := originalSelected_allSheet_projectedGq_le_actualCOVGaussian
        q hnonescape hne n s₀ hcentre hw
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
          (((4 : ℝ) *
            ((1 + (108 : ℝ) ^ q + (54 : ℝ) ^ q + (162 : ℝ) ^ q) *
              Real.exp (1 / 2))) *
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


open VPSP.P2NSRSGaussianDensityPrior

/-- On each safe sheet-centred original selected cell, the projected-Gq
image charge is bounded by the genuine source likelihood of that same cell.
No epsilon factor has been gained here. -/
theorem periodicOriginalSelectedProjectedGqCharge_allSheet_le_cellLikelihood
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (s₀ : ℝ)
    (hcentre : (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 =
        pairToPlane (s₀, 0))
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    periodicOriginalSelectedProjectedGqCharge q hnonescape hne epsilon n ≤
      ENNReal.ofReal ((4 : ℝ) *
        ((1 + (108 : ℝ) ^ q + (54 : ℝ) ^ q + (162 : ℝ) ^ q) *
          Real.exp (1 / 2))) *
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
  have h := originalSelected_allSheet_projectedGq_lintegral_le_sourceLikelihood
    q hnonescape hne n s₀ hcentre prior epsilon hFint
  simpa only [periodicOriginalSelectedProjectedGqCharge, prior,
    standardGaussianDensityPriorCompatibility, gaussianDensityPriorCompatibility] using h


/-- Same-allocation countable charge on **any** safe sheet-centred subfamily.
The allocated source cells, unlike their local chart images, are disjoint.
The result keeps the full evidence on the right; its small-noise order is a
separate previously proved asymptotic statement. -/
theorem periodicOriginalSelectedProjectedGqCharge_sheetCentredFamily_le_evidence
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
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∑' i : S, periodicOriginalSelectedProjectedGqCharge q hnonescape hne epsilon i.1) ≤
      ENNReal.ofReal ((4 : ℝ) *
        ((1 + (108 : ℝ) ^ q + (54 : ℝ) ^ q + (162 : ℝ) ^ q) *
          Real.exp (1 / 2))) *
        ENNReal.ofReal
          (standardGaussianNormalizingConstant 2 * periodicEvidence epsilon) := by
  let μ : Measure Plane := gaussianDensityPrior periodicNSRSSkeleton
    (standardGaussianNormalizingConstant 2)
  let L : Plane → ℝ := residualGaussianLikelihood periodicNSRSSkeleton epsilon
  let C : ℕ → Set Plane := nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
  let K : ℝ≥0∞ := ENNReal.ofReal ((4 : ℝ) *
    ((1 + (108 : ℝ) ^ q + (54 : ℝ) ^ q + (162 : ℝ) ^ q) * Real.exp (1 / 2)))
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
    exact periodicOriginalSelectedProjectedGqCharge_allSheet_le_cellLikelihood
      q hnonescape hne i.1 (s₀ i) (hcentre i)
      hepsilon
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


/-- The literal set of all sheet-labelled indices of the *original*
disjointified canonical allocation. It is not a newly selected cover. -/
def originalSelectedSheetIndices
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) : Set ℕ :=
  {n | nearLevelCanonicalAllocationLabel periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n = Sum.inl ()}

/-- All original sheet-labelled selected cells, including the finite head and
cells with low least-grid indices, obey the same source-disjoint projected-Gq
charge. The `O(epsilon)` interpretation uses the already established full
evidence asymptotic; no epsilon factor is inserted by this theorem. -/
theorem periodicOriginalSelectedProjectedGqCharge_allSheetLabels_le_evidence
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∑' i : originalSelectedSheetIndices hnonescape hne,
      periodicOriginalSelectedProjectedGqCharge q hnonescape hne epsilon i.1) ≤
      ENNReal.ofReal ((4 : ℝ) *
        ((1 + (108 : ℝ) ^ q + (54 : ℝ) ^ q + (162 : ℝ) ^ q) *
          Real.exp (1 / 2))) *
        ENNReal.ofReal
          (standardGaussianNormalizingConstant 2 * periodicEvidence epsilon) := by
  let S := originalSelectedSheetIndices hnonescape hne
  let s₀ : S → ℝ := fun i => Classical.choose
    (originalSelected_sheetLabel_has_sheetCentre hnonescape hne i.1 i.2)
  have hcentre : ∀ i : S,
      (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne i.1).2 =
          pairToPlane (s₀ i, 0) := by
    intro i
    exact Classical.choose_spec
      (originalSelected_sheetLabel_has_sheetCentre hnonescape hne i.1 i.2)
  exact periodicOriginalSelectedProjectedGqCharge_sheetCentredFamily_le_evidence
    q hnonescape hne S s₀ hcentre hepsilon


end
end VPSP.N2PeriodicOriginalSelectedAllSheetGqSourceCharge20260927

#print axioms VPSP.N2PeriodicOriginalSelectedAllSheetGqSourceCharge20260927.originalSelected_sheetLabel_has_sheetCentre
#print axioms VPSP.N2PeriodicOriginalSelectedAllSheetGqSourceCharge20260927.originalSelected_radius_le_one
#print axioms VPSP.N2PeriodicOriginalSelectedAllSheetGqSourceCharge20260927.originalSelected_sheetInverse_height_lt_one

#print axioms VPSP.N2PeriodicOriginalSelectedAllSheetGqSourceCharge20260927.originalSelected_sheetGaussian_le_sourceGaussian
#print axioms VPSP.N2PeriodicOriginalSelectedAllSheetGqSourceCharge20260927.originalSelected_sheetInverseJacobian_ge_quarter
#print axioms VPSP.N2PeriodicOriginalSelectedAllSheetGqSourceCharge20260927.originalSelected_allSheet_projectedGq_le_actualCOVGaussian

#print axioms VPSP.N2PeriodicOriginalSelectedAllSheetGqSourceCharge20260927.originalSelected_allSheet_projectedGq_lintegral_le_sourceLikelihood

#print axioms VPSP.N2PeriodicOriginalSelectedAllSheetGqSourceCharge20260927.periodicOriginalSelectedProjectedGqCharge_allSheet_le_cellLikelihood

#print axioms VPSP.N2PeriodicOriginalSelectedAllSheetGqSourceCharge20260927.periodicOriginalSelectedProjectedGqCharge_sheetCentredFamily_le_evidence

#print axioms VPSP.N2PeriodicOriginalSelectedAllSheetGqSourceCharge20260927.periodicOriginalSelectedProjectedGqCharge_allSheetLabels_le_evidence
