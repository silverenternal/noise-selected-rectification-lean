import Research.NoiseSelectedRectification.N2ProfileClassRarePosteriorRate20260927

/-! Bounded-test atoms for the physical-plane posterior of a periodic
simple-root profile. The limit is supported on the sheet. -/

namespace VPSP.N3ProfileClassPhysicalPosteriorBL20260927

open Filter Topology MeasureTheory Set
open VPSP.P1PeriodicCleanFibreClass
open VPSP.N2ProfileClassSheetSecondOrder20260927
open VPSP.N2ProfileClassFGeometry20260927
open VPSP.P1PeriodicMixedCodimensionRescaledSheet
open VPSP.P1TwoVariableTubeJacobian
open VPSP.N2ProfileClassPhysicalCemetery20260927
open VPSP.N2ProfileClassFullEvidenceConsumer20260927
open VPSP.N2ProfileClassFullEvidenceFromGeometry20260927
open VPSP.N2ProfileClassIsolatedSeries20260927
open VPSP.N2ProfileClassTwoTermPositivity20260927
open VPSP.N2ProfileClassIsolatedAtoms20260927
open VPSP.N2ProfileRootBoxCountableReassembly20260927
open VPSP.N2ProfileClassRarePosteriorRate20260927
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.N2GenericRarePosteriorPhysicalAllocation20260927
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.P1PeriodicMixedCodimensionRescaledSheet

noncomputable section

def weightedSheetDensity (profile : PeriodicSimpleRootProfile)
    (test : ℝ × ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  sheetScaledDensity profile ε p * test (p.1, ε * p.2)

def weightedSheetLimit (profile : PeriodicSimpleRootProfile)
    (test : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  sheetLimit profile p * test (p.1, 0)

theorem weightedSheetDensity_tendsto
    (profile : PeriodicSimpleRootProfile) {test : ℝ × ℝ → ℝ}
    (htest : Continuous test) (p : ℝ × ℝ) :
    Tendsto (fun ε : ℝ => weightedSheetDensity profile test ε p)
      (𝓝[>] (0 : ℝ)) (𝓝 (weightedSheetLimit profile test p)) := by
  have hwindow : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), p ∈ sheetScaledWindow ε :=
    sheetScaledWindow_eventually p
  have hkernel : Tendsto (fun ε : ℝ => sheetScaledDensity profile ε p)
      (𝓝[>] (0 : ℝ)) (𝓝 (sheetLimit profile p)) := by
    have h := (show Continuous fun ε : ℝ => sheetScaledKernel profile ε p by
      unfold sheetScaledKernel
      have hg : Continuous profile.g := profile.contDiff_three.continuous
      fun_prop).continuousAt.tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)
    have heq : (fun ε : ℝ => sheetScaledDensity profile ε p) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun ε => sheetScaledKernel profile ε p) := by
      filter_upwards [hwindow] with ε hp
      simp [sheetScaledDensity, Set.indicator_of_mem hp]
    simpa [sheetLimit] using h.congr' heq.symm
  have htestlimit : Tendsto (fun ε : ℝ => test (p.1, ε * p.2))
      (𝓝[>] (0 : ℝ)) (𝓝 (test (p.1, 0))) := by
    apply htest.continuousAt.tendsto.comp
    have hmul : Tendsto (fun ε : ℝ => ε * p.2) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using ((tendsto_id : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ))).mono_right
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)).mul_const p.2
    simpa [nhds_prod_eq] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => p.1)
        (𝓝[>] (0 : ℝ)) (𝓝 p.1)).prodMk hmul
  exact hkernel.mul htestlimit

theorem weightedSheetDensity_integral_tendsto
    (profile : PeriodicSimpleRootProfile) {test : ℝ × ℝ → ℝ}
    (htest : Continuous test) (hbound : ∀ z, ‖test z‖ ≤ 1) :
    Tendsto (fun ε : ℝ => ∫ p : ℝ × ℝ,
      weightedSheetDensity profile test ε p ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, weightedSheetLimit profile test p ∂volume)) := by
  apply tendsto_integral_filter_of_dominated_convergence periodicSheetRescaledMajorant
  · filter_upwards with ε
    have hdensity : AEStronglyMeasurable (sheetScaledDensity profile ε) volume :=
      (integrable_sheetScaledDensity profile ε).aestronglyMeasurable
    have htestcont : Continuous fun p : ℝ × ℝ => test (p.1, ε * p.2) := by
      apply htest.comp
      fun_prop
    exact hdensity.mul htestcont.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ε => Filter.Eventually.of_forall fun p => by
      unfold weightedSheetDensity
      rw [norm_mul]
      have hdensity : ‖sheetScaledDensity profile ε p‖ ≤
          periodicSheetRescaledMajorant p := by
        rw [Real.norm_eq_abs, abs_of_nonneg]
        · by_cases hp : p ∈ sheetScaledWindow ε
          · simpa [sheetScaledDensity, Set.indicator_of_mem hp,
              periodicSheetRescaledMajorant] using
              sheetScaledKernel_le_gaussian profile (le_of_lt hp)
          · simp [sheetScaledDensity, Set.indicator_of_notMem hp]
            unfold periodicSheetRescaledMajorant
            positivity
        · unfold sheetScaledDensity sheetScaledKernel
          by_cases hp : p ∈ sheetScaledWindow ε
          · rw [Set.indicator_of_mem hp]
            positivity
          · simp [Set.indicator_of_notMem hp]
      exact (mul_le_mul hdensity (hbound _) (norm_nonneg _) (by
        unfold periodicSheetRescaledMajorant
        positivity)).trans (by simp)
  · exact integrable_sheet_gaussian_majorant
  · exact Filter.Eventually.of_forall (weightedSheetDensity_tendsto profile htest)

theorem physicalSheetWeightedMass_eq_scaled
    (profile : PeriodicSimpleRootProfile) (test : ℝ × ℝ → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    (∫ z in profileOpenSheetTube,
      profilePhysicalDensity profile ε z * test z ∂volume) =
      ε * ∫ p : ℝ × ℝ, weightedSheetDensity profile test ε p ∂volume := by
  have hwindow : MeasurableSet (sheetScaledWindow ε) := by
    unfold sheetScaledWindow
    exact measurableSet_lt (by fun_prop :
      Measurable fun p : ℝ × ℝ => |ε * p.2|) measurable_const
  have hchange := integralOn_image_eq_integralOn_abs_det_fderiv_mul
    (periodicSheetRescaling ε) (fun _ => periodicSheetRescalingDerivative ε)
    (sheetScaledWindow ε) hwindow
    (fun p _ => (hasFDerivAt_periodicSheetRescaling ε p).hasFDerivWithinAt)
    ((periodicSheetRescaling_bijective (ne_of_gt hε)).injective.injOn)
    (fun z => profilePhysicalDensity profile ε z * test z)
  rw [periodicSheetRescaling_image_open_window (ne_of_gt hε)] at hchange
  calc
    (∫ z in profileOpenSheetTube,
      profilePhysicalDensity profile ε z * test z ∂volume) =
        ∫ p in sheetScaledWindow ε,
          |(periodicSheetRescalingDerivative ε).det| *
            (profilePhysicalDensity profile ε (periodicSheetRescaling ε p) *
              test (periodicSheetRescaling ε p)) ∂volume := hchange
    _ = ∫ p in sheetScaledWindow ε,
          ε * (sheetScaledKernel profile ε p * test (p.1, ε * p.2)) ∂volume := by
      apply setIntegral_congr_fun hwindow
      intro p _
      dsimp
      rw [periodicSheetRescalingDerivative_det, abs_of_pos hε,
        profilePhysicalDensity_sheet_scaled profile (ne_of_gt hε)]
      rfl
    _ = ε * ∫ p : ℝ × ℝ, weightedSheetDensity profile test ε p ∂volume := by
      rw [integral_const_mul]
      congr 1
      unfold weightedSheetDensity sheetScaledDensity
      rw [← integral_indicator hwindow]
      congr 1
      funext p
      by_cases hp : p ∈ sheetScaledWindow ε
      · simp [Set.indicator_of_mem hp]
      · simp [Set.indicator_of_notMem hp]

theorem integrable_profileClassDensity_mul_test
    (profile : PeriodicSimpleRootProfile) (ε : ℝ)
    {test : ℝ × ℝ → ℝ} (htest : Continuous test)
    (hbound : ∀ z, ‖test z‖ ≤ 1) :
    Integrable (fun z => profileClassDensity profile ε z * test z) volume := by
  refine (integrable_profileClassDensity profile ε).mono' ?_ ?_
  · have hdensity : Continuous (profileClassDensity profile ε) := by
      unfold profileClassDensity PeriodicSimpleRootProfile.energy
        PeriodicSimpleRootProfile.forward
        VPSP.P2ProfileGaussianDensity.gaussianPrior
      have hg : Continuous profile.g := profile.contDiff_three.continuous
      fun_prop
    exact (hdensity.mul htest).aestronglyMeasurable
  · filter_upwards with z
    rw [norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (profileClassDensity_nonneg profile ε z)]
    exact mul_le_of_le_one_right
      (profileClassDensity_nonneg profile ε z) (hbound z)

theorem norm_weighted_setIntegral_le_mass
    (profile : PeriodicSimpleRootProfile) (ε : ℝ)
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S)
    {test : ℝ × ℝ → ℝ} (htest : Continuous test)
    (hbound : ∀ z, ‖test z‖ ≤ 1) :
    ‖∫ z in S, profileClassDensity profile ε z * test z ∂volume‖ ≤
      ∫ z in S, profileClassDensity profile ε z ∂volume := by
  calc
    ‖∫ z in S, profileClassDensity profile ε z * test z ∂volume‖ ≤
        ∫ z in S, ‖profileClassDensity profile ε z * test z‖ ∂volume :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z in S, profileClassDensity profile ε z ∂volume := by
      apply setIntegral_mono_on
        ((integrable_profileClassDensity_mul_test profile ε htest hbound).norm.integrableOn)
        (integrable_profileClassDensity profile ε).integrableOn hS
      intro z _
      rw [norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (profileClassDensity_nonneg profile ε z)]
      exact mul_le_of_le_one_right
        (profileClassDensity_nonneg profile ε z) (hbound z)

theorem profileClass_weighted_integral_eq_threePieces
    (profile : PeriodicSimpleRootProfile) {ρ ε : ℝ}
    (hρ : ρ ≤ 1 / 4) {test : ℝ × ℝ → ℝ}
    (htest : Continuous test) (hbound : ∀ z, ‖test z‖ ≤ 1) :
    (∫ z : ℝ × ℝ, profileClassDensity profile ε z * test z ∂volume) =
      (∫ z in profileClassSheetStrip,
        profileClassDensity profile ε z * test z ∂volume) +
      (∫ z in ⋃ r : profile.roots, ⋃ n : ℤ,
        profileClassRootBox profile ρ r n,
        profileClassDensity profile ε z * test z ∂volume) +
      (∫ z in (profileClassPhysicalRegion profile ρ)ᶜ,
        profileClassDensity profile ε z * test z ∂volume) := by
  let roots : Set (ℝ × ℝ) := ⋃ r : profile.roots, ⋃ n : ℤ,
    profileClassRootBox profile ρ r n
  let region := profileClassPhysicalRegion profile ρ
  have hroots : MeasurableSet roots := by
    dsimp [roots]
    exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun n =>
      measurableSet_profileClassRootBox profile ρ r n
  have hregion : region = profileClassSheetStrip ∪ roots := rfl
  have hregionM : MeasurableSet region :=
    measurableSet_profileClassPhysicalRegion profile ρ
  have hdisjoint : Disjoint profileClassSheetStrip roots :=
    profileClassSheetStrip_disjoint_rootUnion profile hρ
  have hint := integrable_profileClassDensity_mul_test profile ε htest hbound
  have htwo := MeasureTheory.setIntegral_union hdisjoint hroots
    hint.integrableOn hint.integrableOn
  have hthree := MeasureTheory.integral_add_compl hregionM hint
  calc
    (∫ z : ℝ × ℝ, profileClassDensity profile ε z * test z ∂volume) =
        (∫ z in region, profileClassDensity profile ε z * test z ∂volume) +
        (∫ z in regionᶜ, profileClassDensity profile ε z * test z ∂volume) :=
      hthree.symm
    _ = (∫ z in profileClassSheetStrip,
          profileClassDensity profile ε z * test z ∂volume) +
        (∫ z in roots, profileClassDensity profile ε z * test z ∂volume) +
        (∫ z in regionᶜ, profileClassDensity profile ε z * test z ∂volume) := by
      rw [hregion, htwo]
    _ = _ := rfl

theorem firstOrder_zero_of_secondOrder {mass : ℝ → ℝ} {A : ℝ}
    (h : Tendsto (fun ε : ℝ => mass ε / ε ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 A)) :
    Tendsto (fun ε : ℝ => mass ε / ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_right inf_le_left
  have hprod := hε.mul h
  have heq : (fun ε : ℝ => ε * (mass ε / ε ^ 2)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ => mass ε / ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε hεpos
    change 0 < ε at hεpos
    field_simp [ne_of_gt hεpos]
  simpa only [zero_mul] using hprod.congr' heq

theorem profileClassPhysicalSheetWeightedMass_firstOrder
    (profile : PeriodicSimpleRootProfile) {test : ℝ × ℝ → ℝ}
    (htest : Continuous test) (hbound : ∀ z, ‖test z‖ ≤ 1) :
    Tendsto (fun ε : ℝ =>
      (standardGaussianNormalizingConstant 2 *
        ∫ z in profileClassSheetStrip,
          profileClassDensity profile ε z * test z ∂volume) / ε)
      (𝓝[>] (0 : ℝ))
      (𝓝 (standardGaussianNormalizingConstant 2 *
        ∫ p : ℝ × ℝ, weightedSheetLimit profile test p ∂volume)) := by
  have hDCT := (weightedSheetDensity_integral_tendsto profile htest hbound).const_mul
    (standardGaussianNormalizingConstant 2)
  have heq : (fun ε : ℝ =>
      (standardGaussianNormalizingConstant 2 *
        ∫ z in profileClassSheetStrip,
          profileClassDensity profile ε z * test z ∂volume) / ε) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε => standardGaussianNormalizingConstant 2 *
        ∫ p : ℝ × ℝ, weightedSheetDensity profile test ε p ∂volume) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    change 0 < ε at hε
    have hdensity : ∀ z : ℝ × ℝ,
        profileClassDensity profile ε z = profilePhysicalDensity profile ε z := by
      intro z
      unfold profileClassDensity profilePhysicalDensity
        VPSP.P2ProfileGaussianDensity.gaussianPrior
      congr 1
      ring
    simp only [hdensity]
    change (standardGaussianNormalizingConstant 2 *
      ∫ z in profileOpenSheetTube,
        profilePhysicalDensity profile ε z * test z ∂volume) / ε = _
    rw [physicalSheetWeightedMass_eq_scaled profile test hε]
    field_simp [ne_of_gt hε]
  exact hDCT.congr' heq.symm

theorem weightedRegion_firstOrder_zero_of_mass_secondOrder
    (profile : PeriodicSimpleRootProfile) (S : Set (ℝ × ℝ))
    (hS : MeasurableSet S) {test : ℝ × ℝ → ℝ}
    (htest : Continuous test) (hbound : ∀ z, ‖test z‖ ≤ 1)
    {A : ℝ}
    (hmass : Tendsto (fun ε : ℝ =>
      (standardGaussianNormalizingConstant 2 *
        ∫ z in S, profileClassDensity profile ε z ∂volume) / ε ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 A)) :
    Tendsto (fun ε : ℝ =>
      (standardGaussianNormalizingConstant 2 *
        ∫ z in S, profileClassDensity profile ε z * test z ∂volume) / ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hmassone := firstOrder_zero_of_secondOrder hmass
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    hmassone
  · exact Filter.Eventually.of_forall fun ε => norm_nonneg _
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    change 0 < ε at hε
    rw [norm_div, norm_mul]
    simp only [Real.norm_eq_abs, abs_of_pos hε,
      abs_of_pos (standardGaussianNormalizingConstant_pos 2)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (norm_weighted_setIntegral_le_mass profile ε S hS htest hbound)
        (standardGaussianNormalizingConstant_pos 2).le) hε.le

theorem profileClassWeightedNumerator_firstOrder_of_rootLimit
    (profile : PeriodicSimpleRootProfile) {ρ A : ℝ}
    (hρ : 0 < ρ) (hρupper : ρ ≤ 1 / 4)
    (hroot : Tendsto (fun ε : ℝ =>
      profileClassPhysicalRootUnionMass profile ρ ε / ε ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 A))
    {test : ℝ × ℝ → ℝ} (htest : Continuous test)
    (hbound : ∀ z, ‖test z‖ ≤ 1) :
    Tendsto (fun ε : ℝ =>
      (standardGaussianNormalizingConstant 2 *
        ∫ z : ℝ × ℝ,
          profileClassDensity profile ε z * test z ∂volume) / ε)
      (𝓝[>] (0 : ℝ))
      (𝓝 (standardGaussianNormalizingConstant 2 *
        ∫ p : ℝ × ℝ, weightedSheetLimit profile test p ∂volume)) := by
  have hsheet := profileClassPhysicalSheetWeightedMass_firstOrder profile htest hbound
  have hrootweighted := weightedRegion_firstOrder_zero_of_mass_secondOrder
    profile (⋃ r : profile.roots, ⋃ n : ℤ,
      profileClassRootBox profile ρ r n)
    (MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun n =>
      measurableSet_profileClassRootBox profile ρ r n)
    htest hbound hroot
  have hcem := profileClassPhysicalCemeteryMass_secondOrder_tendsto_zero profile hρ
  have hcemweighted := weightedRegion_firstOrder_zero_of_mass_secondOrder
    profile (profileClassPhysicalRegion profile ρ)ᶜ
    (measurableSet_profileClassPhysicalRegion profile ρ).compl
    htest hbound hcem
  have hsum := (hsheet.add hrootweighted).add hcemweighted
  have heq : (fun ε : ℝ =>
      (standardGaussianNormalizingConstant 2 *
        ∫ z : ℝ × ℝ,
          profileClassDensity profile ε z * test z ∂volume) / ε) =
      (fun ε =>
        (standardGaussianNormalizingConstant 2 *
          ∫ z in profileClassSheetStrip,
            profileClassDensity profile ε z * test z ∂volume) / ε +
        (standardGaussianNormalizingConstant 2 *
          ∫ z in ⋃ r : profile.roots, ⋃ n : ℤ,
            profileClassRootBox profile ρ r n,
            profileClassDensity profile ε z * test z ∂volume) / ε +
        (standardGaussianNormalizingConstant 2 *
          ∫ z in (profileClassPhysicalRegion profile ρ)ᶜ,
            profileClassDensity profile ε z * test z ∂volume) / ε) := by
    funext ε
    rw [profileClass_weighted_integral_eq_threePieces profile hρupper htest hbound]
    ring
  rw [heq]
  simpa using hsum

/-- The expectation of an observable under the actual whole-plane
Gaussian-prior posterior. -/
def profileClassPhysicalPosteriorExpectation
    (profile : PeriodicSimpleRootProfile) (ε : ℝ)
    (test : ℝ × ℝ → ℝ) : ℝ :=
  (∫ z : ℝ × ℝ, profileClassDensity profile ε z * test z ∂volume) /
    (∫ z : ℝ × ℝ, profileClassDensity profile ε z ∂volume)

theorem profileClassPhysicalPosteriorExpectation_normalized
    (profile : PeriodicSimpleRootProfile) (ε : ℝ)
    (test : ℝ × ℝ → ℝ) :
    profileClassPhysicalPosteriorExpectation profile ε test =
      (standardGaussianNormalizingConstant 2 *
        ∫ z : ℝ × ℝ, profileClassDensity profile ε z * test z ∂volume) /
        profileClassFullEvidence profile ε := by
  unfold profileClassPhysicalPosteriorExpectation profileClassFullEvidence
  have hC : standardGaussianNormalizingConstant 2 ≠ 0 :=
    ne_of_gt (standardGaussianNormalizingConstant_pos 2)
  by_cases hI : (∫ z : ℝ × ℝ, profileClassDensity profile ε z ∂volume) = 0
  · simp [hI]
  · field_simp

theorem profileClassFullEvidence_firstOrder
    (profile : PeriodicSimpleRootProfile) :
    Tendsto (fun ε : ℝ => profileClassFullEvidence profile ε / ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (profileSheetFirstCoefficient profile)) := by
  have htwo := (profileClassFullEvidence_unconditional_twoTerm profile).2
  simpa only [pow_one] using
    leadingEvidence_of_twoTerm 1
      (profileClassFullEvidence profile)
      (profileSheetFirstCoefficient profile)
      (∑' i : RootLabel profile, isolatedCellCoefficient profile i)
      (by simpa only [pow_one, one_add_one_eq_two] using htwo)

/-- Full physical-plane weak law for every unit-bounded continuous test,
and hence every unit bounded-Lipschitz test. This is a profile-class law;
no generic selected-allocation hypothesis is inferred. -/
theorem profileClassPhysicalPosterior_boundedContinuous_limit
    (profile : PeriodicSimpleRootProfile)
    {test : ℝ × ℝ → ℝ} (htest : Continuous test)
    (hbound : ∀ z, ‖test z‖ ≤ 1) :
    Tendsto (fun ε : ℝ =>
      profileClassPhysicalPosteriorExpectation profile ε test)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((standardGaussianNormalizingConstant 2 *
        ∫ p : ℝ × ℝ, weightedSheetLimit profile test p ∂volume) /
        profileSheetFirstCoefficient profile)) := by
  obtain ⟨ρ, hρ, hρquarter, hroot⟩ :=
    exists_profileClassPhysicalRootUnionMass_secondOrder_limit profile
  have hnum := profileClassWeightedNumerator_firstOrder_of_rootLimit
    profile hρ hρquarter.le hroot htest hbound
  have hden := profileClassFullEvidence_firstOrder profile
  have hratio := hnum.div hden (ne_of_gt (profileSheetFirstCoefficient_pos profile))
  have heq : (fun ε : ℝ =>
      profileClassPhysicalPosteriorExpectation profile ε test) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε =>
        ((standardGaussianNormalizingConstant 2 *
          ∫ z : ℝ × ℝ, profileClassDensity profile ε z * test z ∂volume) / ε) /
        (profileClassFullEvidence profile ε / ε)) := by
    filter_upwards [self_mem_nhdsWithin,
      profileClassFullEvidence_eventually_pos profile] with ε hε hE
    change 0 < ε at hε
    rw [profileClassPhysicalPosteriorExpectation_normalized]
    field_simp [ne_of_gt hε, ne_of_gt hE]
  exact hratio.congr' heq.symm

theorem profileClassPhysicalPosterior_unitBL_limit
    (profile : PeriodicSimpleRootProfile)
    {test : ℝ × ℝ → ℝ} (htest : IsUnitBoundedLipschitz test) :
    Tendsto (fun ε : ℝ =>
      profileClassPhysicalPosteriorExpectation profile ε test)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((standardGaussianNormalizingConstant 2 *
        ∫ p : ℝ × ℝ, weightedSheetLimit profile test p ∂volume) /
        profileSheetFirstCoefficient profile)) :=
  profileClassPhysicalPosterior_boundedContinuous_limit profile
    htest.2.continuous htest.1

/-- The limiting sheet functional has total mass exactly one. -/
theorem profileClassPhysicalPosterior_limit_one
    (profile : PeriodicSimpleRootProfile) :
    (standardGaussianNormalizingConstant 2 *
      ∫ p : ℝ × ℝ,
        weightedSheetLimit profile (fun _ => (1 : ℝ)) p ∂volume) /
      profileSheetFirstCoefficient profile = 1 := by
  have hL : profileSheetFirstCoefficient profile ≠ 0 :=
    ne_of_gt (profileSheetFirstCoefficient_pos profile)
  unfold weightedSheetLimit profileSheetFirstCoefficient
  simp only [mul_one]
  exact div_self hL

/-- The actual posterior sends the constant-one observable to the
constant-one limiting expectation. -/
theorem profileClassPhysicalPosterior_one_tendsto
    (profile : PeriodicSimpleRootProfile) :
    Tendsto (fun ε : ℝ =>
      profileClassPhysicalPosteriorExpectation profile ε
        (fun _ => (1 : ℝ)))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  simpa [profileClassPhysicalPosterior_limit_one profile] using
    (profileClassPhysicalPosterior_boundedContinuous_limit profile
      (test := fun _ : ℝ × ℝ => (1 : ℝ))
      continuous_const (by intro z; norm_num))

/-- The unnormalized one-dimensional tangential density obtained by
integrating the normal Gaussian direction. -/
def profileSheetTangentialDensity (profile : PeriodicSimpleRootProfile)
    (s : ℝ) : ℝ :=
  standardGaussianNormalizingConstant 2 *
    Real.exp (-(s ^ 2) / 2) *
      Real.sqrt (Real.pi / ((profile.g s ^ 2 + 1) / 2))

theorem profileSheetTangentialDensity_explicit
    (profile : PeriodicSimpleRootProfile) (s : ℝ) :
    profileSheetTangentialDensity profile s =
      Real.exp (-(s ^ 2) / 2) /
        (Real.sqrt (2 * Real.pi) * Real.sqrt (1 + profile.g s ^ 2)) := by
  let a : ℝ := 1 + profile.g s ^ 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hr : 0 ≤ Real.pi / (a / 2) := by positivity
  have ht : 0 ≤ (2 * Real.pi : ℝ) := by positivity
  have hR : 0 ≤ Real.sqrt (Real.pi / (a / 2)) := Real.sqrt_nonneg _
  have hT : 0 ≤ Real.sqrt (2 * Real.pi) * Real.sqrt a := by positivity
  have hsq :
      (Real.sqrt (Real.pi / (a / 2)) *
        (Real.sqrt (2 * Real.pi) * Real.sqrt a)) ^ 2 =
        (2 * Real.pi) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hr,
      Real.sq_sqrt ht, Real.sq_sqrt ha.le]
    field_simp [ne_of_gt ha]
  have hproduct :
      Real.sqrt (Real.pi / (a / 2)) *
        (Real.sqrt (2 * Real.pi) * Real.sqrt a) = 2 * Real.pi := by
    nlinarith [mul_nonneg hR hT]
  have hC : standardGaussianNormalizingConstant 2 = (2 * Real.pi)⁻¹ := by
    simp [standardGaussianNormalizingConstant]
  have hTpos : 0 < Real.sqrt (2 * Real.pi) * Real.sqrt a := by positivity
  unfold profileSheetTangentialDensity
  rw [hC]
  rw [show profile.g s ^ 2 + 1 = a by dsimp [a]; ring,
    show 1 + profile.g s ^ 2 = a by rfl]
  change (2 * Real.pi)⁻¹ * Real.exp (-(s ^ 2) / 2) *
    Real.sqrt (Real.pi / (a / 2)) =
      Real.exp (-(s ^ 2) / 2) /
        (Real.sqrt (2 * Real.pi) * Real.sqrt a)
  apply (eq_div_iff (ne_of_gt hTpos)).mpr
  rw [mul_assoc, hproduct]
  field_simp [ne_of_gt hpi]

theorem integrable_weightedSheetLimit
    (profile : PeriodicSimpleRootProfile) {test : ℝ × ℝ → ℝ}
    (htest : Continuous test) (hbound : ∀ z, ‖test z‖ ≤ 1) :
    Integrable (weightedSheetLimit profile test) volume := by
  refine (integrable_sheetLimit profile).mono' ?_ ?_
  · unfold weightedSheetLimit
    have hlimit : Continuous (sheetLimit profile) := by
      rw [show sheetLimit profile = fun p : ℝ × ℝ =>
        Real.exp (-(p.1 ^ 2) / 2) *
          Real.exp (-(p.2 ^ 2 * (profile.g p.1 ^ 2 + 1)) / 2) from
        funext (sheetLimit_explicit profile)]
      have hg : Continuous profile.g := profile.contDiff_three.continuous
      fun_prop
    exact (hlimit.mul (htest.comp (by fun_prop :
      Continuous fun p : ℝ × ℝ => (p.1, (0 : ℝ))))).aestronglyMeasurable
  · filter_upwards with p
    rw [weightedSheetLimit, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (sheetLimit_nonneg_le_gaussian profile p).1]
    exact mul_le_of_le_one_right
      (sheetLimit_nonneg_le_gaussian profile p).1 (hbound _)

/-- Fubini identifies the physical-sheet limit with a named
one-dimensional density on the zero fibre. -/
theorem profileSheetLimit_eq_tangentialIntegral
    (profile : PeriodicSimpleRootProfile) {test : ℝ × ℝ → ℝ}
    (htest : Continuous test) (hbound : ∀ z, ‖test z‖ ≤ 1) :
    standardGaussianNormalizingConstant 2 *
      ∫ p : ℝ × ℝ, weightedSheetLimit profile test p ∂volume =
        ∫ s : ℝ, profileSheetTangentialDensity profile s * test (s, 0) ∂volume := by
  have hint := integrable_weightedSheetLimit profile htest hbound
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod (weightedSheetLimit profile test) hint]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  have hb : 0 < (profile.g s ^ 2 + 1) / 2 := by positivity
  have hinner :
      (∫ u : ℝ, sheetLimit profile (s, u) ∂volume) =
        Real.exp (-(s ^ 2) / 2) *
          Real.sqrt (Real.pi / ((profile.g s ^ 2 + 1) / 2)) := by
    simp_rw [sheetLimit_explicit]
    rw [integral_const_mul]
    have heq : (fun u : ℝ =>
        Real.exp (-(u ^ 2 * (profile.g s ^ 2 + 1)) / 2)) =
        (fun u => Real.exp (-((profile.g s ^ 2 + 1) / 2) * u ^ 2)) := by
      funext u
      congr 1
      ring
    rw [heq, integral_gaussian]
  have hpoint : (fun u : ℝ => weightedSheetLimit profile test (s, u)) =
      (fun u => sheetLimit profile (s, u) * test (s, 0)) := rfl
  rw [hpoint, integral_mul_const, hinner]
  unfold profileSheetTangentialDensity
  ring

theorem profileSheetTangentialDensity_integral_eq_coefficient
    (profile : PeriodicSimpleRootProfile) :
    (∫ s : ℝ, profileSheetTangentialDensity profile s ∂volume) =
      profileSheetFirstCoefficient profile := by
  have h := profileSheetLimit_eq_tangentialIntegral profile
    (test := fun _ : ℝ × ℝ => (1 : ℝ)) continuous_const
    (by intro z; norm_num)
  simpa [weightedSheetLimit, profileSheetFirstCoefficient] using h.symm

def profileSheetProbabilityDensity (profile : PeriodicSimpleRootProfile)
    (s : ℝ) : ℝ :=
  profileSheetTangentialDensity profile s / profileSheetFirstCoefficient profile

theorem profileSheetProbabilityDensity_explicit
    (profile : PeriodicSimpleRootProfile) (s : ℝ) :
    profileSheetProbabilityDensity profile s =
      Real.exp (-(s ^ 2) / 2) /
        (Real.sqrt (2 * Real.pi) * profileSheetFirstCoefficient profile *
          Real.sqrt (1 + profile.g s ^ 2)) := by
  rw [profileSheetProbabilityDensity, profileSheetTangentialDensity_explicit]
  ring

theorem profileSheetProbabilityDensity_integral_one
    (profile : PeriodicSimpleRootProfile) :
    (∫ s : ℝ, profileSheetProbabilityDensity profile s ∂volume) = 1 := by
  simp [profileSheetProbabilityDensity, div_eq_mul_inv, integral_mul_const,
    profileSheetTangentialDensity_integral_eq_coefficient,
    ne_of_gt (profileSheetFirstCoefficient_pos profile)]

theorem profileSheetLimit_eq_probabilityDensityExpectation
    (profile : PeriodicSimpleRootProfile) {test : ℝ × ℝ → ℝ}
    (htest : Continuous test) (hbound : ∀ z, ‖test z‖ ≤ 1) :
    (standardGaussianNormalizingConstant 2 *
      ∫ p : ℝ × ℝ, weightedSheetLimit profile test p ∂volume) /
        profileSheetFirstCoefficient profile =
      ∫ s : ℝ, profileSheetProbabilityDensity profile s * test (s, 0) ∂volume := by
  rw [profileSheetLimit_eq_tangentialIntegral profile htest hbound]
  rw [div_eq_mul_inv, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with s
  unfold profileSheetProbabilityDensity
  ring

theorem profileClassPhysicalPosterior_unitBL_density_limit
    (profile : PeriodicSimpleRootProfile)
    {test : ℝ × ℝ → ℝ} (htest : IsUnitBoundedLipschitz test) :
    Tendsto (fun ε : ℝ =>
      profileClassPhysicalPosteriorExpectation profile ε test)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ s : ℝ,
        profileSheetProbabilityDensity profile s * test (s, 0) ∂volume)) := by
  rw [← profileSheetLimit_eq_probabilityDensityExpectation profile
    htest.2.continuous htest.1]
  exact profileClassPhysicalPosterior_unitBL_limit profile htest

#print axioms VPSP.N3ProfileClassPhysicalPosteriorBL20260927.profileClassPhysicalPosterior_unitBL_limit
#print axioms VPSP.N3ProfileClassPhysicalPosteriorBL20260927.profileClassPhysicalPosterior_unitBL_density_limit
#print axioms VPSP.N3ProfileClassPhysicalPosteriorBL20260927.profileSheetProbabilityDensity_integral_one

end
end VPSP.N3ProfileClassPhysicalPosteriorBL20260927
