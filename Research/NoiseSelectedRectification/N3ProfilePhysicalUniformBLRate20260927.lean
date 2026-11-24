import Research.NoiseSelectedRectification.N3ProfilePhysicalSharpBLWitness20260927

/-! Uniform bounded-Lipschitz rate for the actual full-plane posterior of a
periodic simple-root profile. The proof uses literal physical sheet/root/
cemetery regions and constants independent of the test. -/

namespace VPSP.N3ProfilePhysicalUniformBLRate20260927

open Filter Topology MeasureTheory Set
open VPSP.P1PeriodicCleanFibreClass
open VPSP.N2ProfileClassSheetSecondOrder20260927
open VPSP.N2PeriodicExplicitSheetSecondOrderAtoms20260927
open VPSP.P1PeriodicMixedCodimensionRescaledSheet
open VPSP.N2ProfileClassFGeometry20260927
open VPSP.N2ProfileClassFullEvidenceConsumer20260927
open VPSP.N2ProfileClassTwoTermPositivity20260927
open VPSP.N2ProfileClassFullEvidenceFromGeometry20260927
open VPSP.N2ProfileClassIsolatedSeries20260927
open VPSP.N2ProfileRootBoxCountableReassembly20260927
open VPSP.N2ProfileClassPhysicalCemetery20260927
open VPSP.N3ProfileClassPhysicalPosteriorBL20260927
open VPSP.N3ProfileWeightedSheetDifferenceQuotient20260927
open VPSP.N3ProfileWeightedPhysicalTwoTerm20260927
open VPSP.N3ProfilePhysicalSharpBLWitness20260927
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.P2NSRSGaussianDensityPrior

noncomputable section

def uniformSheetQuotientIntegral : ℝ :=
  ∫ p : ℝ × ℝ, sheetQuotientMajorant p ∂volume

theorem uniformSheetQuotientIntegral_nonneg : 0 ≤ uniformSheetQuotientIntegral := by
  unfold uniformSheetQuotientIntegral
  apply integral_nonneg
  intro p
  rw [sheetQuotientMajorant_eq]
  apply mul_nonneg
  · positivity
  · unfold periodicSheetRescaledMajorant
    positivity

theorem unitBL_normal_lipschitz
    {test : ℝ × ℝ → ℝ} (htest : IsUnitBoundedLipschitz test)
    (s h : ℝ) :
    |test (s, h) - test (s, 0)| ≤ |h| := by
  have h := htest.2.dist_le_mul (s, h) (s, 0)
  simpa only [NNReal.coe_one, one_mul, Real.dist_eq,
    dist_prod_same_left, sub_zero] using h

theorem weightedSheetQuotient_integral_uniform_bound
    (profile : PeriodicSimpleRootProfile)
    {test : ℝ × ℝ → ℝ} (htest : IsUnitBoundedLipschitz test)
    {ε : ℝ} (hε : 0 < ε) (hεone : ε ≤ 1) :
    ‖∫ p : ℝ × ℝ,
      weightedProfileSheetDifferenceQuotient profile test ε p ∂volume‖ ≤
      2 * uniformSheetQuotientIntegral := by
  have hpoint : ∀ p : ℝ × ℝ,
      ‖weightedProfileSheetDifferenceQuotient profile test ε p‖ ≤
        2 * sheetQuotientMajorant p := by
    intro p
    convert weightedProfileSheetDifferenceQuotient_le_majorant
      profile test (M := 1) (D := 1) (by norm_num)
      (by intro z; simpa only [Real.norm_eq_abs] using htest.1 z)
      (by intro s h; simpa using unitBL_normal_lipschitz htest s h)
      hε hεone p using 1
    ring
  have h := norm_integral_le_of_norm_le
    (integrable_sheetQuotientMajorant.const_mul 2)
    (Filter.Eventually.of_forall hpoint)
  simpa [uniformSheetQuotientIntegral, integral_const_mul] using h

theorem physicalSheetWeighted_uniform_secondOrder_bound
    (profile : PeriodicSimpleRootProfile)
    {test : ℝ × ℝ → ℝ} (htest : IsUnitBoundedLipschitz test)
    {ε : ℝ} (hε : 0 < ε) (hεone : ε ≤ 1) :
    |standardGaussianNormalizingConstant 2 *
        ∫ z in profileClassSheetStrip,
          profileClassDensity profile ε z * test z ∂volume -
      ε * sheetWeightedCoefficient profile test| ≤
      (2 * standardGaussianNormalizingConstant 2 *
        uniformSheetQuotientIntegral) * ε ^ 2 := by
  have htestcont := htest.2.continuous
  have hintScaled : Integrable (weightedSheetDensity profile test ε) volume := by
    unfold weightedSheetDensity
    apply (integrable_sheetScaledDensity profile ε).mul_bdd
    · have hc : Continuous (fun p : ℝ × ℝ => test (p.1, ε * p.2)) := by
        apply htestcont.comp
        fun_prop
      exact hc.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun p => htest.1 _
  have hintLimit : Integrable (weightedSheetLimit profile test) volume := by
    unfold weightedSheetLimit
    apply (integrable_sheetLimit profile).mul_bdd
    · have hc : Continuous (fun p : ℝ × ℝ => test (p.1, 0)) := by
        apply htestcont.comp
        fun_prop
      exact hc.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun p => htest.1 _
  have hqint : (∫ p : ℝ × ℝ,
      weightedProfileSheetDifferenceQuotient profile test ε p ∂volume) =
      ((∫ p : ℝ × ℝ, weightedSheetDensity profile test ε p ∂volume) -
        ∫ p : ℝ × ℝ, weightedSheetLimit profile test p ∂volume) / ε := by
    have hpoint : (fun p : ℝ × ℝ =>
        weightedProfileSheetDifferenceQuotient profile test ε p) =
        fun p => (weightedSheetDensity profile test ε p -
          weightedSheetLimit profile test p) / ε := by
      funext p
      rw [weightedProfileSheetDifferenceQuotient_eq_weighted_sub
        profile test (ne_of_gt hε) p]
      rfl
    rw [hpoint, integral_div, integral_sub hintScaled hintLimit]
  have hmass : (standardGaussianNormalizingConstant 2 *
      ∫ z in profileClassSheetStrip,
        profileClassDensity profile ε z * test z ∂volume -
      ε * sheetWeightedCoefficient profile test) =
      ε ^ 2 * standardGaussianNormalizingConstant 2 *
        ∫ p : ℝ × ℝ,
          weightedProfileSheetDifferenceQuotient profile test ε p ∂volume := by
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
          profilePhysicalDensity profile ε z * test z ∂volume -
        ε * sheetWeightedCoefficient profile test) = _
    rw [physicalSheetWeightedMass_eq_scaled profile test hε]
    unfold sheetWeightedCoefficient
    rw [hqint]
    field_simp [ne_of_gt hε]
  rw [hmass, abs_mul, abs_mul]
  have hC : 0 ≤ standardGaussianNormalizingConstant 2 :=
    (standardGaussianNormalizingConstant_pos 2).le
  have hq := weightedSheetQuotient_integral_uniform_bound profile htest hε hεone
  rw [abs_of_nonneg (sq_nonneg ε), abs_of_nonneg hC]
  rw [Real.norm_eq_abs] at hq
  have hmul := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ ε ^ 2 *
    standardGaussianNormalizingConstant 2)
  nlinarith [hmul]

def uniformNumeratorRateConstant (profile : PeriodicSimpleRootProfile) : ℝ :=
  2 * standardGaussianNormalizingConstant 2 * uniformSheetQuotientIntegral +
    (∑' i : RootLabel profile, isolatedCellCoefficient profile i) + 2

/-- Uniform over all unit-BL tests. The root and cemetery bounds are on the
same literal physical partition as the sheet estimate. -/
theorem physicalWeightedNumerator_eventual_uniform_secondOrder_bound
    (profile : PeriodicSimpleRootProfile) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ test : ℝ × ℝ → ℝ, IsUnitBoundedLipschitz test →
        |physicalWeightedNumerator profile test ε -
          ε * sheetWeightedCoefficient profile test| ≤
          uniformNumeratorRateConstant profile * ε ^ 2 := by
  obtain ⟨ρ, hρ, hρupper, hroot⟩ :=
    exists_profileClassPhysicalRootUnionMass_secondOrder_limit profile
  have hcem := profileClassPhysicalCemeteryMass_secondOrder_tendsto_zero profile hρ
  let A := ∑' i : RootLabel profile, isolatedCellCoefficient profile i
  have hrootSmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      profileClassPhysicalRootUnionMass profile ρ ε / ε ^ 2 < A + 1 :=
    hroot.eventually (isOpen_Iio.mem_nhds (show A < A + 1 by linarith))
  have hcemSmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      profileClassPhysicalCemeteryMass profile ρ ε / ε ^ 2 < 1 :=
    hcem.eventually (isOpen_Iio.mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin,
    (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left),
    hrootSmall, hcemSmall] with ε hε hεone hr hc
  change 0 < ε at hε
  intro test htest
  let sheet := standardGaussianNormalizingConstant 2 *
    ∫ z in profileClassSheetStrip,
      profileClassDensity profile ε z * test z ∂volume
  let root := standardGaussianNormalizingConstant 2 *
    ∫ z in ⋃ r : profile.roots, ⋃ n : ℤ,
      profileClassRootBox profile ρ r n,
      profileClassDensity profile ε z * test z ∂volume
  let cem := standardGaussianNormalizingConstant 2 *
    ∫ z in (profileClassPhysicalRegion profile ρ)ᶜ,
      profileClassDensity profile ε z * test z ∂volume
  have hsplit : physicalWeightedNumerator profile test ε = sheet + root + cem := by
    unfold physicalWeightedNumerator sheet root cem
    rw [profileClass_weighted_integral_eq_threePieces profile hρupper.le
      htest.2.continuous htest.1]
    ring
  have hsheet : |sheet - ε * sheetWeightedCoefficient profile test| ≤
      (2 * standardGaussianNormalizingConstant 2 *
        uniformSheetQuotientIntegral) * ε ^ 2 := by
    exact physicalSheetWeighted_uniform_secondOrder_bound profile htest hε hεone
  have hrootnorm : |root| ≤ profileClassPhysicalRootUnionMass profile ρ ε := by
    have hS : MeasurableSet (⋃ r : profile.roots, ⋃ n : ℤ,
        profileClassRootBox profile ρ r n) :=
      MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun n =>
        measurableSet_profileClassRootBox profile ρ r n
    have hraw := norm_weighted_setIntegral_le_mass profile ε _ hS
      htest.2.continuous htest.1
    unfold root profileClassPhysicalRootUnionMass
    rw [abs_mul, abs_of_pos (standardGaussianNormalizingConstant_pos 2)]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs] using hraw)
      (standardGaussianNormalizingConstant_pos 2).le
  have hcemnorm : |cem| ≤ profileClassPhysicalCemeteryMass profile ρ ε := by
    have hraw := norm_weighted_setIntegral_le_mass profile ε _
      (measurableSet_profileClassPhysicalRegion profile ρ).compl
      htest.2.continuous htest.1
    unfold cem profileClassPhysicalCemeteryMass
    rw [abs_mul, abs_of_pos (standardGaussianNormalizingConstant_pos 2)]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs] using hraw)
      (standardGaussianNormalizingConstant_pos 2).le
  have hrootbound : profileClassPhysicalRootUnionMass profile ρ ε ≤
      (A + 1) * ε ^ 2 := (div_le_iff₀ (pow_pos hε 2)).mp hr.le
  have hcembound : profileClassPhysicalCemeteryMass profile ρ ε ≤
      ε ^ 2 := by
    have h := (div_le_iff₀ (pow_pos hε 2)).mp hc.le
    nlinarith
  rw [hsplit]
  have htri : |sheet + root + cem - ε * sheetWeightedCoefficient profile test| ≤
      |sheet - ε * sheetWeightedCoefficient profile test| + |root| + |cem| := by
    calc
      _ = |(sheet - ε * sheetWeightedCoefficient profile test + root) + cem| := by
        congr 1
        ring
      _ ≤ |sheet - ε * sheetWeightedCoefficient profile test + root| + |cem| :=
        abs_add_le _ _
      _ ≤ (|sheet - ε * sheetWeightedCoefficient profile test| + |root|) +
          |cem| := add_le_add
            (abs_add_le _ _) (le_refl _)
      _ = _ := by ring
  unfold uniformNumeratorRateConstant
  calc
    _ ≤ |sheet - ε * sheetWeightedCoefficient profile test| + |root| + |cem| := htri
    _ ≤ (2 * standardGaussianNormalizingConstant 2 *
          uniformSheetQuotientIntegral) * ε ^ 2 +
          (A + 1) * ε ^ 2 + ε ^ 2 := by
      exact add_le_add
        (add_le_add hsheet (hrootnorm.trans hrootbound))
        (hcemnorm.trans hcembound)
    _ = _ := by dsimp [A]; ring

theorem sheetWeightedCoefficient_unitBL_abs_le
    (profile : PeriodicSimpleRootProfile)
    {test : ℝ × ℝ → ℝ} (htest : IsUnitBoundedLipschitz test) :
    |sheetWeightedCoefficient profile test| ≤
      profileSheetFirstCoefficient profile := by
  have hpoint : ∀ p : ℝ × ℝ,
      ‖weightedSheetLimit profile test p‖ ≤ sheetLimit profile p := by
    intro p
    unfold weightedSheetLimit
    rw [norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (sheetLimit_nonneg_le_gaussian profile p).1]
    exact mul_le_of_le_one_right
      (sheetLimit_nonneg_le_gaussian profile p).1 (htest.1 _)
  have h := norm_integral_le_of_norm_le
    (integrable_sheetLimit profile) (Filter.Eventually.of_forall hpoint)
  unfold sheetWeightedCoefficient profileSheetFirstCoefficient
  rw [abs_mul, abs_of_pos (standardGaussianNormalizingConstant_pos 2)]
  rw [Real.norm_eq_abs] at h
  exact mul_le_mul_of_nonneg_left h
    (standardGaussianNormalizingConstant_pos 2).le

def uniformEvidenceRateConstant (profile : PeriodicSimpleRootProfile) : ℝ :=
  (∑' i : RootLabel profile, isolatedCellCoefficient profile i) + 1

theorem profileClassFullEvidence_eventual_secondOrder_bound
    (profile : PeriodicSimpleRootProfile) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      |profileClassFullEvidence profile ε -
        profileSheetFirstCoefficient profile * ε| ≤
        uniformEvidenceRateConstant profile * ε ^ 2 := by
  let A := ∑' i : RootLabel profile, isolatedCellCoefficient profile i
  have htwo := (profileClassFullEvidence_unconditional_twoTerm profile).2
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      |(profileClassFullEvidence profile ε -
        profileSheetFirstCoefficient profile * ε - A * ε ^ 2) / ε ^ 2| < 1 :=
    htwo.norm.eventually (isOpen_Iio.mem_nhds (by norm_num : |(0 : ℝ)| < 1))
  filter_upwards [self_mem_nhdsWithin, hsmall] with ε hε hrem
  change 0 < ε at hε
  have hAsq : 0 ≤ A * ε ^ 2 :=
    mul_nonneg (isolatedTotalCoefficient_pos profile).le (sq_nonneg ε)
  have hrem' : |profileClassFullEvidence profile ε -
      profileSheetFirstCoefficient profile * ε - A * ε ^ 2| ≤ ε ^ 2 := by
    rw [abs_div, abs_of_pos (pow_pos hε 2)] at hrem
    simpa only [one_mul] using (div_le_iff₀ (pow_pos hε 2)).mp hrem.le
  have htri := abs_add_le
    (profileClassFullEvidence profile ε -
      profileSheetFirstCoefficient profile * ε - A * ε ^ 2)
    (A * ε ^ 2)
  have htarget : |profileClassFullEvidence profile ε -
      profileSheetFirstCoefficient profile * ε| ≤
      |profileClassFullEvidence profile ε -
        profileSheetFirstCoefficient profile * ε - A * ε ^ 2| +
        A * ε ^ 2 := by
    calc
      _ = |(profileClassFullEvidence profile ε -
          profileSheetFirstCoefficient profile * ε - A * ε ^ 2) +
          A * ε ^ 2| := by congr 1; ring
      _ ≤ |profileClassFullEvidence profile ε -
          profileSheetFirstCoefficient profile * ε - A * ε ^ 2| +
          |A * ε ^ 2| := htri
      _ = _ := by rw [abs_of_nonneg hAsq]
  unfold uniformEvidenceRateConstant
  calc
    _ ≤ |profileClassFullEvidence profile ε -
          profileSheetFirstCoefficient profile * ε - A * ε ^ 2| +
          A * ε ^ 2 := htarget
    _ ≤ ε ^ 2 + A * ε ^ 2 := add_le_add hrem' (le_refl _)
    _ = _ := by dsimp [A]; ring

def uniformBLRateConstant (profile : PeriodicSimpleRootProfile) : ℝ :=
  2 * (uniformNumeratorRateConstant profile +
    uniformEvidenceRateConstant profile) /
      profileSheetFirstCoefficient profile

theorem uniformBLRateConstant_pos (profile : PeriodicSimpleRootProfile) :
    0 < uniformBLRateConstant profile := by
  have hA := isolatedTotalCoefficient_pos profile
  have hQ := uniformSheetQuotientIntegral_nonneg
  have hC := standardGaussianNormalizingConstant_pos 2
  have hL := profileSheetFirstCoefficient_pos profile
  unfold uniformBLRateConstant uniformNumeratorRateConstant
    uniformEvidenceRateConstant
  apply div_pos _ hL
  positivity

/-- Uniform O(ε) convergence against every unit bounded-Lipschitz test
for the genuine physical full-plane Gaussian posterior. -/
theorem profileClassPhysicalPosterior_eventual_uniformBL_linear_bound
    (profile : PeriodicSimpleRootProfile) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ test : ℝ × ℝ → ℝ, IsUnitBoundedLipschitz test →
        |profileClassPhysicalPosteriorExpectation profile ε test -
          sheetWeightedCoefficient profile test /
            profileSheetFirstCoefficient profile| ≤
          uniformBLRateConstant profile * ε := by
  let L := profileSheetFirstCoefficient profile
  let Cn := uniformNumeratorRateConstant profile
  let Ce := uniformEvidenceRateConstant profile
  let K := uniformBLRateConstant profile
  have hL : 0 < L := profileSheetFirstCoefficient_pos profile
  have hCn : 0 ≤ Cn := by
    dsimp [Cn, uniformNumeratorRateConstant]
    have hA := isolatedTotalCoefficient_pos profile
    have hQ := uniformSheetQuotientIntegral_nonneg
    have hC := standardGaussianNormalizingConstant_pos 2
    positivity
  have hCe : 0 ≤ Ce := by
    dsimp [Ce, uniformEvidenceRateConstant]
    linarith [isolatedTotalCoefficient_pos profile]
  have hK : 0 < K := uniformBLRateConstant_pos profile
  have hEfirst := profileClassFullEvidence_firstOrder profile
  have hElower : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      L / 2 < profileClassFullEvidence profile ε / ε :=
    hEfirst.eventually (isOpen_Ioi.mem_nhds (show L / 2 < L by linarith))
  filter_upwards [self_mem_nhdsWithin,
    physicalWeightedNumerator_eventual_uniform_secondOrder_bound profile,
    profileClassFullEvidence_eventual_secondOrder_bound profile,
    hElower] with ε hε hN hD hEl
  change 0 < ε at hε
  intro test htest
  let N := physicalWeightedNumerator profile test ε
  let E := profileClassFullEvidence profile ε
  let T := sheetWeightedCoefficient profile test
  have hN' : |N - ε * T| ≤ Cn * ε ^ 2 := hN test htest
  have hD' : |E - L * ε| ≤ Ce * ε ^ 2 := hD
  have hT : |T| ≤ L := sheetWeightedCoefficient_unitBL_abs_le profile htest
  have hEbound : L / 2 * ε ≤ E :=
    (lt_div_iff₀ hε).mp hEl |>.le
  have hEpos : 0 < E := lt_of_lt_of_le (mul_pos (half_pos hL) hε) hEbound
  have hLEpos : 0 < L * E := mul_pos hL hEpos
  have hnum : |L * (N - ε * T) - T * (E - L * ε)| ≤
      L * (Cn + Ce) * ε ^ 2 := by
    calc
      _ ≤ |L * (N - ε * T)| + |T * (E - L * ε)| := by
        simpa only [sub_zero, zero_sub, abs_neg] using
          (abs_sub_le (L * (N - ε * T)) 0 (T * (E - L * ε)))
      _ = L * |N - ε * T| + |T| * |E - L * ε| := by
        rw [abs_mul, abs_mul, abs_of_pos hL]
      _ ≤ L * (Cn * ε ^ 2) + L * (Ce * ε ^ 2) :=
        add_le_add
          (mul_le_mul_of_nonneg_left hN' hL.le)
          (mul_le_mul hT hD' (abs_nonneg _) hL.le)
      _ = _ := by ring
  have hscale : L * (Cn + Ce) * ε ^ 2 ≤ K * ε * (L * E) := by
    have hmult := mul_le_mul_of_nonneg_left hEbound
      (by positivity : 0 ≤ K * ε * L)
    have hKformula : K * L = 2 * (Cn + Ce) := by
      dsimp [K, Cn, Ce, L, uniformBLRateConstant]
      field_simp [ne_of_gt (profileSheetFirstCoefficient_pos profile)]
    calc
      L * (Cn + Ce) * ε ^ 2 = (K * L) * (L * ε ^ 2) / 2 := by
        rw [hKformula]
        ring
      _ = K * ε * L * (L / 2 * ε) := by ring
      _ ≤ K * ε * L * E := hmult
      _ = K * ε * (L * E) := by ring
  have hratio : |N / E - T / L| =
      |L * (N - ε * T) - T * (E - L * ε)| / (L * E) := by
    have halg : N / E - T / L =
        (L * (N - ε * T) - T * (E - L * ε)) / (L * E) := by
      field_simp [ne_of_gt hL, ne_of_gt hEpos]
      ring
    rw [halg, abs_div, abs_of_pos hLEpos]
  rw [profileClassPhysicalPosteriorExpectation_normalized]
  change |N / E - T / L| ≤ K * ε
  rw [hratio]
  exact (div_le_iff₀ hLEpos).mpr (hnum.trans hscale)

/-- The same uniform rate with the explicit normalized one-dimensional
sheet density used in the manuscript. -/
theorem profileClassPhysicalPosterior_eventual_uniformBL_density_linear_bound
    (profile : PeriodicSimpleRootProfile) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ test : ℝ × ℝ → ℝ, IsUnitBoundedLipschitz test →
        |profileClassPhysicalPosteriorExpectation profile ε test -
          ∫ s : ℝ, profileSheetProbabilityDensity profile s *
            test (s, 0) ∂volume| ≤
          uniformBLRateConstant profile * ε := by
  filter_upwards [profileClassPhysicalPosterior_eventual_uniformBL_linear_bound
    profile] with ε hε
  intro test htest
  have hid := profileSheetLimit_eq_probabilityDensityExpectation profile
    htest.2.continuous htest.1
  rw [← hid]
  exact hε test htest

/-- The usual dual unit-BL discrepancy, defined directly from the actual
posterior and explicit normalized sheet density. -/
def physicalUnitBLDiscrepancySet
    (profile : PeriodicSimpleRootProfile) (ε : ℝ) : Set ℝ :=
  {r | ∃ test : ℝ × ℝ → ℝ, IsUnitBoundedLipschitz test ∧
    r = |profileClassPhysicalPosteriorExpectation profile ε test -
      ∫ s : ℝ, profileSheetProbabilityDensity profile s *
        test (s, 0) ∂volume|}

def physicalUnitBLDistance
    (profile : PeriodicSimpleRootProfile) (ε : ℝ) : ℝ :=
  sSup (physicalUnitBLDiscrepancySet profile ε)

/-- An actual dual BL distance, not only pointwise test bounds, is sandwiched
between positive profile-dependent multiples of ε. -/
theorem physicalUnitBLDistance_eventual_theta_linear
    (profile : PeriodicSimpleRootProfile) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      arctanBLWitnessRate profile / 2 * ε ≤
        physicalUnitBLDistance profile ε ∧
      physicalUnitBLDistance profile ε ≤
        uniformBLRateConstant profile * ε := by
  filter_upwards [self_mem_nhdsWithin,
    profileClassPhysicalPosterior_eventual_uniformBL_density_linear_bound profile,
    arctanNormalTest_eventual_linear_lower profile] with ε hε hupper hlower
  change 0 < ε at hε
  let S := physicalUnitBLDiscrepancySet profile ε
  have hSnonempty : S.Nonempty := by
    refine ⟨|profileClassPhysicalPosteriorExpectation profile ε arctanNormalTest -
      ∫ s : ℝ, profileSheetProbabilityDensity profile s *
        arctanNormalTest (s, 0) ∂volume|, ?_⟩
    exact ⟨arctanNormalTest, arctanNormalTest_unitBL, rfl⟩
  have hSbdd : BddAbove S := by
    refine ⟨uniformBLRateConstant profile * ε, ?_⟩
    rintro r ⟨test, htest, rfl⟩
    exact hupper test htest
  have hzero : (∫ s : ℝ,
      profileSheetProbabilityDensity profile s *
        arctanNormalTest (s, 0) ∂volume) = 0 := by
    simp [arctanNormalTest]
  constructor
  · calc
      arctanBLWitnessRate profile / 2 * ε ≤
          |profileClassPhysicalPosteriorExpectation profile ε arctanNormalTest| :=
        hlower
      _ = |profileClassPhysicalPosteriorExpectation profile ε arctanNormalTest -
          ∫ s : ℝ, profileSheetProbabilityDensity profile s *
            arctanNormalTest (s, 0) ∂volume| := by rw [hzero, sub_zero]
      _ ≤ physicalUnitBLDistance profile ε := by
        exact le_csSup hSbdd
          (show |profileClassPhysicalPosteriorExpectation profile ε
              arctanNormalTest -
            ∫ s : ℝ, profileSheetProbabilityDensity profile s *
              arctanNormalTest (s, 0) ∂volume| ∈ S from
            ⟨arctanNormalTest, arctanNormalTest_unitBL, rfl⟩)
  · unfold physicalUnitBLDistance
    apply csSup_le hSnonempty
    rintro r ⟨test, htest, rfl⟩
    exact hupper test htest

#print axioms VPSP.N3ProfilePhysicalUniformBLRate20260927.profileClassPhysicalPosterior_eventual_uniformBL_linear_bound
#print axioms VPSP.N3ProfilePhysicalUniformBLRate20260927.profileClassPhysicalPosterior_eventual_uniformBL_density_linear_bound
#print axioms VPSP.N3ProfilePhysicalUniformBLRate20260927.physicalUnitBLDistance_eventual_theta_linear

end
end VPSP.N3ProfilePhysicalUniformBLRate20260927
