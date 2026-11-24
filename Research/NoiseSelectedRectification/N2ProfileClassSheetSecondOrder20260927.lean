import Research.NoiseSelectedRectification.N2ProfileClassFGeometry20260927
import Research.NoiseSelectedRectification.N2PeriodicExplicitSheetSecondOrderAtoms20260927
import Research.NoiseSelectedRectification.P1PeriodicCleanFibreSinWitness
import Research.NoiseSelectedRectification.N2PeriodicPerturbedSheetSecondOrder20260927

/-! A profile-independent sheet first variation for the mixed-codimension model. -/

namespace VPSP.N2ProfileClassSheetSecondOrder20260927

open Filter MeasureTheory Set Topology
open VPSP.P1PeriodicCleanFibreClass
open VPSP.N2ProfileClassFGeometry20260927
open VPSP.N2PeriodicExplicitSheetSecondOrderAtoms20260927
open VPSP.P1PeriodicMixedCodimensionRescaledSheet
open VPSP.P1TwoNormalGaussianMass
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P1TwoVariableTubeJacobian

noncomputable section

def sheetLimit (profile : PeriodicSimpleRootProfile) (p : ℝ × ℝ) : ℝ :=
  sheetScaledKernel profile 0 p

def sheetVariation (profile : PeriodicSimpleRootProfile) (p : ℝ × ℝ) : ℝ :=
  sheetLimit profile p * p.2 ^ 3

theorem sheetLimit_explicit (profile : PeriodicSimpleRootProfile) (p : ℝ × ℝ) :
    sheetLimit profile p = Real.exp (-(p.1 ^ 2) / 2) *
      Real.exp (-(p.2 ^ 2 * (profile.g p.1 ^ 2 + 1)) / 2) := by
  simp [sheetLimit, sheetScaledKernel]

theorem sheetScaledKernel_factorization (profile : PeriodicSimpleRootProfile)
    (ε : ℝ) (p : ℝ × ℝ) :
    sheetScaledKernel profile ε p = sheetLimit profile p *
      Real.exp (sheetExponentPerturbation ε p) := by
  rw [sheetLimit_explicit]
  unfold sheetScaledKernel sheetExponentPerturbation
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem sheetScaledKernel_difference_quotient_tendsto
    (profile : PeriodicSimpleRootProfile) (p : ℝ × ℝ) :
    Tendsto (fun ε : ℝ =>
      (sheetScaledKernel profile ε p - sheetLimit profile p) / ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (sheetVariation profile p)) := by
  have h : HasDerivAt (fun ε : ℝ => sheetScaledKernel profile ε p)
      (sheetVariation profile p) 0 := by
    rw [show (fun ε : ℝ => sheetScaledKernel profile ε p) =
      (fun ε : ℝ => sheetLimit profile p *
        Real.exp (sheetExponentPerturbation ε p)) by
          funext ε
          exact sheetScaledKernel_factorization profile ε p]
    unfold sheetVariation
    have hderiv := ((Real.hasDerivAt_exp (sheetExponentPerturbation 0 p)).comp 0
      (hasDerivAt_sheetExponentPerturbation_zero p)).const_mul (sheetLimit profile p)
    simpa [sheetExponentPerturbation_zero] using hderiv
  have ht := h.tendsto_slope_zero_right
  convert ht using 1
  ext ε
  simp [sheetLimit, sheetScaledKernel,
    smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem sheetLimit_nonneg_le_gaussian (profile : PeriodicSimpleRootProfile)
    (p : ℝ × ℝ) :
    0 ≤ sheetLimit profile p ∧
      sheetLimit profile p ≤
        Real.exp (-(p.1 ^ 2) / 2) * Real.exp (-(p.2 ^ 2) / 8) := by
  constructor
  · simp [sheetLimit, sheetScaledKernel]
    positivity
  · exact sheetScaledKernel_le_gaussian profile (by simp)

theorem sheetVariation_le_majorant (profile : PeriodicSimpleRootProfile)
    (p : ℝ × ℝ) :
    ‖sheetVariation profile p‖ ≤
      Real.exp (-(p.1 ^ 2) / 2) *
        (|p.2| ^ 3 * Real.exp (-(p.2 ^ 2) / 8)) := by
  rw [sheetVariation, norm_mul, Real.norm_eq_abs,
    abs_of_nonneg (sheetLimit_nonneg_le_gaussian profile p).1,
    Real.norm_eq_abs, abs_pow]
  have h := (sheetLimit_nonneg_le_gaussian profile p).2
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (pow_nonneg (abs_nonneg p.2) 3)]

theorem integrable_sheetVariation (profile : PeriodicSimpleRootProfile) :
    Integrable (sheetVariation profile) volume := by
  have h₁ : Integrable (fun s : ℝ => Real.exp (-(s ^ 2) / 2)) volume := by
    convert integrable_exp_neg_mul_sq (by norm_num : 0 < (1 / 2 : ℝ)) using 1
    ext s
    congr 1
    ring
  have h₃ := integrable_abs_pow_mul_gaussian 3 (1 / 8) (by norm_num)
  have h₃' : Integrable (fun u : ℝ =>
      |u| ^ 3 * Real.exp (-(u ^ 2) / 8)) volume := by
    convert h₃ using 1
    funext u
    congr 2
    ring
  have hprod : Integrable (fun p : ℝ × ℝ =>
      Real.exp (-(p.1 ^ 2) / 2) *
        (|p.2| ^ 3 * Real.exp (-(p.2 ^ 2) / 8))) volume := by
    rw [Measure.volume_eq_prod]
    exact h₁.mul_prod h₃'
  refine hprod.mono' ?_ ?_
  · unfold sheetVariation sheetLimit sheetScaledKernel
    have hg : Continuous profile.g := profile.contDiff_three.continuous
    fun_prop
  · exact Filter.Eventually.of_forall (sheetVariation_le_majorant profile)

theorem integral_sheetVariation_eq_zero (profile : PeriodicSimpleRootProfile) :
    (∫ p : ℝ × ℝ, sheetVariation profile p ∂volume) = 0 := by
  rw [Measure.volume_eq_prod]
  rw [integral_prod (sheetVariation profile) (by
    simpa only [Measure.volume_eq_prod] using integrable_sheetVariation profile)]
  have hinner : ∀ s : ℝ,
      (∫ u : ℝ, sheetVariation profile (s, u) ∂volume) = 0 := by
    intro s
    simp_rw [sheetVariation, sheetLimit_explicit]
    simp_rw [mul_assoc]
    rw [integral_const_mul]
    have hnorm : (fun u : ℝ =>
        Real.exp (-(u ^ 2 * (profile.g s ^ 2 + 1)) / 2) * u ^ 3) =
        (fun u => Real.exp (-(((profile.g s ^ 2 + 1) / 2) * u ^ 2)) * u ^ 3) := by
      funext u
      congr 2
      ring
    rw [hnorm, integral_gaussian_cubic_odd_zero, mul_zero]
  simp [hinner]

def profileSheetDifferenceQuotient (profile : PeriodicSimpleRootProfile)
    (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  (sheetScaledDensity profile ε p - sheetLimit profile p) / ε

theorem sheetScaledKernel_sub_limit_abs_le (profile : PeriodicSimpleRootProfile)
    (ε : ℝ) (p : ℝ × ℝ) :
    |sheetScaledKernel profile ε p - sheetLimit profile p| ≤
      |sheetExponentPerturbation ε p| *
        (sheetScaledKernel profile ε p + sheetLimit profile p) := by
  rw [sheetScaledKernel_factorization]
  have hlim := (sheetLimit_nonneg_le_gaussian profile p).1
  have hbound := abs_exp_sub_one_le_abs_mul_exp_add_one
    (sheetExponentPerturbation ε p)
  have hid : sheetLimit profile p * Real.exp (sheetExponentPerturbation ε p) -
      sheetLimit profile p = sheetLimit profile p *
        (Real.exp (sheetExponentPerturbation ε p) - 1) := by ring
  rw [hid, abs_mul, abs_of_nonneg hlim]
  calc
    sheetLimit profile p * |Real.exp (sheetExponentPerturbation ε p) - 1| ≤
        sheetLimit profile p *
          (|sheetExponentPerturbation ε p| *
            (Real.exp (sheetExponentPerturbation ε p) + 1)) :=
      mul_le_mul_of_nonneg_left hbound hlim
    _ = |sheetExponentPerturbation ε p| *
        (sheetLimit profile p * Real.exp (sheetExponentPerturbation ε p) +
          sheetLimit profile p) := by ring

theorem sheetScaledKernel_sub_limit_quotient_le_majorant
    (profile : PeriodicSimpleRootProfile) {ε : ℝ}
    (hε : 0 < ε) (hεone : ε ≤ 1) {p : ℝ × ℝ}
    (hp : p ∈ sheetScaledWindow ε) :
    |(sheetScaledKernel profile ε p - sheetLimit profile p) / ε| ≤
      sheetQuotientMajorant p := by
  let B := periodicSheetRescaledMajorant p
  let A := |p.2| ^ 3 + (p.2 ^ 2 + |p.2| ^ 4) / 2
  have hraw : sheetScaledKernel profile ε p ≤ B :=
    sheetScaledKernel_le_gaussian profile (le_of_lt hp)
  have hlim : sheetLimit profile p ≤ B :=
    (sheetLimit_nonneg_le_gaussian profile p).2
  have hsum : sheetScaledKernel profile ε p + sheetLimit profile p ≤ 2 * B := by
    dsimp [B]
    linarith
  have hsum_nonneg : 0 ≤ sheetScaledKernel profile ε p + sheetLimit profile p := by
    exact add_nonneg (by unfold sheetScaledKernel; positivity)
      (sheetLimit_nonneg_le_gaussian profile p).1
  have hpoly : |sheetExponentPerturbation ε p| / ε ≤ A :=
    sheetExponentPerturbation_abs_div_le hε hεone p
  have hsub := sheetScaledKernel_sub_limit_abs_le profile ε p
  have hdiv : |sheetScaledKernel profile ε p - sheetLimit profile p| / ε ≤
      (|sheetExponentPerturbation ε p| / ε) *
        (sheetScaledKernel profile ε p + sheetLimit profile p) := by
    have h := div_le_div_of_nonneg_right hsub hε.le
    calc
      _ ≤ (|sheetExponentPerturbation ε p| *
          (sheetScaledKernel profile ε p + sheetLimit profile p)) / ε := h
      _ = _ := by ring
  have hbound := mul_le_mul hpoly hsum hsum_nonneg
    (by dsimp [A]; positivity)
  rw [abs_div, abs_of_pos hε, sheetQuotientMajorant_eq]
  calc
    |sheetScaledKernel profile ε p - sheetLimit profile p| / ε ≤
        (|sheetExponentPerturbation ε p| / ε) *
          (sheetScaledKernel profile ε p + sheetLimit profile p) := hdiv
    _ ≤ A * (2 * B) := hbound
    _ ≤ (2 * |p.2| ^ 3 + p.2 ^ 2 + |p.2| ^ 4 + 2 * |p.2|) *
        periodicSheetRescaledMajorant p := by
      dsimp [A, B]
      have hB : 0 ≤ periodicSheetRescaledMajorant p := by
        unfold periodicSheetRescaledMajorant
        positivity
      nlinarith [mul_nonneg (abs_nonneg p.2) hB]

theorem profileSheetDifferenceQuotient_le_majorant
    (profile : PeriodicSimpleRootProfile) {ε : ℝ}
    (hε : 0 < ε) (hεone : ε ≤ 1) (p : ℝ × ℝ) :
    ‖profileSheetDifferenceQuotient profile ε p‖ ≤ sheetQuotientMajorant p := by
  by_cases hp : p ∈ sheetScaledWindow ε
  · rw [Real.norm_eq_abs]
    unfold profileSheetDifferenceQuotient sheetScaledDensity
    rw [Set.indicator_of_mem hp]
    exact sheetScaledKernel_sub_limit_quotient_le_majorant profile hε hεone hp
  · have htail : 1 / ε ≤ 2 * |p.2| := by
      change ¬ |ε * p.2| < 1 / 2 at hp
      have hhalf : 1 / 2 ≤ ε * |p.2| := by
        simpa [abs_mul, abs_of_pos hε] using (le_of_not_gt hp)
      apply (div_le_iff₀ hε).mpr
      nlinarith
    have hlim := sheetLimit_nonneg_le_gaussian profile p
    have hB : 0 ≤ periodicSheetRescaledMajorant p := by
      unfold periodicSheetRescaledMajorant
      positivity
    rw [Real.norm_eq_abs]
    unfold profileSheetDifferenceQuotient sheetScaledDensity
    rw [Set.indicator_of_notMem hp, zero_sub, abs_div,
      abs_neg, abs_of_nonneg hlim.1, abs_of_pos hε,
      sheetQuotientMajorant_eq]
    calc
      sheetLimit profile p / ε ≤ periodicSheetRescaledMajorant p / ε :=
        div_le_div_of_nonneg_right hlim.2 hε.le
      _ = (1 / ε) * periodicSheetRescaledMajorant p := by ring
      _ ≤ (2 * |p.2|) * periodicSheetRescaledMajorant p :=
        mul_le_mul_of_nonneg_right htail hB
      _ ≤ (2 * |p.2| ^ 3 + p.2 ^ 2 + |p.2| ^ 4 + 2 * |p.2|) *
          periodicSheetRescaledMajorant p := by
        apply mul_le_mul_of_nonneg_right _ hB
        nlinarith [sq_nonneg p.2, pow_nonneg (abs_nonneg p.2) 3,
          pow_nonneg (abs_nonneg p.2) 4]

theorem profileSheetDifferenceQuotient_tendsto
    (profile : PeriodicSimpleRootProfile) (p : ℝ × ℝ) :
    Tendsto (fun ε : ℝ => profileSheetDifferenceQuotient profile ε p)
      (𝓝[>] (0 : ℝ)) (𝓝 (sheetVariation profile p)) := by
  have hidentity : (fun ε : ℝ => profileSheetDifferenceQuotient profile ε p)
      =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε => (sheetScaledKernel profile ε p - sheetLimit profile p) / ε) := by
    filter_upwards [sheetScaledWindow_eventually p] with ε hp
    simp [profileSheetDifferenceQuotient, sheetScaledDensity, Set.indicator_of_mem hp]
  exact (sheetScaledKernel_difference_quotient_tendsto profile p).congr' hidentity.symm

theorem profileSheetDifferenceQuotient_integral_tendsto_zero
    (profile : PeriodicSimpleRootProfile) :
    Tendsto (fun ε : ℝ =>
      ∫ p : ℝ × ℝ, profileSheetDifferenceQuotient profile ε p ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hDCT : Tendsto (fun ε : ℝ =>
      ∫ p : ℝ × ℝ, profileSheetDifferenceQuotient profile ε p ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, sheetVariation profile p ∂volume)) := by
    apply tendsto_integral_filter_of_dominated_convergence sheetQuotientMajorant
    · filter_upwards with ε
      have hcontinuous : Continuous (sheetScaledKernel profile ε) := by
        unfold sheetScaledKernel
        have hg : Continuous profile.g := profile.contDiff_three.continuous
        fun_prop
      have hset : MeasurableSet (sheetScaledWindow ε) := by
        unfold sheetScaledWindow
        exact measurableSet_lt (by fun_prop :
          Measurable fun p : ℝ × ℝ => |ε * p.2|) measurable_const
      unfold profileSheetDifferenceQuotient sheetScaledDensity
      exact ((hcontinuous.aestronglyMeasurable.indicator hset).sub
        (by unfold sheetLimit sheetScaledKernel
            have hg : Continuous profile.g := profile.contDiff_three.continuous
            fun_prop : AEStronglyMeasurable (sheetLimit profile) volume)).div₀
              aestronglyMeasurable_const
    · filter_upwards [self_mem_nhdsWithin,
        (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
          (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)]
        with ε hε hεone
      exact Filter.Eventually.of_forall fun p =>
        profileSheetDifferenceQuotient_le_majorant profile hε hεone p
    · exact integrable_sheetQuotientMajorant
    · exact Filter.Eventually.of_forall
        (profileSheetDifferenceQuotient_tendsto profile)
  simpa only [integral_sheetVariation_eq_zero profile] using hDCT

theorem integrable_sheetScaledDensity (profile : PeriodicSimpleRootProfile)
    (ε : ℝ) : Integrable (sheetScaledDensity profile ε) volume := by
  refine integrable_sheet_gaussian_majorant.mono' ?_ ?_
  · have hcontinuous : Continuous (sheetScaledKernel profile ε) := by
      unfold sheetScaledKernel
      have hg : Continuous profile.g := profile.contDiff_three.continuous
      fun_prop
    have hset : MeasurableSet (sheetScaledWindow ε) := by
      unfold sheetScaledWindow
      exact measurableSet_lt (by fun_prop :
        Measurable fun p : ℝ × ℝ => |ε * p.2|) measurable_const
    exact hcontinuous.aestronglyMeasurable.indicator hset
  · exact Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg]
      · by_cases hp : p ∈ sheetScaledWindow ε
        · simpa [sheetScaledDensity, Set.indicator_of_mem hp] using
            sheetScaledKernel_le_gaussian profile (le_of_lt hp)
        · simp [sheetScaledDensity, Set.indicator_of_notMem hp]
          positivity
      · unfold sheetScaledDensity sheetScaledKernel
        by_cases hp : p ∈ sheetScaledWindow ε
        · rw [Set.indicator_of_mem hp]
          positivity
        · simp [Set.indicator_of_notMem hp]

theorem integrable_sheetLimit (profile : PeriodicSimpleRootProfile) :
    Integrable (sheetLimit profile) volume := by
  have hid : sheetScaledDensity profile 0 = sheetLimit profile := by
    funext p
    simp [sheetScaledDensity, sheetScaledWindow, sheetLimit]
  rw [← hid]
  exact integrable_sheetScaledDensity profile 0

theorem integral_profileSheetDifferenceQuotient_eq
    (profile : PeriodicSimpleRootProfile) {ε : ℝ} (_hε : 0 < ε) :
    (∫ p : ℝ × ℝ, profileSheetDifferenceQuotient profile ε p ∂volume) =
      ((∫ p : ℝ × ℝ, sheetScaledDensity profile ε p ∂volume) -
        ∫ p : ℝ × ℝ, sheetLimit profile p ∂volume) / ε := by
  unfold profileSheetDifferenceQuotient
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const,
    integral_sub (integrable_sheetScaledDensity profile ε)
      (integrable_sheetLimit profile)]

def profileSheetScaledMass (profile : PeriodicSimpleRootProfile) (ε : ℝ) : ℝ :=
  standardGaussianNormalizingConstant 2 * ε *
    ∫ p : ℝ × ℝ, sheetScaledDensity profile ε p ∂volume

def profileSheetFirstCoefficient (profile : PeriodicSimpleRootProfile) : ℝ :=
  standardGaussianNormalizingConstant 2 *
    ∫ p : ℝ × ℝ, sheetLimit profile p ∂volume

theorem profileSheetScaledMass_secondOrder_remainder_tendsto_zero
    (profile : PeriodicSimpleRootProfile) :
    Tendsto (fun ε : ℝ =>
      (profileSheetScaledMass profile ε -
        ε * profileSheetFirstCoefficient profile) / ε ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hlimit := (profileSheetDifferenceQuotient_integral_tendsto_zero profile).const_mul
    (standardGaussianNormalizingConstant 2)
  have hidentity : (fun ε : ℝ =>
      (profileSheetScaledMass profile ε -
        ε * profileSheetFirstCoefficient profile) / ε ^ 2)
      =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε => standardGaussianNormalizingConstant 2 *
        ∫ p : ℝ × ℝ, profileSheetDifferenceQuotient profile ε p ∂volume) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hpos : 0 < ε := hε
    rw [profileSheetScaledMass, profileSheetFirstCoefficient,
      integral_profileSheetDifferenceQuotient_eq profile hpos]
    field_simp [ne_of_gt hpos]
  simpa using hlimit.congr' hidentity.symm

def profilePhysicalDensity (profile : PeriodicSimpleRootProfile)
    (ε : ℝ) (x : ℝ × ℝ) : ℝ :=
  Real.exp (-(x.1 ^ 2 + x.2 ^ 2) / 2) *
    Real.exp (-profile.energy x / (2 * ε ^ 2))

def profileOpenSheetTube : Set (ℝ × ℝ) :=
  {x | |x.2| < 1 / 2}

theorem profilePhysicalDensity_sheet_scaled (profile : PeriodicSimpleRootProfile)
    {ε : ℝ} (hε : ε ≠ 0) (p : ℝ × ℝ) :
    profilePhysicalDensity profile ε (periodicSheetRescaling ε p) =
      sheetScaledKernel profile ε p := by
  unfold profilePhysicalDensity sheetScaledKernel periodicSheetRescaling
  rw [profile.energy_on_sheet]
  have hid : -((ε * p.2) ^ 2 *
      (profile.g p.1 ^ 2 + (ε * p.2 - 1) ^ 2)) / (2 * ε ^ 2) =
      -(p.2 ^ 2 * (profile.g p.1 ^ 2 + (ε * p.2 - 1) ^ 2)) / 2 := by
    field_simp
  rw [hid]

theorem periodicSheetRescaling_image_open_window {ε : ℝ} (hε : ε ≠ 0) :
    periodicSheetRescaling ε '' sheetScaledWindow ε = profileOpenSheetTube := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp
  · intro hx
    obtain ⟨p, rfl⟩ := (periodicSheetRescaling_bijective hε).surjective x
    exact ⟨p, hx, rfl⟩

theorem profilePhysicalOpenSheetMass_eq_scaled
    (profile : PeriodicSimpleRootProfile) {ε : ℝ} (hε : 0 < ε) :
    standardGaussianNormalizingConstant 2 *
        (∫ x in profileOpenSheetTube, profilePhysicalDensity profile ε x ∂volume) =
      profileSheetScaledMass profile ε := by
  have hwindow : MeasurableSet (sheetScaledWindow ε) := by
    unfold sheetScaledWindow
    exact measurableSet_lt (by fun_prop :
      Measurable fun p : ℝ × ℝ => |ε * p.2|) measurable_const
  have hchange := integralOn_image_eq_integralOn_abs_det_fderiv_mul
    (periodicSheetRescaling ε) (fun _ => periodicSheetRescalingDerivative ε)
    (sheetScaledWindow ε) hwindow
    (fun p _ => (hasFDerivAt_periodicSheetRescaling ε p).hasFDerivWithinAt)
    ((periodicSheetRescaling_bijective (ne_of_gt hε)).injective.injOn)
    (profilePhysicalDensity profile ε)
  rw [periodicSheetRescaling_image_open_window (ne_of_gt hε)] at hchange
  have hmass :
      (∫ x in profileOpenSheetTube, profilePhysicalDensity profile ε x ∂volume) =
        ε * ∫ p : ℝ × ℝ, sheetScaledDensity profile ε p ∂volume := by
    calc
      ∫ x in profileOpenSheetTube, profilePhysicalDensity profile ε x ∂volume =
          ∫ p in sheetScaledWindow ε,
            |(periodicSheetRescalingDerivative ε).det| *
              profilePhysicalDensity profile ε (periodicSheetRescaling ε p) ∂volume :=
        hchange
      _ = ∫ p in sheetScaledWindow ε,
          ε * sheetScaledKernel profile ε p ∂volume := by
        apply setIntegral_congr_fun hwindow
        intro p _
        dsimp
        rw [periodicSheetRescalingDerivative_det, abs_of_pos hε,
          profilePhysicalDensity_sheet_scaled profile (ne_of_gt hε)]
      _ = ε * ∫ p : ℝ × ℝ, sheetScaledDensity profile ε p ∂volume := by
        rw [integral_const_mul]
        congr 1
        unfold sheetScaledDensity
        exact (integral_indicator hwindow).symm
  rw [hmass, profileSheetScaledMass]
  ring

theorem profilePhysicalOpenSheetMass_secondOrder_remainder_tendsto_zero
    (profile : PeriodicSimpleRootProfile) :
    Tendsto (fun ε : ℝ =>
      ((standardGaussianNormalizingConstant 2 *
          ∫ x in profileOpenSheetTube,
            profilePhysicalDensity profile ε x ∂volume) -
        ε * profileSheetFirstCoefficient profile) / ε ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hidentity : (fun ε : ℝ =>
      ((standardGaussianNormalizingConstant 2 *
          ∫ x in profileOpenSheetTube,
            profilePhysicalDensity profile ε x ∂volume) -
        ε * profileSheetFirstCoefficient profile) / ε ^ 2)
      =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε => (profileSheetScaledMass profile ε -
        ε * profileSheetFirstCoefficient profile) / ε ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [profilePhysicalOpenSheetMass_eq_scaled profile hε]
  exact (profileSheetScaledMass_secondOrder_remainder_tendsto_zero profile).congr'
    hidentity.symm

theorem sineProfilePhysicalOpenSheetMass_secondOrder_remainder_tendsto_zero :
    Tendsto (fun ε : ℝ =>
      ((standardGaussianNormalizingConstant 2 *
          ∫ x in profileOpenSheetTube,
            profilePhysicalDensity
              VPSP.P1PeriodicCleanFibreSinWitness.sinePeriodicSimpleRootProfile ε x ∂volume) -
        ε * profileSheetFirstCoefficient
          VPSP.P1PeriodicCleanFibreSinWitness.sinePeriodicSimpleRootProfile) / ε ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  profilePhysicalOpenSheetMass_secondOrder_remainder_tendsto_zero
    VPSP.P1PeriodicCleanFibreSinWitness.sinePeriodicSimpleRootProfile

/-- The separately certified sine-plus-cubic-sine model has the analogous
physical sheet remainder. Its closed-tube statement is imported here without
claiming a `PeriodicSimpleRootProfile` witness that has not been constructed. -/
theorem sinePlusCubicSinePhysicalSheetMass_secondOrder_remainder_tendsto_zero :
    Tendsto (fun ε : ℝ =>
      (VPSP.N2PeriodicPerturbedSheetSecondOrder20260927.perturbedPhysicalSheetMass ε -
        ε * VPSP.N2PeriodicPerturbedSheetSecondOrder20260927.perturbedSheetFirstOrderCoefficient) /
        ε ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  VPSP.N2PeriodicPerturbedSheetSecondOrder20260927.perturbedPhysicalSheetMass_secondOrder_remainder_tendsto_zero

end
end VPSP.N2ProfileClassSheetSecondOrder20260927

#print axioms VPSP.N2ProfileClassSheetSecondOrder20260927.integral_sheetVariation_eq_zero
#print axioms VPSP.N2ProfileClassSheetSecondOrder20260927.profilePhysicalOpenSheetMass_secondOrder_remainder_tendsto_zero
#print axioms VPSP.N2ProfileClassSheetSecondOrder20260927.sineProfilePhysicalOpenSheetMass_secondOrder_remainder_tendsto_zero
#print axioms VPSP.N2ProfileClassSheetSecondOrder20260927.sinePlusCubicSinePhysicalSheetMass_secondOrder_remainder_tendsto_zero
