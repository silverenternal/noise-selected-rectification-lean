import Research.NoiseSelectedRectification.N3ProfileAmbientNormalC1FirstVariation20260927

/-!
A smooth family of ambient unit BL tests whose normal Taylor remainders have
no common modulus. This is a finite-noise obstruction to making the existing
common-Taylor proof uniform over the full C¹ test class. It does not by itself
assert failure of the normalized posterior first variation: that would also
require a lower bound after integration against the physical sheet density.
-/

namespace VPSP.N3ProfileAmbientC1NoCommonModulusObstruction20260927

open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.P1PeriodicCleanFibreClass
open VPSP.N3ProfileWeightedPhysicalTwoTerm20260927
open VPSP.N3ProfileClassPhysicalPosteriorBL20260927
open VPSP.N2ProfileClassFGeometry20260927
open VPSP.N2ProfileClassSheetSecondOrder20260927
open VPSP.N2ProfileClassPhysicalCemetery20260927
open VPSP.N2ProfileClassIsolatedSeries20260927
open VPSP.N2ProfileClassTwoTermPositivity20260927
open VPSP.N2ProfileClassFullEvidenceConsumer20260927
open VPSP.N2ProfileClassRarePosteriorRate20260927
open VPSP.N2ProfileRootBoxCountableReassembly20260927
open VPSP.P2NSRSGaussianDensityPrior
open Filter MeasureTheory Topology Set

noncomputable section

def cosineNormalTest (δ : ℝ) (z : ℝ × ℝ) : ℝ :=
  δ / 2 * (1 - Real.cos (z.2 / δ))

theorem cosineNormalTest_unitBL {δ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) :
    IsUnitBoundedLipschitz (cosineNormalTest δ) := by
  constructor
  · intro z
    have hc := Real.neg_one_le_cos (z.2 / δ)
    have hc' := Real.cos_le_one (z.2 / δ)
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · unfold cosineNormalTest
      nlinarith
    · unfold cosineNormalTest
      positivity
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have hc := Real.abs_cos_sub_cos_le (x.2 / δ) (y.2 / δ)
    have hcoord : |x.2 - y.2| ≤ dist x y := by
      rw [Prod.dist_eq, Real.dist_eq]
      exact le_max_right _ _
    change dist (cosineNormalTest δ x) (cosineNormalTest δ y) ≤
      (1 : ℝ) * dist x y
    rw [one_mul, Real.dist_eq]
    have heq : cosineNormalTest δ x - cosineNormalTest δ y =
        δ / 2 * (Real.cos (y.2 / δ) - Real.cos (x.2 / δ)) := by
      unfold cosineNormalTest
      ring
    rw [heq, abs_mul, abs_of_pos (by positivity : 0 < δ / 2)]
    have hdiv : |x.2 / δ - y.2 / δ| = |x.2 - y.2| / δ := by
      rw [← sub_div, abs_div, abs_of_pos hδ]
    calc
      δ / 2 * |Real.cos (y.2 / δ) - Real.cos (x.2 / δ)| ≤
          δ / 2 * |x.2 / δ - y.2 / δ| := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            simpa only [abs_sub_comm] using hc
      _ = |x.2 - y.2| / 2 := by rw [hdiv]; field_simp
      _ ≤ dist x y := by linarith [abs_nonneg (x.2 - y.2)]

theorem cosineNormalTest_normal_derivative_zero {δ : ℝ} (_hδ : δ ≠ 0)
    (s : ℝ) :
    HasDerivAt (fun h : ℝ => cosineNormalTest δ (s, h)) 0 0 := by
  have hinner : HasDerivAt (fun h : ℝ => h / δ) (1 / δ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).div_const δ
  have hcos : HasDerivAt (fun h : ℝ => Real.cos (h / δ)) 0 0 := by
    convert (Real.hasDerivAt_cos ((0 : ℝ) / δ)).comp (0 : ℝ) hinner using 1 <;>
      first | rfl | simp
  have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hcos
  have h' := h.const_mul (δ / 2)
  simpa [cosineNormalTest] using h'

theorem cosineNormalTest_scale_value {δ : ℝ} (hδ : δ ≠ 0) (s : ℝ) :
    cosineNormalTest δ (s, δ * Real.pi) = δ := by
  unfold cosineNormalTest
  rw [mul_div_cancel_left₀ Real.pi hδ, Real.cos_pi]
  ring

theorem cosineNormalTest_sheet_coefficient_zero
    (profile : PeriodicSimpleRootProfile) {δ : ℝ} (_hδ : δ ≠ 0) :
    sheetWeightedCoefficient profile (cosineNormalTest δ) = 0 := by
  simp [sheetWeightedCoefficient, weightedSheetLimit, cosineNormalTest]

/-- At noise scale `δ`, the normal difference quotient is exactly
`1 / π`, even though every test has normal derivative zero at the sheet. -/
theorem cosineNormalTest_scale_quotient {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    (cosineNormalTest δ (s, δ * Real.pi) -
      cosineNormalTest δ (s, 0)) / (δ * Real.pi) = 1 / Real.pi := by
  rw [cosineNormalTest_scale_value hδ.ne', show cosineNormalTest δ (s, 0) = 0 by
    simp [cosineNormalTest]]
  simp only [sub_zero]
  field_simp [hδ.ne', Real.pi_ne_zero]

/-- The smooth unit BL family has no common quadratic normal Taylor bound. -/
theorem no_common_quadratic_normal_taylor_bound (K : ℝ) (hK : 0 ≤ K) :
    ¬ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ s h : ℝ,
        |cosineNormalTest δ (s, h) - cosineNormalTest δ (s, 0) - h * 0| ≤
          K * h ^ 2 := by
  intro hTaylor
  let δ : ℝ := 1 / (2 * (K + 1) * (Real.pi ^ 2 + 1))
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : 0 < 2 * (K + 1) * (Real.pi ^ 2 + 1) := by positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδone : δ ≤ 1 := by
    dsimp [δ]
    apply (div_le_iff₀ hden).2
    nlinarith [sq_nonneg Real.pi]
  have hsmall : K * δ * Real.pi ^ 2 < 1 := by
    have heq : δ * (2 * (K + 1) * (Real.pi ^ 2 + 1)) = 1 := by
      dsimp [δ]
      field_simp
    nlinarith [sq_nonneg Real.pi]
  have h := hTaylor δ hδ hδone 0 (δ * Real.pi)
  rw [cosineNormalTest_scale_value hδ.ne', show cosineNormalTest δ (0, 0) = 0 by
    simp [cosineNormalTest]] at h
  simp only [mul_zero, sub_zero, abs_of_pos hδ] at h
  nlinarith [sq_nonneg (δ * Real.pi)]

private def cosineMoment (p : ℝ × ℝ) : ℝ :=
  1 - Real.cos p.2

private theorem cosineMoment_nonneg_le_two (p : ℝ × ℝ) :
    0 ≤ cosineMoment p ∧ cosineMoment p ≤ 2 := by
  unfold cosineMoment
  constructor
  · linarith [Real.cos_le_one p.2]
  · linarith [Real.neg_one_le_cos p.2]

private theorem cosineSheetMoment_integrable (profile : PeriodicSimpleRootProfile)
    (ε : ℝ) :
    Integrable (fun p : ℝ × ℝ => sheetScaledDensity profile ε p * cosineMoment p)
      volume := by
  apply (integrable_sheetScaledDensity profile ε).mul_bdd
  · have hc : Continuous cosineMoment := by
      unfold cosineMoment
      fun_prop
    exact hc.aestronglyMeasurable
  · filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (cosineMoment_nonneg_le_two p).1]
    exact (cosineMoment_nonneg_le_two p).2

theorem cosineSheetMoment_tendsto (profile : PeriodicSimpleRootProfile) :
    Tendsto (fun ε : ℝ =>
      ∫ p : ℝ × ℝ, sheetScaledDensity profile ε p * cosineMoment p ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, sheetLimit profile p * cosineMoment p ∂volume)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun p : ℝ × ℝ => 2 *
      (Real.exp (-(p.1 ^ 2) / 2) * Real.exp (-(p.2 ^ 2) / 8)))
  · filter_upwards with ε
    exact (cosineSheetMoment_integrable profile ε).aestronglyMeasurable
  · filter_upwards with ε
    filter_upwards with p
    have hm := cosineMoment_nonneg_le_two p
    have hgauss : sheetScaledDensity profile ε p ≤
        Real.exp (-(p.1 ^ 2) / 2) * Real.exp (-(p.2 ^ 2) / 8) := by
      by_cases hp : p ∈ sheetScaledWindow ε
      · simpa [sheetScaledDensity, Set.indicator_of_mem hp] using
          sheetScaledKernel_le_gaussian profile (le_of_lt hp)
      · simp [sheetScaledDensity, Set.indicator_of_notMem hp]
        positivity
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · calc
        sheetScaledDensity profile ε p * cosineMoment p ≤
          (Real.exp (-(p.1 ^ 2) / 2) * Real.exp (-(p.2 ^ 2) / 8)) * 2 := by
            exact mul_le_mul hgauss hm.2 hm.1
              (by positivity)
        _ = _ := by ring
    · apply mul_nonneg _ hm.1
      unfold sheetScaledDensity sheetScaledKernel
      by_cases hp : p ∈ sheetScaledWindow ε
      · rw [Set.indicator_of_mem hp]
        positivity
      · simp [Set.indicator_of_notMem hp]
  · exact integrable_sheet_gaussian_majorant.const_mul 2
  · exact Filter.Eventually.of_forall fun p =>
      (by simpa only [sheetLimit_explicit] using
        (sheetScaledDensity_tendsto profile p).mul_const (cosineMoment p))

theorem cosineSheetMoment_limit_pos (profile : PeriodicSimpleRootProfile) :
    0 < ∫ p : ℝ × ℝ, sheetLimit profile p * cosineMoment p ∂volume := by
  have hcont : Continuous (fun p : ℝ × ℝ =>
      sheetLimit profile p * cosineMoment p) := by
    rw [show (fun p : ℝ × ℝ => sheetLimit profile p * cosineMoment p) =
      fun p => (Real.exp (-(p.1 ^ 2) / 2) *
        Real.exp (-(p.2 ^ 2 * (profile.g p.1 ^ 2 + 1)) / 2)) *
          cosineMoment p from funext fun p => by rw [sheetLimit_explicit]]
    have hg : Continuous profile.g := profile.contDiff_three.continuous
    unfold cosineMoment
    fun_prop
  have hint : Integrable (fun p : ℝ × ℝ =>
      sheetLimit profile p * cosineMoment p) volume := by
    apply (integrable_sheetLimit profile).mul_bdd
    · exact (show Continuous cosineMoment by unfold cosineMoment; fun_prop).aestronglyMeasurable
    · filter_upwards with p
      rw [Real.norm_eq_abs, abs_of_nonneg (cosineMoment_nonneg_le_two p).1]
      exact (cosineMoment_nonneg_le_two p).2
  apply integral_pos_of_integrable_nonneg_nonzero hcont hint
    (x := ((0 : ℝ), Real.pi))
  · intro p
    exact mul_nonneg (sheetLimit_nonneg_le_gaussian profile p).1
      (cosineMoment_nonneg_le_two p).1
  · rw [sheetLimit_explicit]
    simp [cosineMoment, Real.cos_pi]

/-- The actual physical numerator dominates the positive rescaled sheet
contribution at every positive noise scale. -/
theorem physical_cosine_numerator_sheet_lower
    (profile : PeriodicSimpleRootProfile) {ε : ℝ}
    (hε : 0 < ε) (hεone : ε ≤ 1) :
    standardGaussianNormalizingConstant 2 * ε ^ 2 / 2 *
      (∫ p : ℝ × ℝ,
        sheetScaledDensity profile ε p * cosineMoment p ∂volume) ≤
      physicalWeightedNumerator profile (cosineNormalTest ε) ε := by
  have htest := cosineNormalTest_unitBL hε hεone
  have hnonneg : ∀ z : ℝ × ℝ, 0 ≤ cosineNormalTest ε z := by
    intro z
    unfold cosineNormalTest
    exact mul_nonneg (by positivity) (by linarith [Real.cos_le_one (z.2 / ε)])
  have hbound : ∀ z, ‖cosineNormalTest ε z‖ ≤ 1 := htest.1
  have hweighted : Integrable (fun z : ℝ × ℝ =>
      profileClassDensity profile ε z * cosineNormalTest ε z) volume :=
    integrable_profileClassDensity_mul_test profile ε htest.2.continuous hbound
  have hset : (∫ z in profileClassSheetStrip,
      profileClassDensity profile ε z * cosineNormalTest ε z ∂volume) ≤
      ∫ z : ℝ × ℝ,
        profileClassDensity profile ε z * cosineNormalTest ε z ∂volume :=
    setIntegral_le_integral hweighted (Filter.Eventually.of_forall fun z =>
      mul_nonneg (profileClassDensity_nonneg profile ε z) (hnonneg z))
  have hdensity : ∀ z : ℝ × ℝ,
      profileClassDensity profile ε z = profilePhysicalDensity profile ε z := by
    intro z
    unfold profileClassDensity profilePhysicalDensity
      VPSP.P2ProfileGaussianDensity.gaussianPrior
    congr 1
    ring_nf
  have hscaled :
      (∫ z in profileClassSheetStrip,
        profileClassDensity profile ε z * cosineNormalTest ε z ∂volume) =
      ε ^ 2 / 2 *
        ∫ p : ℝ × ℝ,
          sheetScaledDensity profile ε p * cosineMoment p ∂volume := by
    simp only [hdensity]
    change (∫ z in profileOpenSheetTube,
      profilePhysicalDensity profile ε z * cosineNormalTest ε z ∂volume) = _
    rw [physicalSheetWeightedMass_eq_scaled profile (cosineNormalTest ε) hε]
    unfold weightedSheetDensity cosineNormalTest cosineMoment
    have hfun : (fun p : ℝ × ℝ => sheetScaledDensity profile ε p *
        (ε / 2 * (1 - Real.cos ((ε * p.2) / ε)))) =
        fun p => ε / 2 * (sheetScaledDensity profile ε p *
          (1 - Real.cos p.2)) := by
      funext p
      rw [mul_div_cancel_left₀ p.2 hε.ne']
      ring
    rw [hfun, integral_const_mul]
    ring
  calc
    standardGaussianNormalizingConstant 2 * ε ^ 2 / 2 *
        (∫ p : ℝ × ℝ,
          sheetScaledDensity profile ε p * cosineMoment p ∂volume) =
        standardGaussianNormalizingConstant 2 *
          ∫ z in profileClassSheetStrip,
            profileClassDensity profile ε z * cosineNormalTest ε z ∂volume := by
          rw [hscaled]
          ring
    _ ≤ standardGaussianNormalizingConstant 2 *
        ∫ z : ℝ × ℝ,
          profileClassDensity profile ε z * cosineNormalTest ε z ∂volume :=
        mul_le_mul_of_nonneg_left hset
          (standardGaussianNormalizingConstant_pos 2).le
    _ = physicalWeightedNumerator profile (cosineNormalTest ε) ε := rfl

theorem cosine_root_coefficient_abs_le
    (profile : PeriodicSimpleRootProfile) {ε : ℝ} (hε : 0 < ε) :
    |rootWeightedCoefficient profile (cosineNormalTest ε)| ≤
      ε * ∑' i : RootLabel profile, isolatedCellCoefficient profile i := by
  have hpoint : ∀ i : RootLabel profile,
      ‖isolatedCellCoefficient profile i *
        cosineNormalTest ε (profile.periodicRootPoint i.1.1 i.2, 1)‖ ≤
        ε * isolatedCellCoefficient profile i := by
    intro i
    have hm := cosineMoment_nonneg_le_two ((0 : ℝ), 1 / ε)
    change 0 ≤ 1 - Real.cos (1 / ε) ∧
      1 - Real.cos (1 / ε) ≤ 2 at hm
    have hf : 0 ≤ cosineNormalTest ε
        (profile.periodicRootPoint i.1.1 i.2, 1) ∧
        cosineNormalTest ε
          (profile.periodicRootPoint i.1.1 i.2, 1) ≤ ε := by
      unfold cosineNormalTest
      constructor
      · exact mul_nonneg (by positivity) hm.1
      · change ε / 2 * (1 - Real.cos (1 / ε)) ≤ ε
        nlinarith [hm.2]
    rw [norm_mul, Real.norm_eq_abs,
      abs_of_pos (isolatedCellCoefficient_pos profile i),
      Real.norm_eq_abs, abs_of_nonneg hf.1]
    calc
      isolatedCellCoefficient profile i *
          cosineNormalTest ε (profile.periodicRootPoint i.1.1 i.2, 1) ≤
          isolatedCellCoefficient profile i * ε :=
        mul_le_mul_of_nonneg_left hf.2 (isolatedCellCoefficient_pos profile i).le
      _ = ε * isolatedCellCoefficient profile i := by ring
  have hsum := tsum_of_norm_bounded
    ((summable_isolatedCellCoefficient profile).mul_left ε).hasSum hpoint
  have hsum' := (summable_isolatedCellCoefficient profile).tsum_mul_left ε
  rw [hsum'] at hsum
  simpa only [rootWeightedCoefficient, Real.norm_eq_abs] using hsum

theorem cosine_root_coefficient_tendsto_zero
    (profile : PeriodicSimpleRootProfile) :
    Tendsto (fun ε : ℝ =>
      rootWeightedCoefficient profile (cosineNormalTest ε))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let A := ∑' i : RootLabel profile, isolatedCellCoefficient profile i
  have hA : 0 ≤ A := tsum_nonneg fun i =>
    (isolatedCellCoefficient_pos profile i).le
  have hε0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left inf_le_left
  have htop : Tendsto (fun ε : ℝ => ε * A) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hε0.mul_const A
  have hbot : Tendsto (fun ε : ℝ => -(ε * A)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using htop.neg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hbot htop
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have h := cosine_root_coefficient_abs_le profile (show 0 < ε from hε)
    dsimp [A] at h ⊢
    linarith [neg_abs_le
      (rootWeightedCoefficient profile (cosineNormalTest ε))]
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact le_trans (le_abs_self _) (cosine_root_coefficient_abs_le profile hε)

private def cosinePosteriorSheetLowerRate
    (profile : PeriodicSimpleRootProfile) (ε : ℝ) : ℝ :=
  (standardGaussianNormalizingConstant 2 / 2 *
    (∫ p : ℝ × ℝ,
      sheetScaledDensity profile ε p * cosineMoment p ∂volume)) /
    (profileClassFullEvidence profile ε / ε)

theorem cosinePosteriorSheetLowerRate_tendsto
    (profile : PeriodicSimpleRootProfile) :
    Tendsto (cosinePosteriorSheetLowerRate profile)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((standardGaussianNormalizingConstant 2 / 2 *
        (∫ p : ℝ × ℝ, sheetLimit profile p * cosineMoment p ∂volume)) /
          profileSheetFirstCoefficient profile)) := by
  unfold cosinePosteriorSheetLowerRate
  exact ((cosineSheetMoment_tendsto profile).const_mul
    (standardGaussianNormalizingConstant 2 / 2)).div
      (profileClassFullEvidence_firstOrder profile)
      (ne_of_gt (profileSheetFirstCoefficient_pos profile))

theorem cosinePosteriorSheetLowerRate_limit_pos
    (profile : PeriodicSimpleRootProfile) :
    0 < (standardGaussianNormalizingConstant 2 / 2 *
      (∫ p : ℝ × ℝ, sheetLimit profile p * cosineMoment p ∂volume)) /
        profileSheetFirstCoefficient profile := by
  exact div_pos (mul_pos (div_pos (standardGaussianNormalizingConstant_pos 2)
    (by norm_num)) (cosineSheetMoment_limit_pos profile))
    (profileSheetFirstCoefficient_pos profile)

theorem cosine_posterior_rate_lower
    (profile : PeriodicSimpleRootProfile) {ε : ℝ}
    (hε : 0 < ε) (hεone : ε ≤ 1)
    (hE : 0 < profileClassFullEvidence profile ε) :
    cosinePosteriorSheetLowerRate profile ε ≤
      profileClassPhysicalPosteriorExpectation profile ε
        (cosineNormalTest ε) / ε := by
  let S := ∫ p : ℝ × ℝ,
    sheetScaledDensity profile ε p * cosineMoment p ∂volume
  have hnum := physical_cosine_numerator_sheet_lower profile hε hεone
  have hdiv := div_le_div_of_nonneg_right hnum hE.le
  have hdiv' := div_le_div_of_nonneg_right hdiv hε.le
  rw [profileClassPhysicalPosteriorExpectation_normalized]
  calc
    cosinePosteriorSheetLowerRate profile ε =
        ((standardGaussianNormalizingConstant 2 * ε ^ 2 / 2 * S) /
          profileClassFullEvidence profile ε) / ε := by
        unfold cosinePosteriorSheetLowerRate S
        field_simp [hε.ne', hE.ne']
    _ ≤ (physicalWeightedNumerator profile (cosineNormalTest ε) ε /
        profileClassFullEvidence profile ε) / ε := by
        simpa only [S] using hdiv'
    _ = _ := rfl

/-- The moving smooth unit BL test has a fixed positive gap from the
pointwise first-variation coefficient. Thus the ambient C¹ first variation
cannot be uniform over the whole unit BL class. -/
theorem cosine_posterior_first_variation_uniform_gap
    (profile : PeriodicSimpleRootProfile) :
    ∃ η : ℝ, 0 < η ∧
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        η ≤ |profileClassPhysicalPosteriorExpectation profile ε
          (cosineNormalTest ε) / ε -
          rootWeightedCoefficient profile (cosineNormalTest ε) /
            profileSheetFirstCoefficient profile| := by
  let Λ := (standardGaussianNormalizingConstant 2 / 2 *
    (∫ p : ℝ × ℝ, sheetLimit profile p * cosineMoment p ∂volume)) /
      profileSheetFirstCoefficient profile
  have hΛ : 0 < Λ := cosinePosteriorSheetLowerRate_limit_pos profile
  refine ⟨Λ / 4, by positivity, ?_⟩
  have hεone : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ≤ 1 := by
    have h := (show Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) from
      tendsto_id.mono_left inf_le_left).eventually
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [h] with ε hε
    exact hε.le
  have hLower : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      Λ / 2 < cosinePosteriorSheetLowerRate profile ε := by
    exact (cosinePosteriorSheetLowerRate_tendsto profile).eventually
      (Ioi_mem_nhds (by dsimp [Λ]; linarith))
  have hRoot : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      |rootWeightedCoefficient profile (cosineNormalTest ε) /
        profileSheetFirstCoefficient profile| < Λ / 4 := by
    have ht := (cosine_root_coefficient_tendsto_zero profile).div_const
      (profileSheetFirstCoefficient profile)
    have h : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        |rootWeightedCoefficient profile (cosineNormalTest ε) /
          profileSheetFirstCoefficient profile| < Λ / 4 :=
      ht.abs.eventually (Iio_mem_nhds (by simpa using
        (show 0 < Λ / 4 by positivity)))
    exact h
  filter_upwards [self_mem_nhdsWithin, hεone,
    profileClassFullEvidence_eventually_pos profile, hLower, hRoot]
    with ε hε hεone hE hLowerε hRootε
  have hposterior := cosine_posterior_rate_lower profile hε hεone hE
  have hgap : Λ / 4 < profileClassPhysicalPosteriorExpectation profile ε
      (cosineNormalTest ε) / ε -
      rootWeightedCoefficient profile (cosineNormalTest ε) /
        profileSheetFirstCoefficient profile := by
    linarith [le_abs_self
      (rootWeightedCoefficient profile (cosineNormalTest ε) /
        profileSheetFirstCoefficient profile)]
  exact hgap.le.trans (le_abs_self _)

/-- The pointwise ambient-normal-C¹ theorem cannot be strengthened to one
test-independent first-variation threshold over every unit BL test. -/
theorem no_uniform_ambient_normalC1_first_variation
    (profile : PeriodicSimpleRootProfile) :
    ¬ (∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ f : ℝ × ℝ → ℝ, ∀ df : ℝ → ℝ,
          IsUnitBoundedLipschitz f → Continuous df →
          (∀ s : ℝ, HasDerivAt (fun h : ℝ => f (s, h)) (df s) 0) →
          |((profileClassPhysicalPosteriorExpectation profile ε f -
              sheetWeightedCoefficient profile f /
                profileSheetFirstCoefficient profile) / ε -
            (rootWeightedCoefficient profile f /
                profileSheetFirstCoefficient profile -
              (∑' i : RootLabel profile, isolatedCellCoefficient profile i) *
                sheetWeightedCoefficient profile f /
                profileSheetFirstCoefficient profile ^ 2))| < η) := by
  intro hUniform
  obtain ⟨η, hη, hgap⟩ := cosine_posterior_first_variation_uniform_gap profile
  have htest := hUniform η hη
  have hεone : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ≤ 1 := by
    have h := (show Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) from
      tendsto_id.mono_left inf_le_left).eventually
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [h] with ε hε
    exact hε.le
  have hcontra : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [self_mem_nhdsWithin, hεone, hgap, htest]
      with ε hε hεone hgapε htestε
    have hlt := htestε (cosineNormalTest ε) (fun _ => 0)
      (cosineNormalTest_unitBL hε hεone) continuous_const
      (fun s => cosineNormalTest_normal_derivative_zero hε.ne' s)
    rw [cosineNormalTest_sheet_coefficient_zero profile hε.ne'] at hlt
    simp only [zero_div, sub_zero, mul_zero] at hlt
    exact (not_lt_of_ge hgapε) hlt
  exact hcontra.exists.elim fun _ h => h

end
end VPSP.N3ProfileAmbientC1NoCommonModulusObstruction20260927

#print axioms VPSP.N3ProfileAmbientC1NoCommonModulusObstruction20260927.cosineNormalTest_unitBL
#print axioms VPSP.N3ProfileAmbientC1NoCommonModulusObstruction20260927.cosineNormalTest_normal_derivative_zero
#print axioms VPSP.N3ProfileAmbientC1NoCommonModulusObstruction20260927.cosineNormalTest_scale_quotient
#print axioms VPSP.N3ProfileAmbientC1NoCommonModulusObstruction20260927.cosineNormalTest_sheet_coefficient_zero
#print axioms VPSP.N3ProfileAmbientC1NoCommonModulusObstruction20260927.no_common_quadratic_normal_taylor_bound
#print axioms VPSP.N3ProfileAmbientC1NoCommonModulusObstruction20260927.cosineSheetMoment_tendsto
#print axioms VPSP.N3ProfileAmbientC1NoCommonModulusObstruction20260927.cosineSheetMoment_limit_pos
#print axioms VPSP.N3ProfileAmbientC1NoCommonModulusObstruction20260927.physical_cosine_numerator_sheet_lower
#print axioms VPSP.N3ProfileAmbientC1NoCommonModulusObstruction20260927.cosine_root_coefficient_tendsto_zero
#print axioms VPSP.N3ProfileAmbientC1NoCommonModulusObstruction20260927.cosine_posterior_first_variation_uniform_gap
#print axioms VPSP.N3ProfileAmbientC1NoCommonModulusObstruction20260927.no_uniform_ambient_normalC1_first_variation
