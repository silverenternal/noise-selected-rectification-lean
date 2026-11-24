import Research.NoiseSelectedRectification.N3ProfileUniformNormalTaylorRemainder20260927
import Research.NoiseSelectedRectification.N3ProfileWeightedSheetAutomaticIntegrability20260927
import Research.NoiseSelectedRectification.N3ProfilePhysicalUniformBLRate20260927
import Research.NoiseSelectedRectification.N3ProfileWeightedPhysicalTwoTerm20260927
import Research.NoiseSelectedRectification.N3ProfileTangentialSheetL1Variation20260927

/-! Uniform first variation of the actual moving-sheet weighted numerator for
ambient unit BL tests with one common quadratic normal Taylor remainder. -/

namespace VPSP.N3ProfileUniformAmbientWeightedSheetVariation20260927

open Filter MeasureTheory Set Topology
open VPSP.P1PeriodicCleanFibreClass
open VPSP.N2ProfileClassFGeometry20260927
open VPSP.N2ProfileClassSheetSecondOrder20260927
open VPSP.N2PeriodicExplicitSheetSecondOrderAtoms20260927
open VPSP.N3ProfileWeightedSheetDifferenceQuotient20260927
open VPSP.N3ProfileWeightedSheetAutomaticIntegrability20260927
open VPSP.N3ProfileUniformNormalTaylorRemainder20260927
open VPSP.N3ProfilePhysicalUniformBLRate20260927
open VPSP.N3ProfileTangentialSheetL1Variation20260927
open VPSP.N3ProfileWeightedSheetOddCancellation20260927
open VPSP.N3ProfileWeightedPhysicalTwoTerm20260927
open VPSP.N3ProfileClassPhysicalPosteriorBL20260927
open VPSP.N2ProfileClassPhysicalCemetery20260927
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.P2NSRSGaussianDensityPrior

noncomputable section

private def formalVariation (profile : PeriodicSimpleRootProfile)
    (f : ℝ × ℝ → ℝ) (df : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  sheetVariation profile p * f (p.1, 0) +
    sheetLimit profile p * (p.2 * df p.1)

private theorem weighted_quotient_error_pointwise
    (profile : PeriodicSimpleRootProfile) (f : ℝ × ℝ → ℝ)
    (df : ℝ → ℝ) (K : ℝ)
    (hK : 0 ≤ K)
    (hbound : ∀ z : ℝ × ℝ, |f z| ≤ 1)
    (hLip : ∀ s h : ℝ, |f (s, h) - f (s, 0)| ≤ |h|)
    (hTaylor : ∀ s h : ℝ,
      |f (s, h) - f (s, 0) - h * df s| ≤ K * h ^ 2)
    {ε : ℝ} (hε : 0 < ε) (hεone : ε ≤ 1) (p : ℝ × ℝ) :
    |weightedProfileSheetDifferenceQuotient profile f ε p -
      formalVariation profile f df p| ≤
      |profileSheetDifferenceQuotient profile ε p - sheetVariation profile p| +
        ε * sheetQuotientMomentMajorant p +
        K * ε * sheetQuotientMajorant p := by
  let Q := profileSheetDifferenceQuotient profile ε p
  let V := sheetVariation profile p
  let fε := f (p.1, ε * p.2)
  let f0 := f (p.1, 0)
  let L := sheetLimit profile p
  let R := (fε - f0) / ε - p.2 * df p.1
  have hQ : |Q| ≤ sheetQuotientMajorant p := by
    simpa only [Real.norm_eq_abs, Q] using
      profileSheetDifferenceQuotient_le_majorant profile hε hεone p
  have hmove : |fε - f0| ≤ ε * |p.2| := by
    simpa [fε, f0, abs_mul, abs_of_pos hε] using hLip p.1 (ε * p.2)
  have hfirst : |(Q - V) * f0| ≤ |Q - V| := by
    rw [abs_mul]
    simpa [f0] using mul_le_mul_of_nonneg_left (hbound (p.1, 0)) (abs_nonneg (Q - V))
  have hsecond : |Q * (fε - f0)| ≤ ε * sheetQuotientMomentMajorant p := by
    rw [abs_mul]
    calc
      |Q| * |fε - f0| ≤ sheetQuotientMajorant p * (ε * |p.2|) := by
        apply mul_le_mul hQ hmove (abs_nonneg _) (by unfold sheetQuotientMajorant; positivity)
      _ = ε * sheetQuotientMomentMajorant p := by
        unfold sheetQuotientMomentMajorant
        ring
  have hthird : |L * R| ≤ K * ε * sheetQuotientMajorant p := by
    simpa [L, R, fε, f0] using normal_trace_remainder_le_sheetQuotientMajorant
      profile f df K hK hTaylor hε p
  have halg : weightedProfileSheetDifferenceQuotient profile f ε p -
      formalVariation profile f df p =
        (Q - V) * f0 + Q * (fε - f0) + L * R := by
    unfold weightedProfileSheetDifferenceQuotient formalVariation
    dsimp [Q, V, fε, f0, L, R]
    ring
  rw [halg]
  calc
    |(Q - V) * f0 + Q * (fε - f0) + L * R| ≤
      |(Q - V) * f0| + |Q * (fε - f0)| + |L * R| := by
        calc
          _ ≤ |(Q - V) * f0 + Q * (fε - f0)| + |L * R| := abs_add_le _ _
          _ ≤ (|(Q - V) * f0| + |Q * (fε - f0)|) + |L * R| := by
            gcongr
            exact abs_add_le _ _
          _ = _ := by ring
    _ ≤ |Q - V| + ε * sheetQuotientMomentMajorant p +
          K * ε * sheetQuotientMajorant p := by
      linarith [hfirst, hsecond, hthird]


private theorem weighted_quotient_integrable
    (profile : PeriodicSimpleRootProfile) (f : ℝ × ℝ → ℝ)
    (hf : Continuous f)
    (hbound : ∀ z : ℝ × ℝ, |f z| ≤ 1)
    (hLip : ∀ s h : ℝ, |f (s, h) - f (s, 0)| ≤ |h|)
    {ε : ℝ} (hε : 0 < ε) (hεone : ε ≤ 1) :
    Integrable (weightedProfileSheetDifferenceQuotient profile f ε) volume := by
  have hkernel : Continuous (sheetScaledKernel profile ε) := by
    unfold sheetScaledKernel
    have hg : Continuous profile.g := profile.contDiff_three.continuous
    fun_prop
  have hset : MeasurableSet (sheetScaledWindow ε) := by
    unfold sheetScaledWindow
    exact measurableSet_lt (by fun_prop :
      Measurable fun p : ℝ × ℝ => |ε * p.2|) measurable_const
  have hscaled : AEStronglyMeasurable (sheetScaledDensity profile ε) volume :=
    hkernel.aestronglyMeasurable.indicator hset
  have hlimit : AEStronglyMeasurable (sheetLimit profile) volume := by
    unfold sheetLimit sheetScaledKernel
    have hg : Continuous profile.g := profile.contDiff_three.continuous
    fun_prop
  have hq : AEStronglyMeasurable (profileSheetDifferenceQuotient profile ε)
      volume := by
    unfold profileSheetDifferenceQuotient
    exact (hscaled.sub hlimit).div₀ aestronglyMeasurable_const
  have hfε : AEStronglyMeasurable
      (fun p : ℝ × ℝ => f (p.1, ε * p.2)) volume := by
    have hc : Continuous (fun p : ℝ × ℝ => f (p.1, ε * p.2)) := by
      apply hf.comp
      fun_prop
    exact hc.aestronglyMeasurable
  have hf₀ : AEStronglyMeasurable
      (fun p : ℝ × ℝ => f (p.1, 0)) volume := by
    have hc : Continuous (fun p : ℝ × ℝ => f (p.1, 0)) := by
      apply hf.comp
      fun_prop
    exact hc.aestronglyMeasurable
  have hmeas : AEStronglyMeasurable
      (weightedProfileSheetDifferenceQuotient profile f ε) volume := by
    unfold weightedProfileSheetDifferenceQuotient
    exact (hq.mul hfε).add ((hlimit.mul (hfε.sub hf₀)).div₀
      aestronglyMeasurable_const)
  apply (integrable_sheetQuotientMajorant.const_mul 2).mono' hmeas
  exact Filter.Eventually.of_forall fun p => by
    simpa only [Real.norm_eq_abs, one_add_one_eq_two] using
      weightedProfileSheetDifferenceQuotient_le_majorant profile f
        (M := 1) (D := 1) (by norm_num) hbound
        (by intro s h; simpa using hLip s h) hε hεone p

private theorem formalVariation_integrable
    (profile : PeriodicSimpleRootProfile) (f : ℝ × ℝ → ℝ)
    (df : ℝ → ℝ) (hf : Continuous f) (hdf : Continuous df)
    (hbound : ∀ z : ℝ × ℝ, |f z| ≤ 1)
    (hdfbound : ∀ s, |df s| ≤ 1) :
    Integrable (formalVariation profile f df) volume := by
  have h₀ := integrable_sheetVariation_mul_bounded_trace profile f hf hbound
  have h₁ := integrable_sheetLimit_normal_mul_bounded_trace profile df hdf hdfbound
  have heq : (fun p : ℝ × ℝ =>
      sheetVariation profile p * f (p.1, 0) +
        sheetLimit profile p * p.2 * df p.1) =
      formalVariation profile f df := by
    funext p
    unfold formalVariation
    ring
  rw [← heq]
  exact h₀.add h₁

private theorem quotient_kernel_difference_integrable
    (profile : PeriodicSimpleRootProfile)
    {ε : ℝ} (hε : 0 < ε) (hεone : ε ≤ 1) :
    Integrable (fun p : ℝ × ℝ =>
      |profileSheetDifferenceQuotient profile ε p - sheetVariation profile p|)
      volume := by
  have hkernel : Continuous (sheetScaledKernel profile ε) := by
    unfold sheetScaledKernel
    have hg : Continuous profile.g := profile.contDiff_three.continuous
    fun_prop
  have hset : MeasurableSet (sheetScaledWindow ε) := by
    unfold sheetScaledWindow
    exact measurableSet_lt (by fun_prop :
      Measurable fun p : ℝ × ℝ => |ε * p.2|) measurable_const
  have hq : AEStronglyMeasurable
      (profileSheetDifferenceQuotient profile ε) volume := by
    unfold profileSheetDifferenceQuotient sheetScaledDensity
    exact ((hkernel.aestronglyMeasurable.indicator hset).sub
      (by unfold sheetLimit sheetScaledKernel
          have hg : Continuous profile.g := profile.contDiff_three.continuous
          fun_prop : AEStronglyMeasurable (sheetLimit profile) volume)).div₀
            aestronglyMeasurable_const
  have hi : Integrable (profileSheetDifferenceQuotient profile ε) volume :=
    integrable_sheetQuotientMajorant.mono' hq
      (Filter.Eventually.of_forall fun p =>
        profileSheetDifferenceQuotient_le_majorant profile hε hεone p)
  simpa only [Real.norm_eq_abs, Pi.sub_apply] using
    (hi.sub (integrable_sheetVariation profile)).norm

/-- A common quadratic normal Taylor constant gives a test-independent bound
for the actual weighted moving-sheet first quotient. The first error is the
unweighted physical sheet-kernel L¹ discrepancy. -/
theorem weighted_sheet_integral_uniform_error_le
    (profile : PeriodicSimpleRootProfile) (f : ℝ × ℝ → ℝ)
    (df : ℝ → ℝ) (K : ℝ)
    (hf : Continuous f) (hdf : Continuous df) (hK : 0 ≤ K)
    (hbound : ∀ z : ℝ × ℝ, |f z| ≤ 1)
    (hdfbound : ∀ s, |df s| ≤ 1)
    (hLip : ∀ s h : ℝ, |f (s, h) - f (s, 0)| ≤ |h|)
    (hTaylor : ∀ s h : ℝ,
      |f (s, h) - f (s, 0) - h * df s| ≤ K * h ^ 2)
    {ε : ℝ} (hε : 0 < ε) (hεone : ε ≤ 1) :
    |∫ p : ℝ × ℝ,
      weightedProfileSheetDifferenceQuotient profile f ε p ∂volume| ≤
      (∫ p : ℝ × ℝ,
        |profileSheetDifferenceQuotient profile ε p - sheetVariation profile p|
          ∂volume) +
        ε * (∫ p : ℝ × ℝ, sheetQuotientMomentMajorant p ∂volume) +
        K * ε * (∫ p : ℝ × ℝ, sheetQuotientMajorant p ∂volume) := by
  let W := weightedProfileSheetDifferenceQuotient profile f ε
  let F := formalVariation profile f df
  let E := fun p : ℝ × ℝ =>
    |profileSheetDifferenceQuotient profile ε p - sheetVariation profile p| +
      ε * sheetQuotientMomentMajorant p +
      K * ε * sheetQuotientMajorant p
  have hW : Integrable W volume := weighted_quotient_integrable
    profile f hf hbound hLip hε hεone
  have hF : Integrable F volume := formalVariation_integrable
    profile f df hf hdf hbound hdfbound
  have hE : Integrable E volume := by
    exact ((quotient_kernel_difference_integrable profile hε hεone).add
      (integrable_sheetQuotientMomentMajorant.const_mul ε)).add
      (integrable_sheetQuotientMajorant.const_mul (K * ε))
  have hzero : (∫ p : ℝ × ℝ, F p ∂volume) = 0 := by
    have h := integral_formal_weighted_sheet_firstVariation_eq_zero
      profile (fun s => f (s, 0)) df
      (integrable_sheetVariation_mul_bounded_trace profile f hf hbound)
      (integrable_sheetLimit_normal_mul_bounded_trace profile df hdf hdfbound)
    convert h using 1
    congr 1
    funext p
    unfold F formalVariation
    ring
  have herr : |∫ p : ℝ × ℝ, W p - F p ∂volume| ≤
      ∫ p : ℝ × ℝ, E p ∂volume := by
    calc
      |∫ p : ℝ × ℝ, W p - F p ∂volume| ≤
          ∫ p : ℝ × ℝ, |W p - F p| ∂volume := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun p => W p - F p)
      _ ≤ ∫ p : ℝ × ℝ, E p ∂volume := by
        apply integral_mono (hW.sub hF).abs hE
        intro p
        exact weighted_quotient_error_pointwise profile f df K hK
          hbound hLip hTaylor hε hεone p
  have hrewrite : (∫ p : ℝ × ℝ, W p - F p ∂volume) =
      ∫ p : ℝ × ℝ, W p ∂volume := by
    rw [integral_sub hW hF, hzero, sub_zero]
  rw [hrewrite] at herr
  have hEeq : (∫ p : ℝ × ℝ, E p ∂volume) =
      (∫ p : ℝ × ℝ,
        |profileSheetDifferenceQuotient profile ε p - sheetVariation profile p|
          ∂volume) +
      ε * (∫ p : ℝ × ℝ, sheetQuotientMomentMajorant p ∂volume) +
      K * ε * (∫ p : ℝ × ℝ, sheetQuotientMajorant p ∂volume) := by
    let a : ℝ × ℝ → ℝ := fun p =>
      |profileSheetDifferenceQuotient profile ε p - sheetVariation profile p|
    let b : ℝ × ℝ → ℝ := fun p => ε * sheetQuotientMomentMajorant p
    let c : ℝ × ℝ → ℝ := fun p => (K * ε) * sheetQuotientMajorant p
    have ha : Integrable a volume := quotient_kernel_difference_integrable profile hε hεone
    have hb : Integrable b volume := integrable_sheetQuotientMomentMajorant.const_mul ε
    have hc : Integrable c volume := integrable_sheetQuotientMajorant.const_mul (K * ε)
    have hsum : (∫ p : ℝ × ℝ, (a p + b p) + c p ∂volume) =
        (∫ p : ℝ × ℝ, a p ∂volume) +
        (∫ p : ℝ × ℝ, b p ∂volume) +
        (∫ p : ℝ × ℝ, c p ∂volume) := by
      change (∫ p : ℝ × ℝ, ((a + b) + c) p ∂volume) = _
      rw [integral_add' (ha.add hb) hc, integral_add' ha hb]
    simpa only [a, b, c, integral_const_mul] using hsum
  simpa only [W, hEeq] using herr


/-- One noise threshold works for every ambient unit-bounded test whose
normal Taylor remainder has the same quadratic constant `K`. -/
theorem weighted_sheet_integral_uniform_firstVariation
    (profile : PeriodicSimpleRootProfile) (K : ℝ) (hK : 0 ≤ K)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ f : ℝ × ℝ → ℝ, ∀ df : ℝ → ℝ,
        Continuous f → Continuous df →
        (∀ z : ℝ × ℝ, |f z| ≤ 1) →
        (∀ s, |df s| ≤ 1) →
        (∀ s h : ℝ, |f (s, h) - f (s, 0)| ≤ |h|) →
        (∀ s h : ℝ,
          |f (s, h) - f (s, 0) - h * df s| ≤ K * h ^ 2) →
        |∫ p : ℝ × ℝ,
          weightedProfileSheetDifferenceQuotient profile f ε p ∂volume| < η := by
  let C := (∫ p : ℝ × ℝ, sheetQuotientMomentMajorant p ∂volume) +
    K * (∫ p : ℝ × ℝ, sheetQuotientMajorant p ∂volume)
  have hL1 := (profileSheetDifferenceQuotient_L1_tendsto profile).eventually
    (Iio_mem_nhds (half_pos hη))
  have hεC : Tendsto (fun ε : ℝ => ε * C) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    change Tendsto (fun ε : ℝ => ε * C)
      (𝓝 (0 : ℝ) ⊓ 𝓟 (Ioi (0 : ℝ))) (𝓝 (0 : ℝ))
    simpa only [zero_mul, id_eq] using
      ((tendsto_id.mono_left inf_le_left).mul_const C :
        Tendsto (fun ε : ℝ => ε * C)
          (𝓝 (0 : ℝ) ⊓ 𝓟 (Ioi (0 : ℝ))) (𝓝 (0 * C)))
  have hsmall := hεC.eventually (Iio_mem_nhds (half_pos hη))
  filter_upwards [self_mem_nhdsWithin,
    (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left),
    hL1, hsmall] with ε hε hεone hkernel hnormal
  intro f df hf hdf hbound hdfbound hLip hTaylor
  have hbound' := weighted_sheet_integral_uniform_error_le
    profile f df K hf hdf hK hbound hdfbound hLip hTaylor hε hεone
  have hrewrite :
      (∫ p : ℝ × ℝ,
        |profileSheetDifferenceQuotient profile ε p - sheetVariation profile p|
          ∂volume) +
        ε * (∫ p : ℝ × ℝ, sheetQuotientMomentMajorant p ∂volume) +
        K * ε * (∫ p : ℝ × ℝ, sheetQuotientMajorant p ∂volume) =
      (∫ p : ℝ × ℝ,
        |profileSheetDifferenceQuotient profile ε p - sheetVariation profile p|
          ∂volume) + ε * C := by
    dsimp [C]
    ring
  rw [hrewrite] at hbound'
  have hkernel' : (∫ p : ℝ × ℝ,
      |profileSheetDifferenceQuotient profile ε p - sheetVariation profile p|
        ∂volume) < η / 2 := by
    simpa only [Real.norm_eq_abs] using hkernel
  linarith


/-- Exact finite-noise identity between the weighted quotient and the actual
Gaussian-prior numerator on the moving physical sheet. -/
theorem physical_weighted_sheet_remainder_eq_quotient
    (profile : PeriodicSimpleRootProfile) (f : ℝ × ℝ → ℝ)
    (hf : Continuous f) (hbound : ∀ z : ℝ × ℝ, |f z| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    (standardGaussianNormalizingConstant 2 *
        ∫ z in profileClassSheetStrip,
          profileClassDensity profile ε z * f z ∂volume -
      ε * sheetWeightedCoefficient profile f) / ε ^ 2 =
      standardGaussianNormalizingConstant 2 *
        ∫ p : ℝ × ℝ,
          weightedProfileSheetDifferenceQuotient profile f ε p ∂volume := by
  have hdensity : ∀ z : ℝ × ℝ,
      profileClassDensity profile ε z = profilePhysicalDensity profile ε z := by
    intro z
    unfold profileClassDensity profilePhysicalDensity
      VPSP.P2ProfileGaussianDensity.gaussianPrior
    congr 1
    ring
  have hintScaled : Integrable (weightedSheetDensity profile f ε) volume := by
    unfold weightedSheetDensity
    apply (integrable_sheetScaledDensity profile ε).mul_bdd
    · have hc : Continuous (fun p : ℝ × ℝ => f (p.1, ε * p.2)) := by
        apply hf.comp
        fun_prop
      exact hc.aestronglyMeasurable
    · filter_upwards with p
      simpa only [Real.norm_eq_abs] using hbound (p.1, ε * p.2)
  have hintLimit : Integrable (weightedSheetLimit profile f) volume := by
    unfold weightedSheetLimit
    apply (integrable_sheetLimit profile).mul_bdd
    · have hc : Continuous (fun p : ℝ × ℝ => f (p.1, 0)) := by
        apply hf.comp
        fun_prop
      exact hc.aestronglyMeasurable
    · filter_upwards with p
      simpa only [Real.norm_eq_abs] using hbound (p.1, 0)
  simp only [hdensity]
  change ((standardGaussianNormalizingConstant 2 *
      ∫ z in profileOpenSheetTube,
        profilePhysicalDensity profile ε z * f z ∂volume) -
      ε * sheetWeightedCoefficient profile f) / ε ^ 2 = _
  rw [physicalSheetWeightedMass_eq_scaled profile f hε]
  unfold sheetWeightedCoefficient weightedSheetLimit
  have hqint : (∫ p : ℝ × ℝ,
      weightedProfileSheetDifferenceQuotient profile f ε p ∂volume) =
      ((∫ p : ℝ × ℝ, weightedSheetDensity profile f ε p ∂volume) -
        ∫ p : ℝ × ℝ, sheetLimit profile p * f (p.1, 0) ∂volume) / ε := by
    have hpoint : (fun p : ℝ × ℝ =>
        weightedProfileSheetDifferenceQuotient profile f ε p) =
        fun p => (weightedSheetDensity profile f ε p -
          weightedSheetLimit profile f p) / ε := by
      funext p
      rw [weightedProfileSheetDifferenceQuotient_eq_weighted_sub
        profile f (ne_of_gt hε) p]
      rfl
    rw [hpoint, integral_div, integral_sub hintScaled hintLimit]
    rfl
  rw [hqint]
  field_simp [ne_of_gt hε]

/-- One threshold controls the actual moving-sheet weighted physical
numerator for every ambient unit BL test sharing the same quadratic normal
Taylor constant. The sheet contributes no uniform second-order coefficient
within this test class. -/
theorem physical_weighted_sheet_uniform_firstVariation
    (profile : PeriodicSimpleRootProfile) (K : ℝ) (hK : 0 ≤ K)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ f : ℝ × ℝ → ℝ, ∀ df : ℝ → ℝ,
        IsUnitBoundedLipschitz f → Continuous df →
        (∀ s, |df s| ≤ 1) →
        (∀ s h : ℝ,
          |f (s, h) - f (s, 0) - h * df s| ≤ K * h ^ 2) →
        |(standardGaussianNormalizingConstant 2 *
            ∫ z in profileClassSheetStrip,
              profileClassDensity profile ε z * f z ∂volume -
          ε * sheetWeightedCoefficient profile f) / ε ^ 2| < η := by
  have hnorm : 0 < standardGaussianNormalizingConstant 2 :=
    standardGaussianNormalizingConstant_pos 2
  have h := weighted_sheet_integral_uniform_firstVariation profile K hK
    (div_pos hη hnorm)
  filter_upwards [h, self_mem_nhdsWithin,
    (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)]
    with ε hεuniform hε hεone
  intro f df htest hdf hdfbound hTaylor
  have hbound : ∀ z : ℝ × ℝ, |f z| ≤ 1 := by
    intro z
    simpa only [Real.norm_eq_abs] using htest.1 z
  have hLip : ∀ s h : ℝ, |f (s, h) - f (s, 0)| ≤ |h| := by
    intro s h
    simpa using unitBL_normal_lipschitz htest s h
  have hsmall := hεuniform f df htest.2.continuous hdf hbound
    hdfbound hLip hTaylor
  rw [physical_weighted_sheet_remainder_eq_quotient profile f
    htest.2.continuous hbound hε]
  rw [abs_mul, abs_of_pos hnorm]
  have hmul := mul_lt_mul_of_pos_left hsmall hnorm
  have heq : standardGaussianNormalizingConstant 2 *
      (η / standardGaussianNormalizingConstant 2) = η := by
    field_simp [hnorm.ne']
  simpa only [heq] using hmul

end
end VPSP.N3ProfileUniformAmbientWeightedSheetVariation20260927
#print axioms VPSP.N3ProfileUniformAmbientWeightedSheetVariation20260927.weighted_sheet_integral_uniform_error_le
#print axioms VPSP.N3ProfileUniformAmbientWeightedSheetVariation20260927.weighted_sheet_integral_uniform_firstVariation
#print axioms VPSP.N3ProfileUniformAmbientWeightedSheetVariation20260927.physical_weighted_sheet_uniform_firstVariation
