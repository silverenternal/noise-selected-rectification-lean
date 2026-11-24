import Research.NoiseSelectedRectification.N3ProfileWeightedSheetOddCancellation20260927

/-! Dominated first variation for a bounded observable on the actual
profile-class physical sheet.  The normal Lipschitz bound is stated directly
so its uniformity is visible on the noncompact sheet. -/

namespace VPSP.N3ProfileWeightedSheetDifferenceQuotient20260927

open Filter MeasureTheory Set Topology
open VPSP.P1PeriodicCleanFibreClass
open VPSP.N2ProfileClassFGeometry20260927
open VPSP.N2ProfileClassSheetSecondOrder20260927
open VPSP.N2PeriodicExplicitSheetSecondOrderAtoms20260927
open VPSP.P1PeriodicMixedCodimensionRescaledSheet
open VPSP.N3ProfileWeightedSheetOddCancellation20260927

noncomputable section

def weightedProfileSheetDifferenceQuotient
    (profile : PeriodicSimpleRootProfile) (f : ℝ × ℝ → ℝ)
    (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  profileSheetDifferenceQuotient profile ε p * f (p.1, ε * p.2) +
    sheetLimit profile p * (f (p.1, ε * p.2) - f (p.1, 0)) / ε

/-- The weighted quotient is exactly the derivative of the actual rescaled
physical numerator, including the moving sheet indicator. -/
theorem weightedProfileSheetDifferenceQuotient_eq_weighted_sub
    (profile : PeriodicSimpleRootProfile) (f : ℝ × ℝ → ℝ)
    {ε : ℝ} (hε : ε ≠ 0) (p : ℝ × ℝ) :
    weightedProfileSheetDifferenceQuotient profile f ε p =
      (sheetScaledDensity profile ε p * f (p.1, ε * p.2) -
        sheetLimit profile p * f (p.1, 0)) / ε := by
  unfold weightedProfileSheetDifferenceQuotient profileSheetDifferenceQuotient
  field_simp [hε]
  ring

/-- A bounded normal difference quotient is the only observable-specific
addition to the existing unweighted sheet majorant. -/
theorem weightedProfileSheetDifferenceQuotient_le_majorant
    (profile : PeriodicSimpleRootProfile) (f : ℝ × ℝ → ℝ)
    {M D : ℝ} (hD : 0 ≤ D)
    (hbound : ∀ z : ℝ × ℝ, |f z| ≤ M)
    (hLip : ∀ s h : ℝ, |f (s, h) - f (s, 0)| ≤ D * |h|)
    {ε : ℝ} (hε : 0 < ε) (hεone : ε ≤ 1) (p : ℝ × ℝ) :
    ‖weightedProfileSheetDifferenceQuotient profile f ε p‖ ≤
      (M + D) * sheetQuotientMajorant p := by
  let G := periodicSheetRescaledMajorant p
  let Q := sheetQuotientMajorant p
  have hG : 0 ≤ G := by unfold G periodicSheetRescaledMajorant; positivity
  have hQmajor : |p.2| * G ≤ Q := by
    change |p.2| * periodicSheetRescaledMajorant p ≤ sheetQuotientMajorant p
    rw [sheetQuotientMajorant_eq]
    change |p.2| * G ≤
      (2 * |p.2| ^ 3 + p.2 ^ 2 + |p.2| ^ 4 + 2 * |p.2|) * G
    apply mul_le_mul_of_nonneg_right _ hG
    have hpow3 : 0 ≤ |p.2| ^ 3 := by positivity
    have hpow4 : 0 ≤ |p.2| ^ 4 := by positivity
    nlinarith [sq_nonneg p.2, abs_nonneg p.2]
  have hQ : 0 ≤ Q := (mul_nonneg (abs_nonneg p.2) hG).trans hQmajor
  have hkernel := profileSheetDifferenceQuotient_le_majorant
    profile hε hεone p
  have hobs : |(f (p.1, ε * p.2) - f (p.1, 0)) / ε| ≤
      D * |p.2| := by
    rw [abs_div, abs_of_pos hε]
    calc
      |f (p.1, ε * p.2) - f (p.1, 0)| / ε ≤
          (D * |ε * p.2|) / ε :=
        div_le_div_of_nonneg_right (hLip p.1 (ε * p.2)) hε.le
      _ = D * |p.2| := by
        rw [abs_mul, abs_of_pos hε]
        field_simp [hε.ne']
  have hlim := sheetLimit_nonneg_le_gaussian profile p
  have hfirst : |profileSheetDifferenceQuotient profile ε p *
      f (p.1, ε * p.2)| ≤ M * Q := by
    rw [abs_mul]
    have h1 : |profileSheetDifferenceQuotient profile ε p| ≤ Q := by
      simpa only [Real.norm_eq_abs] using hkernel
    calc
      _ ≤ Q * M := mul_le_mul h1 (hbound _) (abs_nonneg _) hQ
      _ = M * Q := by ring
  have hsecond : |sheetLimit profile p *
      ((f (p.1, ε * p.2) - f (p.1, 0)) / ε)| ≤
      D * |p.2| * G := by
    rw [abs_mul, abs_of_nonneg hlim.1]
    calc
      _ ≤ G * (D * |p.2|) :=
        mul_le_mul hlim.2 hobs (abs_nonneg _) hG
      _ = D * |p.2| * G := by ring
  rw [Real.norm_eq_abs]
  unfold weightedProfileSheetDifferenceQuotient
  calc
    |profileSheetDifferenceQuotient profile ε p * f (p.1, ε * p.2) +
      sheetLimit profile p * (f (p.1, ε * p.2) - f (p.1, 0)) / ε| ≤
        |profileSheetDifferenceQuotient profile ε p * f (p.1, ε * p.2)| +
          |sheetLimit profile p *
            ((f (p.1, ε * p.2) - f (p.1, 0)) / ε)| := by
      have hid : sheetLimit profile p *
          (f (p.1, ε * p.2) - f (p.1, 0)) / ε =
          sheetLimit profile p *
            ((f (p.1, ε * p.2) - f (p.1, 0)) / ε) := by ring
      rw [hid]
      exact abs_add_le _ _
    _ ≤ M * Q + D * |p.2| * G := add_le_add hfirst hsecond
    _ ≤ M * Q + D * Q := by
      have h := mul_le_mul_of_nonneg_left hQmajor hD
      calc
        M * Q + D * |p.2| * G = D * (|p.2| * G) + M * Q := by ring
        _ ≤ D * Q + M * Q := add_le_add_left h _
        _ = M * Q + D * Q := by ring
    _ = (M + D) * Q := by ring

/-- Pointwise weighted first variation. The test derivative contributes the
additional odd `u ∂₂f(s,0)` term. -/
theorem weightedProfileSheetDifferenceQuotient_tendsto
    (profile : PeriodicSimpleRootProfile) (f : ℝ × ℝ → ℝ)
    (df : ℝ → ℝ)
    (hderiv : ∀ s : ℝ, HasDerivAt (fun h : ℝ => f (s, h)) (df s) 0)
    (p : ℝ × ℝ) :
    Tendsto (fun ε : ℝ => weightedProfileSheetDifferenceQuotient profile f ε p)
      (𝓝[>] (0 : ℝ))
      (𝓝 (sheetVariation profile p * f (p.1, 0) +
        sheetLimit profile p * (p.2 * df p.1))) := by
  have hlin : HasDerivAt (fun ε : ℝ => ε * p.2) p.2 0 := by
    convert (hasDerivAt_id (0 : ℝ)).mul_const p.2 using 1
    all_goals first | rfl | simp
  have hcomp : HasDerivAt (fun ε : ℝ => f (p.1, ε * p.2))
      (p.2 * df p.1) 0 := by
    have houter : HasDerivAt (fun h : ℝ => f (p.1, h))
        (df p.1) (0 * p.2) := by simpa using hderiv p.1
    simpa only [Function.comp_def, mul_comm] using houter.comp 0 hlin
  have hobs : Tendsto (fun ε : ℝ => f (p.1, ε * p.2))
      (𝓝[>] (0 : ℝ)) (𝓝 (f (p.1, 0))) := by
    have htmp : Tendsto (fun ε : ℝ => f (p.1, ε * p.2))
        (𝓝[>] (0 : ℝ)) (𝓝 (f (p.1, 0 * p.2))) :=
      hcomp.continuousAt.tendsto.mono_left inf_le_left
    simpa using htmp
  have hslope : Tendsto (fun ε : ℝ =>
      (f (p.1, ε * p.2) - f (p.1, 0)) / ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (p.2 * df p.1)) := by
    have h := hcomp.tendsto_slope_zero_right
    convert h using 1
    ext ε
    simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hkernel := profileSheetDifferenceQuotient_tendsto profile p
  have hsecond : Tendsto (fun ε : ℝ =>
      sheetLimit profile p * (f (p.1, ε * p.2) - f (p.1, 0)) / ε)
      (𝓝[>] (0 : ℝ))
      (𝓝 (sheetLimit profile p * (p.2 * df p.1))) := by
    convert (tendsto_const_nhds.mul hslope) using 1
    ext ε
    ring
  unfold weightedProfileSheetDifferenceQuotient
  exact (hkernel.mul hobs).add hsecond

/-- The weighted sheet difference quotient obeys DCT under a bounded test
and one uniform normal Lipschitz constant.  The two explicit integrability
premises identify the odd limit with the separately proved cancellation. -/
theorem weightedProfileSheetDifferenceQuotient_integral_tendsto_zero
    (profile : PeriodicSimpleRootProfile) (f : ℝ × ℝ → ℝ)
    (df : ℝ → ℝ)
    (hf : Continuous f)
    {M D : ℝ} (hD : 0 ≤ D)
    (hbound : ∀ z : ℝ × ℝ, |f z| ≤ M)
    (hLip : ∀ s h : ℝ, |f (s, h) - f (s, 0)| ≤ D * |h|)
    (hderiv : ∀ s : ℝ, HasDerivAt (fun h : ℝ => f (s, h)) (df s) 0)
    (h₀ : Integrable (fun p : ℝ × ℝ =>
      sheetVariation profile p * f (p.1, 0)) volume)
    (h₁ : Integrable (fun p : ℝ × ℝ =>
      sheetLimit profile p * p.2 * df p.1) volume) :
    Tendsto (fun ε : ℝ =>
      ∫ p : ℝ × ℝ, weightedProfileSheetDifferenceQuotient profile f ε p ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hmeas : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable
        (weightedProfileSheetDifferenceQuotient profile f ε) volume := by
    filter_upwards with ε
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
    unfold weightedProfileSheetDifferenceQuotient
    exact (hq.mul hfε).add ((hlimit.mul (hfε.sub hf₀)).div₀
      aestronglyMeasurable_const)
  have hdom : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᵐ p : ℝ × ℝ ∂volume,
        ‖weightedProfileSheetDifferenceQuotient profile f ε p‖ ≤
          (M + D) * sheetQuotientMajorant p := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)]
      with ε hε hεone
    exact Filter.Eventually.of_forall fun p =>
      weightedProfileSheetDifferenceQuotient_le_majorant
        profile f hD hbound hLip hε hεone p
  have hDCT : Tendsto (fun ε : ℝ =>
      ∫ p : ℝ × ℝ, weightedProfileSheetDifferenceQuotient profile f ε p ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ,
        sheetVariation profile p * f (p.1, 0) +
          sheetLimit profile p * (p.2 * df p.1) ∂volume)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun p => (M + D) * sheetQuotientMajorant p)
    · exact hmeas
    · exact hdom
    · exact integrable_sheetQuotientMajorant.const_mul _
    · exact Filter.Eventually.of_forall
        (weightedProfileSheetDifferenceQuotient_tendsto profile f df hderiv)
  have hzero := integral_formal_weighted_sheet_firstVariation_eq_zero
    profile (fun s => f (s, 0)) df h₀ h₁
  have hzero' : (∫ p : ℝ × ℝ,
      sheetVariation profile p * f (p.1, 0) +
        sheetLimit profile p * (p.2 * df p.1) ∂volume) = 0 := by
    convert hzero using 1
    congr 1
    funext p
    ring
  rw [hzero'] at hDCT
  exact hDCT

end
end VPSP.N3ProfileWeightedSheetDifferenceQuotient20260927

#print axioms VPSP.N3ProfileWeightedSheetDifferenceQuotient20260927.weightedProfileSheetDifferenceQuotient_eq_weighted_sub
#print axioms VPSP.N3ProfileWeightedSheetDifferenceQuotient20260927.weightedProfileSheetDifferenceQuotient_le_majorant
#print axioms VPSP.N3ProfileWeightedSheetDifferenceQuotient20260927.weightedProfileSheetDifferenceQuotient_integral_tendsto_zero
