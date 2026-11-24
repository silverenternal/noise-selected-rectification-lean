import Research.NoiseSelectedRectification.N3ProfileWeightedSheetOddCancellation20260927

/-! The unweighted moving-sheet first difference quotient converges in
physical L¹. This is the uniform testwise sheet atom for tangential first
variation, beyond convergence against one fixed observable. -/

namespace VPSP.N3ProfileTangentialSheetL1Variation20260927

open Filter MeasureTheory Set Topology
open VPSP.P1PeriodicCleanFibreClass
open VPSP.N2ProfileClassFGeometry20260927
open VPSP.N2ProfileClassSheetSecondOrder20260927
open VPSP.N2PeriodicExplicitSheetSecondOrderAtoms20260927
open VPSP.P1PeriodicMixedCodimensionRescaledSheet
open VPSP.N3ProfileWeightedSheetOddCancellation20260927

noncomputable section

theorem sheetVariation_le_quotientMajorant
    (profile : PeriodicSimpleRootProfile) (p : ℝ × ℝ) :
    ‖sheetVariation profile p‖ ≤ sheetQuotientMajorant p := by
  have hG : 0 ≤ periodicSheetRescaledMajorant p := by
    unfold periodicSheetRescaledMajorant
    positivity
  calc
    ‖sheetVariation profile p‖ ≤
        |p.2| ^ 3 * periodicSheetRescaledMajorant p := by
          simpa [periodicSheetRescaledMajorant, mul_assoc, mul_comm, mul_left_comm]
            using sheetVariation_le_majorant profile p
    _ ≤ sheetQuotientMajorant p := by
      rw [sheetQuotientMajorant_eq]
      apply mul_le_mul_of_nonneg_right _ hG
      nlinarith [sq_nonneg p.2, abs_nonneg p.2,
        pow_nonneg (abs_nonneg p.2) 3, pow_nonneg (abs_nonneg p.2) 4]

theorem profileSheetDifferenceQuotient_L1_tendsto
    (profile : PeriodicSimpleRootProfile) :
    Tendsto (fun ε : ℝ =>
      ∫ p : ℝ × ℝ,
        ‖profileSheetDifferenceQuotient profile ε p -
          sheetVariation profile p‖ ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hDCT : Tendsto (fun ε : ℝ =>
      ∫ p : ℝ × ℝ,
        ‖profileSheetDifferenceQuotient profile ε p -
          sheetVariation profile p‖ ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ _p : ℝ × ℝ, (0 : ℝ) ∂volume)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun p => 2 * sheetQuotientMajorant p)
    · filter_upwards with ε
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
      exact (hq.sub (integrable_sheetVariation profile).aestronglyMeasurable).norm
    · filter_upwards [self_mem_nhdsWithin,
        (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
          (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)]
        with ε hε hεone
      exact Filter.Eventually.of_forall fun p => by
        have hq := profileSheetDifferenceQuotient_le_majorant
          profile hε hεone p
        have hv := sheetVariation_le_quotientMajorant profile p
        have hQ : 0 ≤ sheetQuotientMajorant p := by
          unfold sheetQuotientMajorant
          positivity
        calc
          ‖‖profileSheetDifferenceQuotient profile ε p -
              sheetVariation profile p‖‖ =
              ‖profileSheetDifferenceQuotient profile ε p -
                sheetVariation profile p‖ := norm_norm _
          _ ≤ ‖profileSheetDifferenceQuotient profile ε p‖ +
                ‖sheetVariation profile p‖ := norm_sub_le _ _
          _ ≤ sheetQuotientMajorant p + sheetQuotientMajorant p :=
            add_le_add hq hv
          _ = 2 * sheetQuotientMajorant p := by ring
    · exact (integrable_sheetQuotientMajorant.const_mul 2)
    · exact Filter.Eventually.of_forall fun p => by
        have h := profileSheetDifferenceQuotient_tendsto profile p
        have hc : Tendsto (fun _ : ℝ => sheetVariation profile p)
            (𝓝[>] (0 : ℝ)) (𝓝 (sheetVariation profile p)) :=
          tendsto_const_nhds
        simpa using (h.sub hc).norm
  simpa using hDCT

private theorem integrable_tangent_mul_of_unit_bound
    (f : ℝ × ℝ → ℝ) (hf : Integrable f volume)
    (φ : ℝ → ℝ) (hφ : Continuous φ)
    (hbound : ∀ s, ‖φ s‖ ≤ 1) :
    Integrable (fun p : ℝ × ℝ => f p * φ p.1) volume := by
  apply hf.norm.mono'
  · exact hf.aestronglyMeasurable.mul
      (hφ.comp continuous_fst).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun p => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hbound p.1) (norm_nonneg (f p))).trans_eq
        (mul_one _)

private theorem norm_integral_tangent_mul_le_L1
    (f : ℝ × ℝ → ℝ) (hf : Integrable f volume)
    (φ : ℝ → ℝ) (hφ : Continuous φ)
    (hbound : ∀ s, ‖φ s‖ ≤ 1) :
    ‖∫ p : ℝ × ℝ, f p * φ p.1 ∂volume‖ ≤
      ∫ p : ℝ × ℝ, ‖f p‖ ∂volume := by
  have hprod := integrable_tangent_mul_of_unit_bound f hf φ hφ hbound
  calc
    ‖∫ p : ℝ × ℝ, f p * φ p.1 ∂volume‖ ≤
        ∫ p : ℝ × ℝ, ‖f p * φ p.1‖ ∂volume :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ p : ℝ × ℝ, ‖f p‖ ∂volume := by
      apply integral_mono hprod.norm hf.norm
      intro p
      change ‖f p * φ p.1‖ ≤ ‖f p‖
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hbound p.1) (norm_nonneg (f p))).trans_eq
        (mul_one _)

/-- For every sufficiently small noise, one L¹ error bound controls the
sheet first difference quotient simultaneously for all unit-bounded
continuous tangential tests. -/
theorem profileSheetDifferenceQuotient_tangential_uniform
    (profile : PeriodicSimpleRootProfile) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ φ : ℝ → ℝ, Continuous φ → (∀ s, ‖φ s‖ ≤ 1) →
        ‖∫ p : ℝ × ℝ,
          profileSheetDifferenceQuotient profile ε p * φ p.1 ∂volume‖ < η := by
  have hL1 := (profileSheetDifferenceQuotient_L1_tendsto profile).eventually
    (Iio_mem_nhds hη)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left), hL1]
      with ε hε hεone hsmall
  intro φ hφ hbound
  have hqmeas : AEStronglyMeasurable
      (profileSheetDifferenceQuotient profile ε) volume := by
    have hkernel : Continuous (sheetScaledKernel profile ε) := by
      unfold sheetScaledKernel
      have hg : Continuous profile.g := profile.contDiff_three.continuous
      fun_prop
    have hset : MeasurableSet (sheetScaledWindow ε) := by
      unfold sheetScaledWindow
      exact measurableSet_lt (by fun_prop :
        Measurable fun p : ℝ × ℝ => |ε * p.2|) measurable_const
    unfold profileSheetDifferenceQuotient sheetScaledDensity
    exact ((hkernel.aestronglyMeasurable.indicator hset).sub
      (by unfold sheetLimit sheetScaledKernel
          have hg : Continuous profile.g := profile.contDiff_three.continuous
          fun_prop : AEStronglyMeasurable (sheetLimit profile) volume)).div₀
            aestronglyMeasurable_const
  have hq : Integrable (profileSheetDifferenceQuotient profile ε) volume :=
    integrable_sheetQuotientMajorant.mono' hqmeas
      (Filter.Eventually.of_forall fun p =>
        profileSheetDifferenceQuotient_le_majorant profile hε hεone p)
  have hv := integrable_sheetVariation profile
  have hqφ := integrable_tangent_mul_of_unit_bound
    _ hq φ hφ hbound
  have hvφ := integrable_tangent_mul_of_unit_bound
    _ hv φ hφ hbound
  have hzero := integral_sheetVariation_mul_tangentTrace_eq_zero
    profile φ hvφ
  have hdiff : Integrable
      (fun p : ℝ × ℝ => profileSheetDifferenceQuotient profile ε p -
        sheetVariation profile p) volume := hq.sub hv
  have hintegral :
      (∫ p : ℝ × ℝ,
        (profileSheetDifferenceQuotient profile ε p -
          sheetVariation profile p) * φ p.1 ∂volume) =
      ∫ p : ℝ × ℝ,
        profileSheetDifferenceQuotient profile ε p * φ p.1 ∂volume := by
    have hfun : (fun p : ℝ × ℝ =>
        (profileSheetDifferenceQuotient profile ε p -
          sheetVariation profile p) * φ p.1) =
        (fun p => profileSheetDifferenceQuotient profile ε p * φ p.1) -
          (fun p => sheetVariation profile p * φ p.1) := by
      funext p
      simp only [Pi.sub_apply]
      ring
    rw [hfun]
    change (∫ p : ℝ × ℝ,
      profileSheetDifferenceQuotient profile ε p * φ p.1 -
        sheetVariation profile p * φ p.1 ∂volume) = _
    rw [integral_sub hqφ hvφ, hzero, sub_zero]
  rw [← hintegral]
  exact (norm_integral_tangent_mul_le_L1 _ hdiff φ hφ hbound).trans_lt hsmall

end
end VPSP.N3ProfileTangentialSheetL1Variation20260927

#print axioms VPSP.N3ProfileTangentialSheetL1Variation20260927.profileSheetDifferenceQuotient_L1_tendsto
#print axioms VPSP.N3ProfileTangentialSheetL1Variation20260927.profileSheetDifferenceQuotient_tangential_uniform
