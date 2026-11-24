import Research.NoiseSelectedRectification.P2NSRSFiniteHeadPosteriorSuppression

namespace VPSP.P2NSRSDerivedPosteriorComplement

open Filter Topology MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPromotedComplementTail VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility
open VPSP.P2NSRSLocalEvidenceLower VPSP.P2NSRSFiniteHeadPosteriorSuppression
open VPSP.P1EnergyGapPosteriorTail

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]
  (data : NSRSFibreSkeleton d m ι)
  (hclean : HasCleanStratumCompatibility data)
  (howner : HasLocalStratumOwnership data)
  (hne : data.zeroFibre.Nonempty)
  (μ : Measure (NSRSAmbient d)) [IsProbabilityMeasure μ]
  (prior : GaussianPriorCompatibility data μ)

include hclean howner hne prior

/-- The true posterior likelihood ratio vanishes on a fixed residual-energy
gap region. Its normalizing evidence floor is derived from the nonempty
clean fibre rather than supplied by the caller. -/
theorem tendsto_gapRegion_mass_div_fullEvidence_zero
    (S : Set (NSRSAmbient d)) (hS : MeasurableSet S)
    (δ : ℝ) (hδ : 0 < δ) (hgap : ∀ x ∈ S, δ ≤ ‖data.residual x‖ ^ 2) :
    Tendsto (fun ε : ℝ =>
      (∫ x in S, residualGaussianLikelihood data ε x ∂μ) /
        (∫ x, residualGaussianLikelihood data ε x ∂μ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨q, _hattained, _hmin, c, hc, ε0, hε0, hfloor⟩ :=
    exists_minimumRank_fullEvidence_floor hclean howner prior hne
  have hevent : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      c * ε ^ q ≤ energyGapEvidence μ (residualEnergy data) ε := by
    filter_upwards [Ioc_mem_nhdsGT hε0] with ε hε
    simpa only [energyGapEvidence, ← residualGaussianLikelihood_eq_energyGapLikelihood] using
      hfloor ε hε.1 hε.2
  have hresult := energyGapPosteriorRegionWeight_tendsto_zero_of_eventual_evidence μ
    (measurable_residualEnergy data hclean) (residualEnergy_nonneg data)
    hδ hc q S hS hgap hevent
  simpa only [energyGapPosteriorRegionWeight, energyGapEvidence,
    ← residualGaussianLikelihood_eq_energyGapLikelihood] using hresult

/-- The actual near-level allocation complement loses normalized likelihood
mass from F-side nonescape and the derived full evidence floor. -/
theorem tendsto_complement_mass_div_fullEvidence_zero
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner) :
    Tendsto (fun ε : ℝ =>
      (∫ x in (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ,
        residualGaussianLikelihood data ε x ∂μ) /
        (∫ x, residualGaussianLikelihood data ε x ∂μ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_gapRegion_mass_div_fullEvidence_zero data hclean howner hne μ prior _
    (measurableSet_nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne).compl
    (Classical.choose hnonescape ^ 2)
    (sq_pos_of_pos (Classical.choose_spec hnonescape).1)
    (fun _ hx => residual_sq_lower_bound_outside_nearLevelCanonicalAllocatedRegion
    data hclean howner hnonescape hne hx)

/-- The actual posterior concentrates on arbitrarily small residual levels.
This needs no nonescape assumption and makes no distance-to-fibre claim. -/
theorem tendsto_residualPosteriorMeasure_residual_ge_toReal_zero
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun ε : ℝ => (residualPosteriorMeasure data μ ε
      {x | δ ≤ ‖data.residual x‖}).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hnorm : Continuous (fun x => ‖data.residual x‖) :=
    (hclean.1.continuous.sub continuous_const).norm
  have hS : MeasurableSet {x | δ ≤ ‖data.residual x‖} :=
    measurableSet_le measurable_const hnorm.measurable
  have hratio := tendsto_gapRegion_mass_div_fullEvidence_zero data hclean howner hne μ prior
    {x | δ ≤ ‖data.residual x‖} hS (δ ^ 2) (sq_pos_of_pos hδ)
    (fun x hx => (sq_le_sq₀ hδ.le (norm_nonneg _)).mpr hx)
  apply hratio.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (residualPosteriorMeasure_toReal_apply data hclean μ _ hS hε).symm

/-- Actual mass of the existing normalized residual posterior on the original
near-level complement tends to zero. -/
theorem tendsto_residualPosteriorMeasure_complement_toReal_zero
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner) :
    Tendsto (fun ε : ℝ => (residualPosteriorMeasure data μ ε
      (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply (tendsto_complement_mass_div_fullEvidence_zero
    data hclean howner hne μ prior hnonescape).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (residualPosteriorMeasure_toReal_apply data hclean μ _
    (measurableSet_nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne).compl hε).symm

/-- Every bounded measurable observable has vanishing normalized complement
contribution, with the same physical region and full evidence denominator. -/
theorem tendsto_normalized_test_complement_zero
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (test : NSRSAmbient d → ℝ) (htest : Measurable test)
    (B : ℝ) (hB : ∀ x, ‖test x‖ ≤ B) :
    Tendsto (fun ε : ℝ =>
      (∫ x in (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ,
        test x * residualGaussianLikelihood data ε x ∂μ) /
        (∫ x, residualGaussianLikelihood data ε x ∂μ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hscalar := tendsto_complement_mass_div_fullEvidence_zero
    data hclean howner hne μ prior hnonescape
  have hlimit := hscalar.const_mul B
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
    (by simpa using hlimit)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hden : 0 < ∫ x, residualGaussianLikelihood data ε x ∂μ := by
    simpa only [energyGapEvidence, ← residualGaussianLikelihood_eq_energyGapLikelihood] using
      residualEvidence_pos data hclean μ hε
  have hint : Integrable (residualGaussianLikelihood data ε) μ := by
    rw [residualGaussianLikelihood_eq_energyGapLikelihood]
    exact integrable_energyGapLikelihood μ (measurable_residualEnergy data hclean)
      (residualEnergy_nonneg data) hε
  have hprod : Integrable (fun x => test x * residualGaussianLikelihood data ε x) μ :=
    hint.bdd_mul htest.aestronglyMeasurable (Eventually.of_forall hB)
  have hnorm := VPSP.P1ActualPosteriorAssembly.norm_setIntegral_test_mul_le_scalarComplement
    μ (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ
    test (residualGaussianLikelihood data ε) B hB
    (fun _ => Real.exp_nonneg _) hint.integrableOn
  rw [norm_div, Real.norm_of_nonneg hden.le]
  exact (div_le_div_of_nonneg_right hnorm hden.le).trans_eq (by ring)

end
end VPSP.P2NSRSDerivedPosteriorComplement

#print axioms VPSP.P2NSRSDerivedPosteriorComplement.tendsto_gapRegion_mass_div_fullEvidence_zero
#print axioms VPSP.P2NSRSDerivedPosteriorComplement.tendsto_complement_mass_div_fullEvidence_zero
#print axioms VPSP.P2NSRSDerivedPosteriorComplement.tendsto_residualPosteriorMeasure_residual_ge_toReal_zero
#print axioms VPSP.P2NSRSDerivedPosteriorComplement.tendsto_residualPosteriorMeasure_complement_toReal_zero
#print axioms VPSP.P2NSRSDerivedPosteriorComplement.tendsto_normalized_test_complement_zero
