import Research.NoiseSelectedRectification.P2NSRSMinimumRankComplementSuppression20260925

namespace VPSP.P2NSRSMinimumRankObservableComplement20260925

open Filter Topology MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P2NSRSRescaledEvidenceFloorBridge
open VPSP.P2NSRSRescaledPosteriorKernel
open VPSP.P2NSRSMinimumRankComplementSuppression20260925
open VPSP.P1EnergyGapPosteriorTail

noncomputable section

/-- The minimum-rank F-side floor also suppresses every bounded scalar
observable on the promoted complement.  The denominator floor is only needed
eventually, exactly as required by a limit at zero. -/
theorem normalized_test_promotedComplement_tendsto_zero_of_minimumRank_floor
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (prior : GaussianPriorCompatibility data mu)
    (test : NSRSAmbient d → ℝ) (bound : ℝ)
    (hbound : ∀ x, ‖test x‖ ≤ bound) :
    Tendsto
      (fun epsilon : ℝ =>
        (∫ x in (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ,
          test x * residualGaussianLikelihood data epsilon x ∂mu) /
          energyGapEvidence mu (residualEnergy data) epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨q, c, hc, hrescaled⟩ :=
    exists_eventually_rescaledEvidence_ge_minimumRank_floor
      hclean howner prior hne
  have hevidence : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      c * epsilon ^ q ≤ energyGapEvidence mu (residualEnergy data) epsilon := by
    filter_upwards [hrescaled, self_mem_nhdsWithin] with epsilon hscale hepsilon
    have hpow : 0 < epsilon ^ q := pow_pos hepsilon q
    have hmul := mul_le_mul_of_nonneg_right hscale hpow.le
    have hEq := rescaledTotalResidualEvidence_eq data mu q hepsilon
    calc
      c * epsilon ^ q ≤ rescaledTotalResidualEvidence data mu q epsilon * epsilon ^ q := hmul
      _ = energyGapEvidence mu (residualEnergy data) epsilon := by
        rw [hEq]
        field_simp [ne_of_gt hpow]
  have hweight := promotedComplement_posteriorWeight_tendsto_zero_of_minimumRank_floor
    data hclean howner hnonescape hne mu prior
  have hbound_nonneg : 0 ≤ bound := by
    rcases hne with ⟨x, _⟩
    exact (norm_nonneg _).trans (hbound x)
  have hupper : Tendsto
      (fun epsilon : ℝ => bound * energyGapPosteriorRegionWeight mu
        (residualEnergy data) epsilon
        (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hweight
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hupper
  filter_upwards [self_mem_nhdsWithin, hevidence] with epsilon hepsilon hev
  have hevidence_pos : 0 < energyGapEvidence mu (residualEnergy data) epsilon :=
    lt_of_lt_of_le (mul_pos hc (pow_pos hepsilon _)) hev
  have hlike_nonneg : ∀ x, 0 ≤ residualGaussianLikelihood data epsilon x :=
    fun x => Real.exp_nonneg _
  have hlike_integrable : Integrable (residualGaussianLikelihood data epsilon) mu := by
    rw [residualGaussianLikelihood_eq_energyGapLikelihood]
    exact integrable_energyGapLikelihood mu (measurable_residualEnergy data hclean)
      (residualEnergy_nonneg data) hepsilon
  have hnum := VPSP.P1ActualPosteriorAssembly.norm_setIntegral_test_mul_le_scalarComplement
    mu (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ test
    (residualGaussianLikelihood data epsilon) bound hbound hlike_nonneg
    hlike_integrable.integrableOn
  rw [norm_div, Real.norm_of_nonneg hevidence_pos.le]
  calc
    ‖∫ x in (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ,
        test x * residualGaussianLikelihood data epsilon x ∂mu‖ /
        energyGapEvidence mu (residualEnergy data) epsilon ≤
        (bound * ∫ x in (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ,
          residualGaussianLikelihood data epsilon x ∂mu) /
          energyGapEvidence mu (residualEnergy data) epsilon :=
      div_le_div_of_nonneg_right hnum hevidence_pos.le
    _ = bound * energyGapPosteriorRegionWeight mu (residualEnergy data) epsilon
        (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ := by
      unfold energyGapPosteriorRegionWeight
      rw [← residualGaussianLikelihood_eq_energyGapLikelihood]
      ring

end
end VPSP.P2NSRSMinimumRankObservableComplement20260925

#print axioms VPSP.P2NSRSMinimumRankObservableComplement20260925.normalized_test_promotedComplement_tendsto_zero_of_minimumRank_floor
