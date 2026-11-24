import Research.NoiseSelectedRectification.N1N2RawTubeCemeteryOneTimePhysical20260926
import Research.NoiseSelectedRectification.P2N3UniformPriorMassEnvelope20260926
import Research.NoiseSelectedRectification.N3InteriorSelectedCellFullEvidenceFloor20260926

/-!
The entire physical image of the N1 raw cemeteries has a common Gaussian gap.
Consequently its likelihood mass is negligible after division by any one
fixed power of noise, independently of individual chart normal ranks.
-/

namespace VPSP.N1N2RawTubeCemeteryFixedRankTail20260926

open Filter Topology MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P1EnergyGapPosteriorTail
open VPSP.N1CertifiedRadiusAnchoredAllocation20260925
open VPSP.N1N2CertifiedNormalTubeIncidence20260926
open VPSP.N1N2RawTubeCemeteryEnergyGate20260926
open VPSP.N1N2RawTubeCemeteryOneTimePhysical20260926
open VPSP.P2N3UniformPriorMassEnvelope20260926
open VPSP.N3InteriorSelectedCellFullEvidenceFloor20260926

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]
  (data : NSRSFibreSkeleton d m ι)
  (hclean : HasCleanStratumCompatibility data)
  (howner : HasLocalStratumOwnership data)
  (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
  (hne : data.zeroFibre.Nonempty)
  (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
  (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]

/-- One fixed normalization exponent can be chosen for the *entire* cemetery
union. The physical set integral is defined even before Borel image certificates
are supplied; local physical COV provides those certificates separately. -/
theorem physicalUnion_rescaled_likelihood_tendsto_zero
    (q : ℕ) :
    Tendsto (fun epsilon : ℝ =>
      (∫ z in allRawCemeteryPhysicalPoints data hclean howner hnonescape hne A epsilon,
        residualGaussianLikelihood data epsilon z ∂mu) / epsilon ^ q)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let gap := (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ
  have htail : Tendsto (fun epsilon : ℝ =>
      (∫ z in gap, residualGaussianLikelihood data epsilon z ∂mu) / epsilon ^ q)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    rescaled_setIntegral_residualGaussianLikelihood_tendsto_zero_uniform_prior
      data hclean howner hnonescape hne mu gap
      (measurableSet_nearLevelCanonicalAllocatedRegion
        data hclean howner hnonescape hne).compl (subset_refl _) q
  apply squeeze_zero' ?_ ?_ htail
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact div_nonneg
      (integral_nonneg_of_ae
        (ae_restrict_of_ae (ae_of_all mu fun z => Real.exp_nonneg _)))
      (pow_pos hepsilon q).le
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    have hInt : Integrable (residualGaussianLikelihood data epsilon) mu := by
      rw [residualGaussianLikelihood_eq_energyGapLikelihood]
      exact integrable_energyGapLikelihood mu (measurable_residualEnergy data hclean)
        (residualEnergy_nonneg data) hepsilon
    have hNonneg : 0 ≤ᵐ[mu.restrict gap]
        residualGaussianLikelihood data epsilon :=
      Filter.Eventually.of_forall (fun z =>
        (residualGaussianLikelihood_nonneg_le_one data hepsilon z).1)
    have hSub : allRawCemeteryPhysicalPoints data hclean howner hnonescape hne A epsilon
        ≤ᵐ[mu] gap :=
      Filter.Eventually.of_forall (fun _ hz =>
        allRawCemeteryPhysicalPoints_subset_gap
          data hclean howner hnonescape hne A epsilon hz)
    exact div_le_div_of_nonneg_right
      (setIntegral_mono_set hInt.integrableOn hNonneg hSub)
      (pow_pos hepsilon q).le

/-- The concrete N3 interior selected-cell producer supplies a full-evidence
floor. The whole cemetery then has vanishing posterior ratio, regardless of
the ranks of its individual N1 charts. -/
theorem physicalUnion_fullEvidence_ratio_tendsto_zero
    (prior : GaussianPriorCompatibility data mu) :
    Tendsto (fun epsilon : ℝ =>
      (∫ z in allRawCemeteryPhysicalPoints data hclean howner hnonescape hne A epsilon,
        residualGaussianLikelihood data epsilon z ∂mu) /
        energyGapEvidence mu (residualEnergy data) epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨alpha, x, c, hx, hc, hfloor⟩ :=
    exists_fullEvidence_positive_floor_from_first_selectedCell
      hclean howner hnonescape hne prior
  let gap := (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ
  have hgap : ∀ z ∈ gap, Classical.choose hnonescape ^ 2 ≤ residualEnergy data z :=
    fun z hz => residual_sq_lower_bound_outside_nearLevelCanonicalAllocatedRegion
      data hclean howner hnonescape hne hz
  have hfull := energyGapPosteriorRegionWeight_tendsto_zero_of_eventual_evidence
    mu (measurable_residualEnergy data hclean) (residualEnergy_nonneg data)
    (sq_pos_of_pos (Classical.choose_spec hnonescape).1) hc
    (data.normalRank x) gap
    (measurableSet_nearLevelCanonicalAllocatedRegion
      data hclean howner hnonescape hne).compl hgap hfloor
  have hgap' : Tendsto (fun epsilon : ℝ =>
      (∫ z in gap, residualGaussianLikelihood data epsilon z ∂mu) /
        energyGapEvidence mu (residualEnergy data) epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [energyGapPosteriorRegionWeight, energyGapEvidence,
      ← residualGaussianLikelihood_eq_energyGapLikelihood] using hfull
  apply squeeze_zero' ?_ ?_ hgap'
  · filter_upwards [self_mem_nhdsWithin, hfloor] with epsilon hepsilon hbound
    have hden : 0 < energyGapEvidence mu (residualEnergy data) epsilon :=
      lt_of_lt_of_le (mul_pos hc (pow_pos hepsilon _)) hbound
    exact div_nonneg
      (integral_nonneg_of_ae
        (ae_restrict_of_ae (ae_of_all mu fun z => Real.exp_nonneg _))) hden.le
  · filter_upwards [self_mem_nhdsWithin, hfloor] with epsilon hepsilon hbound
    have hden : 0 < energyGapEvidence mu (residualEnergy data) epsilon :=
      lt_of_lt_of_le (mul_pos hc (pow_pos hepsilon _)) hbound
    have hInt : Integrable (residualGaussianLikelihood data epsilon) mu := by
      rw [residualGaussianLikelihood_eq_energyGapLikelihood]
      exact integrable_energyGapLikelihood mu (measurable_residualEnergy data hclean)
        (residualEnergy_nonneg data) hepsilon
    have hNonneg : 0 ≤ᵐ[mu.restrict gap]
        residualGaussianLikelihood data epsilon :=
      Filter.Eventually.of_forall (fun z =>
        (residualGaussianLikelihood_nonneg_le_one data hepsilon z).1)
    have hSub : allRawCemeteryPhysicalPoints data hclean howner hnonescape hne A epsilon
        ≤ᵐ[mu] gap :=
      Filter.Eventually.of_forall (fun _ hz =>
        allRawCemeteryPhysicalPoints_subset_gap
          data hclean howner hnonescape hne A epsilon hz)
    exact div_le_div_of_nonneg_right
      (setIntegral_mono_set hInt.integrableOn hNonneg hSub) hden.le

end
end VPSP.N1N2RawTubeCemeteryFixedRankTail20260926

#print axioms VPSP.N1N2RawTubeCemeteryFixedRankTail20260926.physicalUnion_rescaled_likelihood_tendsto_zero
#print axioms VPSP.N1N2RawTubeCemeteryFixedRankTail20260926.physicalUnion_fullEvidence_ratio_tendsto_zero
