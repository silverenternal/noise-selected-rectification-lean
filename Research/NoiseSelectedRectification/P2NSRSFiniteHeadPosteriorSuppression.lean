import Research.NoiseSelectedRectification.P2NSRSFiniteHeadRankSuppression
import Research.NoiseSelectedRectification.P2NSRSLocalEvidenceLower

namespace VPSP.P2NSRSFiniteHeadPosteriorSuppression

open Filter Topology MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSGaussianPriorCompatibility VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSFiniteHeadRankSuppression VPSP.P2NSRSLocalEvidenceLower
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility
open VPSP.P2NSRSPromotedComplementTail

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]
  (data : NSRSFibreSkeleton d m ι)
  (hclean : HasCleanStratumCompatibility data)
  (howner : HasLocalStratumOwnership data)
  (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
  (hne : data.zeroFibre.Nonempty)
  (μ : Measure (NSRSAmbient d)) [IsProbabilityMeasure μ]

/-- A fixed finite head of higher-rank actual canonical cells loses all
normalized mass. Both the numerator limit and full evidence floor are derived
from F-side geometry; neither is supplied as a posterior hypothesis. -/
theorem tendsto_head_mass_div_fullEvidence_zero
    (prior : GaussianPriorCompatibility data μ)
    (alpha : ι) {x0 : NSRSAmbient d} (hx0 : x0 ∈ data.stratum alpha)
    (head : Finset ℕ)
    (hrank : ∀ n ∈ head,
      data.normalRank x0 < baseRank data hclean howner hnonescape hne n) :
    Tendsto (fun ε : ℝ =>
      (∫ z in headRegion data hclean howner hnonescape hne head,
        residualGaussianLikelihood data ε z ∂μ) /
        (∫ z, residualGaussianLikelihood data ε z ∂μ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨c, hc, ε0, hε0, hfloor⟩ :=
    exists_fullEvidence_ge_noise_pow_rank hclean howner prior alpha hx0
  have hnum := tendsto_headRegion_mass_div_noise_pow_zero
    data hclean howner hnonescape hne prior head (data.normalRank x0) hrank
  have hupper : Tendsto (fun ε : ℝ =>
      ((∫ z in headRegion data hclean howner hnonescape hne head,
        residualGaussianLikelihood data ε z ∂μ) / ε ^ data.normalRank x0) / c)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by simpa using hnum.div_const c
  apply squeeze_zero' ?_ ?_ hupper
  · filter_upwards [Ioc_mem_nhdsGT hε0] with ε hε
    have hp : 0 < c * ε ^ data.normalRank x0 := mul_pos hc (pow_pos hε.1 _)
    exact div_nonneg (integral_nonneg (fun _ => Real.exp_nonneg _))
      (hp.le.trans (hfloor ε hε.1 hε.2))
  · filter_upwards [Ioc_mem_nhdsGT hε0] with ε hε
    have hp : 0 < c * ε ^ data.normalRank x0 := mul_pos hc (pow_pos hε.1 _)
    calc
      (∫ z in headRegion data hclean howner hnonescape hne head,
          residualGaussianLikelihood data ε z ∂μ) /
          (∫ z, residualGaussianLikelihood data ε z ∂μ) ≤
        (∫ z in headRegion data hclean howner hnonescape hne head,
          residualGaussianLikelihood data ε z ∂μ) / (c * ε ^ data.normalRank x0) :=
        div_le_div_of_nonneg_left (integral_nonneg (fun _ => Real.exp_nonneg _)) hp
          (hfloor ε hε.1 hε.2)
      _ = _ := by rw [div_div, mul_comm c]

include hclean in
/-- Exact real mass of the actual residual posterior on any measurable set,
not merely an equality of abstract observable kernels. -/
theorem residualPosteriorMeasure_toReal_apply
    (S : Set (NSRSAmbient d)) (hS : MeasurableSet S)
    {ε : ℝ} (hε : 0 < ε) :
    (residualPosteriorMeasure data μ ε S).toReal =
      (∫ z in S, residualGaussianLikelihood data ε z ∂μ) /
        (∫ z, residualGaussianLikelihood data ε z ∂μ) := by
  have hn : ∀ z, 0 ≤ residualPosteriorWeight data μ ε z :=
    residualPosteriorWeight_nonneg data hclean μ hε
  unfold residualPosteriorMeasure
  rw [withDensity_apply _ hS,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_residualPosteriorWeight data hclean μ hε).integrableOn
      (Eventually.of_forall hn),
    ENNReal.toReal_ofReal (integral_nonneg hn)]
  unfold residualPosteriorWeight
  rw [integral_div]
  unfold VPSP.P1EnergyGapPosteriorTail.energyGapEvidence
  rw [← residualGaussianLikelihood_eq_energyGapLikelihood]

/-- The same rank-gap exclusion stated directly for the existing normalized
posterior measure of the literal physical head. -/
theorem tendsto_residualPosteriorMeasure_head_toReal_zero
    (prior : GaussianPriorCompatibility data μ)
    (alpha : ι) {x0 : NSRSAmbient d} (hx0 : x0 ∈ data.stratum alpha)
    (head : Finset ℕ)
    (hrank : ∀ n ∈ head,
      data.normalRank x0 < baseRank data hclean howner hnonescape hne n) :
    Tendsto (fun ε : ℝ => (residualPosteriorMeasure data μ ε
      (headRegion data hclean howner hnonescape hne head)).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hratio := tendsto_head_mass_div_fullEvidence_zero
    data hclean howner hnonescape hne μ prior alpha hx0 head hrank
  apply hratio.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  symm
  exact residualPosteriorMeasure_toReal_apply data hclean μ _
    (head.measurableSet_biUnion (fun n _ =>
      VPSP.P2NSRSNearLevelPhysicalAllocation.measurableSet_nearLevelCanonicalAllocatedCell
        data hclean howner hnonescape hne n)) hε

end
end VPSP.P2NSRSFiniteHeadPosteriorSuppression

#print axioms VPSP.P2NSRSFiniteHeadPosteriorSuppression.tendsto_head_mass_div_fullEvidence_zero
#print axioms VPSP.P2NSRSFiniteHeadPosteriorSuppression.residualPosteriorMeasure_toReal_apply
#print axioms VPSP.P2NSRSFiniteHeadPosteriorSuppression.tendsto_residualPosteriorMeasure_head_toReal_zero
