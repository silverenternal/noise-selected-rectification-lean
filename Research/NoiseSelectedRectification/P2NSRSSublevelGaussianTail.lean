import Research.NoiseSelectedRectification.P2SublevelEvidencePowerLaw
import Research.NoiseSelectedRectification.P2NSRSResidualContractionRate

namespace VPSP.P2NSRSSublevelGaussianTail

open Filter Topology MeasureTheory Set
open VPSP.P2SublevelEvidencePowerLaw
open VPSP.P1EnergyGapComplement

noncomputable section

/-- A local sublevel power bound gives an actual evidence upper order,
with the exterior exponential absorbed only eventually at small noise. -/
theorem exists_eventual_evidence_power_upper
    {Ω : Type*} [MeasurableSpace Ω] (mu : Measure Ω) [IsProbabilityMeasure mu]
    (rho : Ω → ℝ) (hrho : Measurable rho) (hnonneg : ∀ x, 0 ≤ rho x)
    {delta C : ℝ} (hdelta : 0 < delta) (q : ℕ)
    (hvolume : ∀ t : ℝ, 0 < t → t ≤ delta → sublevelMass mu rho t ≤ C * t ^ q) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      gaussianEvidence mu rho epsilon ≤ K * epsilon ^ q := by
  let K := max (powerShellConstant q * C) 0 + 1
  have hK : 0 < K := add_pos_of_nonneg_of_pos (le_max_right _ _) zero_lt_one
  refine ⟨K, hK, ?_⟩
  have ht := rescaled_energyGap_tail_tendsto_zero (sq_pos_of_pos hdelta) q
  have hsmall := ht.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [self_mem_nhdsWithin, hsmall] with epsilon hepsilon htail
  have htail' : Real.exp (-delta ^ 2 / (2 * epsilon ^ 2)) ≤ epsilon ^ q := by
    exact (div_le_one (pow_pos hepsilon q)).mp htail.le
  have hupper := evidence_le_power_add_exponential mu rho hrho hnonneg hdelta q hvolume hepsilon
  have hconst : powerShellConstant q * C ≤ max (powerShellConstant q * C) 0 := le_max_left _ _
  calc
    gaussianEvidence mu rho epsilon ≤ powerShellConstant q * C * epsilon ^ q + epsilon ^ q :=
      hupper.trans (add_le_add_right htail' _)
    _ ≤ K * epsilon ^ q := by
      dsimp [K]
      nlinarith [mul_le_mul_of_nonneg_right hconst (pow_pos hepsilon q).le]

/-- Splitting a Gaussian at twice the noise preserves an exponential tail
in the scaled residual without throwing away the wider-noise evidence. -/
theorem gaussian_tail_le_wider_evidence
    {Ω : Type*} [MeasurableSpace Ω] (mu : Measure Ω) [IsProbabilityMeasure mu]
    (rho : Ω → ℝ) (hrho : Measurable rho) (hnonneg : ∀ x, 0 ≤ rho x)
    {epsilon R : ℝ} (hepsilon : 0 < epsilon) (hR : 0 ≤ R) :
    (∫ x in {x | R * epsilon ≤ rho x}, gaussianLikelihood rho epsilon x ∂mu) ≤
      Real.exp (-R ^ 2 / 4) * gaussianEvidence mu rho (2 * epsilon) := by
  let S := {x | R * epsilon ≤ rho x}
  have hS : MeasurableSet S := measurableSet_le measurable_const hrho
  have hpoint : ∀ x ∈ S, gaussianLikelihood rho epsilon x ≤
      Real.exp (-R ^ 2 / 4) * gaussianLikelihood rho (2 * epsilon) x := by
    intro x hx
    unfold gaussianLikelihood
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hs : R ^ 2 * epsilon ^ 2 ≤ (rho x) ^ 2 := by
      nlinarith [sq_le_sq₀ (mul_nonneg hR hepsilon.le) (hnonneg x) |>.mpr hx]
    field_simp
    nlinarith [sq_nonneg (rho x), sq_pos_of_pos hepsilon]
  have hInt := integrable_gaussianLikelihood mu rho hrho epsilon
  have hWide := integrable_gaussianLikelihood mu rho hrho (2 * epsilon)
  calc
    (∫ x in S, gaussianLikelihood rho epsilon x ∂mu) ≤
        ∫ x in S, Real.exp (-R ^ 2 / 4) * gaussianLikelihood rho (2 * epsilon) x ∂mu :=
      setIntegral_mono_on hInt.integrableOn (hWide.const_mul _).integrableOn hS hpoint
    _ ≤ ∫ x, Real.exp (-R ^ 2 / 4) * gaussianLikelihood rho (2 * epsilon) x ∂mu :=
      setIntegral_le_integral (hWide.const_mul _) (ae_of_all _ fun x =>
        mul_nonneg (Real.exp_nonneg _) (gaussianLikelihood_nonneg_le_one rho _ x).1)
    _ = _ := integral_const_mul _ _


open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression VPSP.P2NSRSLocalEvidenceLower
open VPSP.P2NSRSFiniteHeadPosteriorSuppression

/-- Genuine sublevel volume control and F-derived local evidence imply a
uniform Gaussian tail for residual/noise. No nonescape or posterior bound
is assumed; this does not imply ambient tightness on a nonproper map. -/
theorem exists_actualPosterior_noise_scale_gaussian_tail
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    {delta C : ℝ} (hdelta : 0 < delta)
    (hvolume : ∀ t : ℝ, 0 < t → t ≤ delta →
      mu.real {z | ‖data.residual z‖ ≤ t} ≤ C * t ^ data.normalRank x) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∀ R : ℝ, 0 ≤ R →
        (residualPosteriorMeasure data mu epsilon
          {z | R * epsilon ≤ ‖data.residual z‖}).toReal ≤ K * Real.exp (-R ^ 2 / 4) := by
  let rho : NSRSAmbient d → ℝ := fun z => ‖data.residual z‖
  have hrho : Measurable rho := (hclean.1.continuous.sub continuous_const).norm.measurable
  have hnonneg : ∀ z, 0 ≤ rho z := fun _ => norm_nonneg _
  obtain ⟨U, hU, hupper⟩ := exists_eventual_evidence_power_upper mu rho hrho hnonneg
    hdelta (data.normalRank x) hvolume
  obtain ⟨c, hc, epsilon0, hepsilon0, hfloor⟩ :=
    exists_fullEvidence_ge_noise_pow_rank hclean howner prior alpha hx
  have hscale : Tendsto (fun epsilon : ℝ => 2 * epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hcont : Continuous (fun epsilon : ℝ => (2 : ℝ) * epsilon) :=
        continuous_const.mul continuous_id
      exact (by
        simpa only [mul_zero] using
          (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
      change (0 : ℝ) < 2 * epsilon
      exact mul_pos (by norm_num) hepsilon
  have hwide := hscale.eventually hupper
  let K := U * (2 : ℝ) ^ data.normalRank x / c
  have hK : 0 < K := div_pos (mul_pos hU (pow_pos (by norm_num) _)) hc
  refine ⟨K, hK, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hepsilon0, hwide] with epsilon hepsilon hu
  intro R hR
  have hS : MeasurableSet {z | R * epsilon ≤ ‖data.residual z‖} :=
    measurableSet_le measurable_const hrho
  rw [residualPosteriorMeasure_toReal_apply data hclean mu _ hS hepsilon.1]
  change (∫ z in {z | R * epsilon ≤ rho z}, gaussianLikelihood rho epsilon z ∂mu) /
    gaussianEvidence mu rho epsilon ≤ _
  have hlo : c * epsilon ^ data.normalRank x ≤ gaussianEvidence mu rho epsilon :=
    hfloor epsilon hepsilon.1 hepsilon.2
  have hp : 0 < c * epsilon ^ data.normalRank x := mul_pos hc (pow_pos hepsilon.1 _)
  have htail := gaussian_tail_le_wider_evidence mu rho hrho hnonneg hepsilon.1 hR
  have hnum : 0 ≤ ∫ z in {z | R * epsilon ≤ rho z}, gaussianLikelihood rho epsilon z ∂mu :=
    integral_nonneg (fun z => (gaussianLikelihood_nonneg_le_one rho epsilon z).1)
  calc
    _ ≤ (∫ z in {z | R * epsilon ≤ rho z}, gaussianLikelihood rho epsilon z ∂mu) /
        (c * epsilon ^ data.normalRank x) := div_le_div_of_nonneg_left hnum hp hlo
    _ ≤ (Real.exp (-R ^ 2 / 4) * (U * (2 * epsilon) ^ data.normalRank x)) /
        (c * epsilon ^ data.normalRank x) :=
      div_le_div_of_nonneg_right
        (htail.trans (mul_le_mul_of_nonneg_left hu (Real.exp_nonneg _))) hp.le
    _ = K * Real.exp (-R ^ 2 / 4) := by
      dsimp only [K]
      rw [mul_pow]
      field_simp [hepsilon.1.ne', hc.ne']


end
end VPSP.P2NSRSSublevelGaussianTail

#print axioms VPSP.P2NSRSSublevelGaussianTail.exists_eventual_evidence_power_upper
#print axioms VPSP.P2NSRSSublevelGaussianTail.gaussian_tail_le_wider_evidence

#print axioms VPSP.P2NSRSSublevelGaussianTail.exists_actualPosterior_noise_scale_gaussian_tail
