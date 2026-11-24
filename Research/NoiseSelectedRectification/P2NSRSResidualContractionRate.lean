import Research.NoiseSelectedRectification.P2NSRSDerivedPosteriorComplement
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace VPSP.P2NSRSResidualContractionRate

open Filter Topology MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSPromotedComplementTail
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility
open VPSP.P2NSRSLocalEvidenceLower VPSP.P2NSRSFiniteHeadPosteriorSuppression
open VPSP.P2NSRSCanonicalComplementSuppression VPSP.P1EnergyGapPosteriorTail

noncomputable section

/-- Residual threshold at a prescribed polynomial posterior error exponent. -/
def residualThreshold (q : ℕ) (a ε : ℝ) : ℝ :=
  ε * Real.sqrt (2 * ((q : ℝ) + a) * Real.log ε⁻¹)

theorem residualThreshold_nonneg (q : ℕ) (a : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ residualThreshold q a ε :=
  mul_nonneg hε (Real.sqrt_nonneg _)

theorem residualThreshold_sq (q : ℕ) {a ε : ℝ}
    (ha : 0 ≤ a) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    residualThreshold q a ε ^ 2 =
      ε ^ 2 * (2 * ((q : ℝ) + a) * Real.log ε⁻¹) := by
  have hlog : 0 ≤ Real.log ε⁻¹ := by
    rw [Real.log_inv]
    exact neg_nonneg.mpr (Real.log_nonpos hε.le hε1)
  rw [residualThreshold, mul_pow, Real.sq_sqrt (by positivity)]

theorem threshold_exponential_div_noise_pow (q : ℕ) {a ε : ℝ}
    (ha : 0 ≤ a) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Real.exp (-(residualThreshold q a ε ^ 2) / (2 * ε ^ 2)) / ε ^ q = ε ^ a := by
  rw [residualThreshold_sq q ha hε hε1]
  have harg : -(ε ^ 2 * (2 * ((q : ℝ) + a) * Real.log ε⁻¹)) / (2 * ε ^ 2) =
      Real.log ε * ((q : ℝ) + a) := by
    rw [Real.log_inv]
    field_simp
  rw [harg, ← Real.rpow_def_of_pos hε, Real.rpow_add hε, Real.rpow_natCast]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ hε.ne')

/-- The logarithmic threshold really shrinks to zero at positive noise. -/
theorem tendsto_residualThreshold_zero (q : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (residualThreshold q a) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hlog : Tendsto (fun ε : ℝ => Real.log ε * ε ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      (tendsto_log_mul_rpow_nhdsGT_zero (r := (2 : ℕ)) (by norm_num))
  have hsq : Tendsto (fun ε : ℝ => residualThreshold q a ε ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hlog.neg.const_mul (2 * ((q : ℝ) + a))
    simp only [neg_zero, mul_zero] at h
    apply h.congr'
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    rw [residualThreshold_sq q ha.le hε.1 hε.2, Real.log_inv]
    ring
  have h := hsq.sqrt
  simp only [Real.sqrt_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact Real.sqrt_sq (residualThreshold_nonneg q a hε.le)

/-- An attained minimum rank, one derived constant and one noise window give
all positive polynomial residual-tail rates for the genuine posterior.
There is no nonescape or supplied evidence-floor premise. -/
theorem exists_minimumRank_actualPosterior_contraction_rate
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (μ : Measure (NSRSAmbient d)) [IsProbabilityMeasure μ]
    (prior : GaussianPriorCompatibility data μ) (hne : data.zeroFibre.Nonempty) :
    ∃ q : ℕ,
      (∃ alpha x, x ∈ data.stratum alpha ∧ data.normalRank x = q) ∧
      (∀ alpha x, x ∈ data.stratum alpha → q ≤ data.normalRank x) ∧
      ∃ C : ℝ, 0 < C ∧ ∃ ε0 : ℝ, 0 < ε0 ∧ ε0 ≤ 1 ∧
        ∀ a : ℝ, 0 < a →
          (∀ ε : ℝ, 0 < ε → ε ≤ ε0 →
            (residualPosteriorMeasure data μ ε
              {x | residualThreshold q a ε ≤ ‖data.residual x‖}).toReal ≤ C * ε ^ a) ∧
          Tendsto (fun ε : ℝ => (residualPosteriorMeasure data μ ε
            {x | residualThreshold q a ε ≤ ‖data.residual x‖}).toReal)
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨q, hq, hmin, c, hc, ε0, hε0, hfloor⟩ :=
    exists_minimumRank_fullEvidence_floor hclean howner prior hne
  refine ⟨q, hq, hmin, c⁻¹, inv_pos.mpr hc, min ε0 1,
    lt_min hε0 (by norm_num), min_le_right _ _, ?_⟩
  intro a ha
  have hbound : ∀ ε : ℝ, 0 < ε → ε ≤ min ε0 1 →
      (residualPosteriorMeasure data μ ε
        {x | residualThreshold q a ε ≤ ‖data.residual x‖}).toReal ≤ c⁻¹ * ε ^ a := by
    intro ε hε hsmall
    let S := {x | residualThreshold q a ε ≤ ‖data.residual x‖}
    have hS : MeasurableSet S :=
      measurableSet_le measurable_const
        (hclean.1.continuous.sub continuous_const).norm.measurable
    have hgap : ∀ x ∈ S, residualThreshold q a ε ^ 2 ≤ residualEnergy data x := by
      intro x hx
      exact (sq_le_sq₀ (residualThreshold_nonneg q a hε.le) (norm_nonneg _)).mpr hx
    have hevidence : c * ε ^ q ≤ energyGapEvidence μ (residualEnergy data) ε := by
      simpa only [energyGapEvidence, ← residualGaussianLikelihood_eq_energyGapLikelihood] using
        hfloor ε hε (hsmall.trans (min_le_left _ _))
    have h := energyGapPosteriorRegionWeight_le μ
      (measurable_residualEnergy data hclean) (residualEnergy_nonneg data)
      hε hc q S hS hgap hevidence
    rw [threshold_exponential_div_noise_pow q ha.le hε
      (hsmall.trans (min_le_right _ _))] at h
    rw [residualPosteriorMeasure_toReal_apply data hclean μ S hS hε]
    simpa only [energyGapPosteriorRegionWeight, energyGapEvidence,
      ← residualGaussianLikelihood_eq_energyGapLikelihood] using h
  refine ⟨hbound, ?_⟩
  have hpow : Tendsto (fun ε : ℝ => ε ^ a) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.zero_rpow ha.ne'] using
      ((Real.continuousAt_rpow_const (0 : ℝ) a (Or.inr ha.le)).tendsto.mono_left
        nhdsWithin_le_nhds)
  apply squeeze_zero' (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg)) ?_
    (by simpa using hpow.const_mul c⁻¹)
  filter_upwards [Ioc_mem_nhdsGT (lt_min hε0 (show (0 : ℝ) < 1 by norm_num))] with ε hε
  exact hbound ε hε.1 hε.2

end
end VPSP.P2NSRSResidualContractionRate

#print axioms VPSP.P2NSRSResidualContractionRate.threshold_exponential_div_noise_pow
#print axioms VPSP.P2NSRSResidualContractionRate.tendsto_residualThreshold_zero
#print axioms VPSP.P2NSRSResidualContractionRate.exists_minimumRank_actualPosterior_contraction_rate
