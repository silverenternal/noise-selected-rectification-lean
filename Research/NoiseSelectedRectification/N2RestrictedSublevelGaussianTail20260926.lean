import Research.NoiseSelectedRectification.P2SublevelEvidencePowerLaw
import Research.NoiseSelectedRectification.P1EnergyGapComplement

/-! A restricted physical-region sublevel power bound gives a finite-noise
Gaussian likelihood estimate on that same region. This avoids summing local
chart determinant/centre constants. -/

namespace VPSP.N2RestrictedSublevelGaussianTail20260926

open Set MeasureTheory Filter Topology
open VPSP.P2SublevelEvidencePowerLaw
open VPSP.P1EnergyGapComplement

noncomputable section

/-- On a measurable physical region, local residual-sublevel volume of order
`t^q` controls its actual Gaussian likelihood at order `epsilon^q`, with a
single exterior exponential error. The proof modifies the residual outside
the region and applies the existing global shell theorem to the genuine
probability prior; no conditional prior or chart atlas is introduced. -/
theorem restricted_gaussianEvidence_le_power_add_exponential
    {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) [IsProbabilityMeasure mu]
    (rho : Ω → ℝ) (hrho : Measurable rho) (hnonneg : ∀ x, 0 ≤ rho x)
    (S : Set Ω) (hS : MeasurableSet S)
    {delta C : ℝ} (hdelta : 0 < delta) (q : ℕ)
    (hvolume : ∀ t : ℝ, 0 < t → t ≤ delta / 2 →
      mu.real (S ∩ {x | rho x ≤ t}) ≤ C * t ^ q)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ x in S, gaussianLikelihood rho epsilon x ∂mu) ≤
      powerShellConstant q * C * epsilon ^ q +
        Real.exp (-(delta / 2) ^ 2 / (2 * epsilon ^ 2)) := by
  classical
  let rhoS : Ω → ℝ := fun x => if x ∈ S then rho x else delta
  have hrhoS : Measurable rhoS := hrho.ite hS measurable_const
  have hnonnegS : ∀ x, 0 ≤ rhoS x := by
    intro x
    by_cases hx : x ∈ S
    · simpa [rhoS, hx] using hnonneg x
    · simp [rhoS, hx, hdelta.le]
  have hset (t : ℝ) (ht : t ≤ delta / 2) :
      {x | rhoS x ≤ t} = S ∩ {x | rho x ≤ t} := by
    ext x
    by_cases hx : x ∈ S
    · simp [rhoS, hx]
    · have htdelta : t < delta := lt_of_le_of_lt ht (half_lt_self hdelta)
      simp [rhoS, hx, not_le_of_gt htdelta]
  have hvolumeS : ∀ t : ℝ, 0 < t → t ≤ delta / 2 →
      sublevelMass mu rhoS t ≤ C * t ^ q := by
    intro t ht htdelta
    simpa only [sublevelMass, hset t htdelta, Measure.real] using hvolume t ht htdelta
  have hbound := evidence_le_power_add_exponential
    mu rhoS hrhoS hnonnegS (half_pos hdelta) q hvolumeS hepsilon
  have heq : (∫ x in S, gaussianLikelihood rho epsilon x ∂mu) =
      ∫ x in S, gaussianLikelihood rhoS epsilon x ∂mu := by
    apply setIntegral_congr_fun hS
    intro x hx
    simp [gaussianLikelihood, rhoS, hx]
  have hint := integrable_gaussianLikelihood mu rhoS hrhoS epsilon
  have hle : (∫ x in S, gaussianLikelihood rhoS epsilon x ∂mu) ≤
      gaussianEvidence mu rhoS epsilon :=
    setIntegral_le_integral hint
      (ae_of_all _ (fun x => (gaussianLikelihood_nonneg_le_one rhoS epsilon x).1))
  rw [heq]
  exact hle.trans hbound

/-- The same-region converse at the matching scale: a small Gaussian
likelihood on `S` forces small residual-sublevel mass on `S`. This is a
necessary quantitative check for any proposed physical-tail certificate. -/
theorem restricted_sublevelMass_le_exp_half_mul_gaussianEvidence
    {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) [IsProbabilityMeasure mu]
    (rho : Ω → ℝ) (hrho : Measurable rho) (hnonneg : ∀ x, 0 ≤ rho x)
    (S : Set Ω) (hS : MeasurableSet S)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    mu.real (S ∩ {x | rho x ≤ epsilon}) ≤
      Real.exp (1 / 2) *
        (∫ x in S, gaussianLikelihood rho epsilon x ∂mu) := by
  let T := S ∩ {x | rho x ≤ epsilon}
  have hT : MeasurableSet T := hS.inter (measurableSet_le hrho measurable_const)
  have hlow : (∫ x in T, Real.exp (-(1 / 2 : ℝ)) ∂mu) ≤
      ∫ x in T, gaussianLikelihood rho epsilon x ∂mu := by
    apply setIntegral_mono_on (integrable_const _)
      (integrable_gaussianLikelihood mu rho hrho epsilon).integrableOn hT
    intro x hx
    have hrx : rho x ≤ epsilon := hx.2
    apply Real.exp_le_exp.mpr
    have hsq : (rho x) ^ 2 ≤ epsilon ^ 2 :=
      (sq_le_sq₀ (hnonneg x) hepsilon.le).mpr hrx
    have hden : 0 ≤ 2 * epsilon ^ 2 := by positivity
    have hle := div_le_div_of_nonneg_right (neg_le_neg hsq) hden
    have heq : -epsilon ^ 2 / (2 * epsilon ^ 2) = -(1 / 2 : ℝ) := by
      field_simp [hepsilon.ne']
    simpa only [heq] using hle
  have hTS : T ⊆ S := inter_subset_left
  have hwhole : (∫ x in T, gaussianLikelihood rho epsilon x ∂mu) ≤
      ∫ x in S, gaussianLikelihood rho epsilon x ∂mu := by
    apply setIntegral_mono_set
      (integrable_gaussianLikelihood mu rho hrho epsilon).integrableOn
      (ae_of_all _ (fun x => (gaussianLikelihood_nonneg_le_one rho epsilon x).1))
      (ae_of_all _ hTS)
  have hraw : mu.real T * Real.exp (-(1 / 2 : ℝ)) ≤
      ∫ x in S, gaussianLikelihood rho epsilon x ∂mu := by
    simpa only [integral_const, Measure.restrict_apply_univ, Measure.real,
      smul_eq_mul] using hlow.trans hwhole
  have hh := mul_le_mul_of_nonneg_left hraw (Real.exp_nonneg (1 / 2))
  have hexp : Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    mu.real T = Real.exp (1 / 2) *
        (mu.real T * Real.exp (-(1 / 2 : ℝ))) := by
          rw [mul_left_comm, hexp, mul_one]
    _ ≤ _ := hh

/-- If physical tail regions have sublevel constants tending to zero, one
fixed tail region captures all sufficiently small-noise likelihoods after
rank normalization. This is a genuinely countable-tail alternative to
summability of per-chart determinant/centre coefficients. -/
theorem exists_eventual_uniform_restricted_gaussian_tail
    {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) [IsProbabilityMeasure mu]
    (rho : Ω → ℝ) (hrho : Measurable rho) (hnonneg : ∀ x, 0 ≤ rho x)
    (S : ℕ → Set Ω) (hS : ∀ N, MeasurableSet (S N))
    {delta : ℝ} (hdelta : 0 < delta) (q : ℕ)
    (C : ℕ → ℝ) (hC : Tendsto C atTop (𝓝 0))
    (hvolume : ∀ (N : ℕ) (t : ℝ), 0 < t → t ≤ delta / 2 →
      mu.real (S N ∩ {x | rho x ≤ t}) ≤ C N * t ^ q)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ x in S N, gaussianLikelihood rho epsilon x ∂mu) / epsilon ^ q < eta := by
  have hCsmall : ∀ᶠ N : ℕ in atTop,
      powerShellConstant q * C N < eta / 2 := by
    have h := hC.const_mul (powerShellConstant q)
    exact h.eventually (Iio_mem_nhds (by simpa using (show (0 : ℝ) < eta / 2 by linarith)))
  obtain ⟨N, hN⟩ := hCsmall.exists
  refine ⟨N, ?_⟩
  have htail := rescaled_energyGap_tail_tendsto_zero
    (sq_pos_of_pos (half_pos hdelta)) q
  have htailSmall : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      Real.exp (-(delta / 2) ^ 2 / (2 * epsilon ^ 2)) / epsilon ^ q < eta / 2 :=
    htail.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < eta / 2))
  filter_upwards [htailSmall, self_mem_nhdsWithin] with epsilon htailε hepsilon
  have hbound := restricted_gaussianEvidence_le_power_add_exponential
    mu rho hrho hnonneg (S N) (hS N) hdelta q (hvolume N) hepsilon
  have hp : 0 < epsilon ^ q := pow_pos hepsilon q
  calc
    (∫ x in S N, gaussianLikelihood rho epsilon x ∂mu) / epsilon ^ q ≤
        (powerShellConstant q * C N * epsilon ^ q +
          Real.exp (-(delta / 2) ^ 2 / (2 * epsilon ^ 2))) / epsilon ^ q :=
      div_le_div_of_nonneg_right hbound hp.le
    _ = powerShellConstant q * C N +
        Real.exp (-(delta / 2) ^ 2 / (2 * epsilon ^ 2)) / epsilon ^ q := by
      field_simp [hp.ne']
    _ < eta := by linarith

/-- The same selected head also has a small normalized residual-sublevel
tail at the matching scale. This is a checkable geometric consequence of the
Gaussian-tail theorem, not an independent zero-fibre assertion. -/
theorem exists_eventual_uniform_restricted_sublevel_tail
    {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) [IsProbabilityMeasure mu]
    (rho : Ω → ℝ) (hrho : Measurable rho) (hnonneg : ∀ x, 0 ≤ rho x)
    (S : ℕ → Set Ω) (hS : ∀ N, MeasurableSet (S N))
    {delta : ℝ} (hdelta : 0 < delta) (q : ℕ)
    (C : ℕ → ℝ) (hC : Tendsto C atTop (𝓝 0))
    (hvolume : ∀ (N : ℕ) (t : ℝ), 0 < t → t ≤ delta / 2 →
      mu.real (S N ∩ {x | rho x ≤ t}) ≤ C N * t ^ q)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      mu.real (S N ∩ {x | rho x ≤ epsilon}) / epsilon ^ q < eta := by
  have hscale : 0 < eta / Real.exp (1 / 2) :=
    div_pos heta (Real.exp_pos _)
  obtain ⟨N, hN⟩ := exists_eventual_uniform_restricted_gaussian_tail
    mu rho hrho hnonneg S hS hdelta q C hC hvolume hscale
  refine ⟨N, ?_⟩
  filter_upwards [hN, self_mem_nhdsWithin] with epsilon htail hepsilon
  have hsub := restricted_sublevelMass_le_exp_half_mul_gaussianEvidence
    mu rho hrho hnonneg (S N) (hS N) hepsilon
  have hp : 0 ≤ epsilon ^ q := (pow_pos hepsilon q).le
  have hdiv := div_le_div_of_nonneg_right hsub hp
  have he : 0 < Real.exp (1 / 2) := Real.exp_pos _
  rw [mul_div_assoc] at hdiv
  have hmul := mul_lt_mul_of_pos_left htail he
  calc
    mu.real (S N ∩ {x | rho x ≤ epsilon}) / epsilon ^ q ≤
        Real.exp (1 / 2) *
          ((∫ x in S N, gaussianLikelihood rho epsilon x ∂mu) / epsilon ^ q) := hdiv
    _ < Real.exp (1 / 2) * (eta / Real.exp (1 / 2)) := hmul
    _ = eta := by field_simp [he.ne']

end
end VPSP.N2RestrictedSublevelGaussianTail20260926

#print axioms VPSP.N2RestrictedSublevelGaussianTail20260926.restricted_gaussianEvidence_le_power_add_exponential
#print axioms VPSP.N2RestrictedSublevelGaussianTail20260926.restricted_sublevelMass_le_exp_half_mul_gaussianEvidence
#print axioms VPSP.N2RestrictedSublevelGaussianTail20260926.exists_eventual_uniform_restricted_gaussian_tail
#print axioms VPSP.N2RestrictedSublevelGaussianTail20260926.exists_eventual_uniform_restricted_sublevel_tail
