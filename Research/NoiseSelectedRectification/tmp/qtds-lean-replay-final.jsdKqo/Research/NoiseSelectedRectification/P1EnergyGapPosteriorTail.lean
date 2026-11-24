import Research.NoiseSelectedRectification.P1EnergyGapComplement

/-!
# Actual posterior tails from an energy gap

This is the global probabilistic completion of the elementary energy-gap
bound.  The prior is the actual probability measure `mu`; the likelihood is
the genuine Gaussian residual factor and the posterior event weight is its
literal normalized integral.  A positive energy gap on a measurable region,
together with an independently proved lower bound on the actual evidence,
forces that posterior weight to vanish at every fixed finite normal scaling.

No countable-envelope or field named after a complement is introduced here.
To apply the theorem to a nonproper atlas one must still derive the region as
the uncovered part of a true low-energy sublevel set and prove its gap from
the forward map.
-/

namespace VPSP.P1EnergyGapPosteriorTail

open Filter Topology MeasureTheory Set
open VPSP.P1EnergyGapComplement

noncomputable section

variable {X : Type*} [MeasurableSpace X]

/-- The actual unnormalized evidence under the probability prior `mu`. -/
def energyGapEvidence (mu : Measure X) (energy : X → ℝ) (epsilon : ℝ) : ℝ :=
  ∫ x, energyGapLikelihood energy epsilon x ∂mu

/-- The literal posterior weight assigned to a measurable region.  It is
defined using the full evidence, not a selected atlas normalizer. -/
def energyGapPosteriorRegionWeight (mu : Measure X) (energy : X → ℝ)
    (epsilon : ℝ) (region : Set X) : ℝ :=
  (∫ x in region, energyGapLikelihood energy epsilon x ∂mu) /
    energyGapEvidence mu energy epsilon

omit [MeasurableSpace X] in
theorem energyGapLikelihood_nonneg (energy : X → ℝ) (epsilon : ℝ) (x : X) :
    0 ≤ energyGapLikelihood energy epsilon x :=
  Real.exp_nonneg _

theorem measurable_energyGapLikelihood {energy : X → ℝ}
    (henergy : Measurable energy) (epsilon : ℝ) :
    Measurable (energyGapLikelihood energy epsilon) := by
  unfold energyGapLikelihood
  fun_prop

/-- A nonnegative residual energy makes the actual likelihood integrable
under any probability prior. -/
theorem integrable_energyGapLikelihood
    (mu : Measure X) [IsProbabilityMeasure mu] {energy : X → ℝ}
    (henergy : Measurable energy) (henergy_nonneg : ∀ x, 0 ≤ energy x)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Integrable (energyGapLikelihood energy epsilon) mu := by
  have hmeas : AEStronglyMeasurable (energyGapLikelihood energy epsilon) mu :=
    (measurable_energyGapLikelihood henergy epsilon).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂mu, ‖energyGapLikelihood energy epsilon x‖ ≤ (1 : ℝ) := by
    filter_upwards with x
    have hden : 0 < 2 * epsilon ^ 2 := by positivity
    have hnonneg : 0 ≤ energyGapLikelihood energy epsilon x :=
      energyGapLikelihood_nonneg energy epsilon x
    have hexponent : -(energy x) / (2 * epsilon ^ 2) ≤ 0 := by
      rw [show -(energy x) / (2 * epsilon ^ 2) =
        -(energy x / (2 * epsilon ^ 2)) by ring]
      exact neg_nonpos.mpr (div_nonneg (henergy_nonneg x) hden.le)
    calc
      ‖energyGapLikelihood energy epsilon x‖ = energyGapLikelihood energy epsilon x :=
        Real.norm_of_nonneg hnonneg
      _ ≤ 1 := by
        unfold energyGapLikelihood
        exact Real.exp_le_one_iff.mpr hexponent
  exact (integrable_const (1 : ℝ)).mono' hmeas hbound

/-- A positive gap on a literal measurable region bounds its **actual**
unnormalized likelihood integral by the gap exponential, using only that the
prior is a probability measure. -/
theorem setIntegral_energyGapLikelihood_le_gapExponential
    (mu : Measure X) [IsProbabilityMeasure mu] {energy : X → ℝ}
    (henergy : Measurable energy) (henergy_nonneg : ∀ x, 0 ≤ energy x)
    {epsilon delta : ℝ} (hepsilon : 0 < epsilon) (region : Set X)
    (hregion : MeasurableSet region) (hgap : ∀ x ∈ region, delta ≤ energy x) :
    (∫ x in region, energyGapLikelihood energy epsilon x ∂mu) ≤
      Real.exp (-delta / (2 * epsilon ^ 2)) := by
  let C : ℝ := Real.exp (-delta / (2 * epsilon ^ 2))
  have hInt : Integrable (energyGapLikelihood energy epsilon) mu :=
    integrable_energyGapLikelihood mu henergy henergy_nonneg hepsilon
  have hmono :
      (∫ x in region, energyGapLikelihood energy epsilon x ∂mu) ≤
        ∫ _x in region, C ∂mu := by
    apply setIntegral_mono_on hInt.integrableOn integrableOn_const hregion
    intro x hx
    exact energyGapLikelihood_le hepsilon (hgap x hx)
  have hmassENN : mu region ≤ 1 := by
    calc
      mu region ≤ mu Set.univ := measure_mono (subset_univ region)
      _ = 1 := measure_univ
  have hmass : (mu region).toReal ≤ 1 := by
    have hreal := ENNReal.toReal_mono (show (1 : ENNReal) ≠ ⊤ by simp) hmassENN
    simpa using hreal
  have hC : 0 ≤ C := Real.exp_nonneg _
  calc
    (∫ x in region, energyGapLikelihood energy epsilon x ∂mu) ≤
        ∫ _x in region, C ∂mu := hmono
    _ = C * (mu region).toReal := by
      rw [setIntegral_const]
      simp [Measure.real, mul_comm]
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hmass hC
    _ = Real.exp (-delta / (2 * epsilon ^ 2)) := by simp [C]

/-- Evidence-lower-bound conversion.  If the full actual evidence is at
least `evidenceFloor * epsilon^q`, then a gap region has the displayed
normalized posterior bound.  The lower bound is deliberately an explicit
hypothesis: proving it is the finite-head/local-normal analysis, not an
atlas-tail assumption. -/
theorem energyGapPosteriorRegionWeight_le
    (mu : Measure X) [IsProbabilityMeasure mu] {energy : X → ℝ}
    (henergy : Measurable energy) (henergy_nonneg : ∀ x, 0 ≤ energy x)
    {epsilon delta evidenceFloor : ℝ} (hepsilon : 0 < epsilon)
    (hevidenceFloor : 0 < evidenceFloor) (q : ℕ) (region : Set X)
    (hregion : MeasurableSet region) (hgap : ∀ x ∈ region, delta ≤ energy x)
    (hevidence : evidenceFloor * epsilon ^ q ≤ energyGapEvidence mu energy epsilon) :
    energyGapPosteriorRegionWeight mu energy epsilon region ≤
      evidenceFloor⁻¹ *
        (Real.exp (-delta / (2 * epsilon ^ 2)) / epsilon ^ q) := by
  let numerator : ℝ := ∫ x in region, energyGapLikelihood energy epsilon x ∂mu
  let upper : ℝ := Real.exp (-delta / (2 * epsilon ^ 2))
  let lower : ℝ := evidenceFloor * epsilon ^ q
  have hnum_nonneg : 0 ≤ numerator := by
    dsimp [numerator]
    apply integral_nonneg_of_ae
    filter_upwards with x
    exact energyGapLikelihood_nonneg energy epsilon x
  have hlower_pos : 0 < lower := by
    dsimp [lower]
    exact mul_pos hevidenceFloor (pow_pos hepsilon _)
  have hevidence_pos : 0 < energyGapEvidence mu energy epsilon :=
    lt_of_lt_of_le hlower_pos hevidence
  have hupper_nonneg : 0 ≤ upper := Real.exp_nonneg _
  have hnum_le : numerator ≤ upper := by
    dsimp [numerator, upper]
    exact setIntegral_energyGapLikelihood_le_gapExponential mu henergy henergy_nonneg
      hepsilon region hregion hgap
  unfold energyGapPosteriorRegionWeight
  change numerator / energyGapEvidence mu energy epsilon ≤ _
  calc
    numerator / energyGapEvidence mu energy epsilon ≤
        upper / energyGapEvidence mu energy epsilon :=
      div_le_div_of_nonneg_right hnum_le hevidence_pos.le
    _ ≤ upper / lower :=
      div_le_div_of_nonneg_left hupper_nonneg hlower_pos hevidence
    _ = evidenceFloor⁻¹ * (upper / epsilon ^ q) := by
      dsimp [lower]
      field_simp [ne_of_gt hevidenceFloor, ne_of_gt hepsilon]

/-- A global positive energy gap and an evidence lower bound force actual
posterior weight of the region to vanish.  This is the reusable end product
for an atlas complement once geometric low-sublevel coverage has supplied the
gap. -/
theorem energyGapPosteriorRegionWeight_tendsto_zero
    (mu : Measure X) [IsProbabilityMeasure mu] {energy : X → ℝ}
    (henergy : Measurable energy) (henergy_nonneg : ∀ x, 0 ≤ energy x)
    {delta evidenceFloor : ℝ} (hdelta : 0 < delta)
    (hevidenceFloor : 0 < evidenceFloor) (q : ℕ) (region : Set X)
    (hregion : MeasurableSet region) (hgap : ∀ x ∈ region, delta ≤ energy x)
    (hevidence : ∀ epsilon : ℝ, 0 < epsilon →
      evidenceFloor * epsilon ^ q ≤ energyGapEvidence mu energy epsilon) :
    Tendsto (fun epsilon : ℝ => energyGapPosteriorRegionWeight mu energy epsilon region)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have htail : Tendsto (fun epsilon : ℝ =>
      evidenceFloor⁻¹ * (Real.exp (-delta / (2 * epsilon ^ 2)) / epsilon ^ q))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul
      (rescaled_energyGap_tail_tendsto_zero hdelta q))
  apply squeeze_zero'
    (by
      filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
      have hlower := hevidence epsilon hepsilon
      have hden_pos : 0 < energyGapEvidence mu energy epsilon := by
        have : 0 < evidenceFloor * epsilon ^ q :=
          mul_pos hevidenceFloor (pow_pos hepsilon _)
        exact lt_of_lt_of_le this hlower
      unfold energyGapPosteriorRegionWeight
      exact div_nonneg
        (integral_nonneg_of_ae
          (ae_restrict_of_ae (ae_of_all mu fun x =>
            energyGapLikelihood_nonneg energy epsilon x))) hden_pos.le)
    ?_ htail
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  exact energyGapPosteriorRegionWeight_le mu henergy henergy_nonneg hepsilon
    hevidenceFloor q region hregion hgap (hevidence epsilon hepsilon)

/-- The same actual-posterior conclusion when the evidence lower bound is
available only eventually at positive small noise.  This is the form produced
by local Laplace estimates: no global-in-noise lower bound is claimed or
needed for a limit at zero. -/
theorem energyGapPosteriorRegionWeight_tendsto_zero_of_eventual_evidence
    (mu : Measure X) [IsProbabilityMeasure mu] {energy : X → ℝ}
    (henergy : Measurable energy) (henergy_nonneg : ∀ x, 0 ≤ energy x)
    {delta evidenceFloor : ℝ} (hdelta : 0 < delta)
    (hevidenceFloor : 0 < evidenceFloor) (q : ℕ) (region : Set X)
    (hregion : MeasurableSet region) (hgap : ∀ x ∈ region, delta ≤ energy x)
    (hevidence : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      evidenceFloor * epsilon ^ q ≤ energyGapEvidence mu energy epsilon) :
    Tendsto (fun epsilon : ℝ => energyGapPosteriorRegionWeight mu energy epsilon region)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have htail : Tendsto (fun epsilon : ℝ =>
      evidenceFloor⁻¹ * (Real.exp (-delta / (2 * epsilon ^ 2)) / epsilon ^ q))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul
      (rescaled_energyGap_tail_tendsto_zero hdelta q))
  apply squeeze_zero'
    (by
      filter_upwards [self_mem_nhdsWithin, hevidence] with epsilon hepsilon hlower
      have hden_pos : 0 < energyGapEvidence mu energy epsilon := by
        have : 0 < evidenceFloor * epsilon ^ q :=
          mul_pos hevidenceFloor (pow_pos hepsilon _)
        exact lt_of_lt_of_le this hlower
      unfold energyGapPosteriorRegionWeight
      exact div_nonneg
        (integral_nonneg_of_ae
          (ae_restrict_of_ae (ae_of_all mu fun x =>
            energyGapLikelihood_nonneg energy epsilon x))) hden_pos.le)
    ?_ htail
  filter_upwards [self_mem_nhdsWithin, hevidence] with epsilon hepsilon hlower
  exact energyGapPosteriorRegionWeight_le mu henergy henergy_nonneg hepsilon
    hevidenceFloor q region hregion hgap hlower

end

end VPSP.P1EnergyGapPosteriorTail

#print axioms
  VPSP.P1EnergyGapPosteriorTail.setIntegral_energyGapLikelihood_le_gapExponential
#print axioms
  VPSP.P1EnergyGapPosteriorTail.energyGapPosteriorRegionWeight_le
#print axioms
  VPSP.P1EnergyGapPosteriorTail.energyGapPosteriorRegionWeight_tendsto_zero
#print axioms
  VPSP.P1EnergyGapPosteriorTail.energyGapPosteriorRegionWeight_tendsto_zero_of_eventual_evidence
