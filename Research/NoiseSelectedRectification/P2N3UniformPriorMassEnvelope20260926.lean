import Research.NoiseSelectedRectification.P2NSRSPromotedComplementTail

/-!
# N3 epsilon-uniform prior-mass envelope

A probability prior contributes at most unit real mass to every measurable
remainder.  Combined with the promoted-complement Gaussian gap, this removes
an unnecessary remainder-dependent factor from the off-fibre caller.  The
result is deliberately an envelope only: it does not assert that a physical
cell remainder is contained in the promoted complement; that inclusion remains
an explicit geometric hypothesis in the caller.
-/

namespace VPSP.P2N3UniformPriorMassEnvelope20260926

open Filter MeasureTheory Set Topology
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P1EnergyGapComplement

noncomputable section

/-- Under a probability prior, every measurable remainder contained in the
promoted complement has Gaussian mass bounded by the gap exponential alone.
This is the sharp prior-uniform form of the remainder envelope. -/
theorem setIntegral_residualGaussianLikelihood_le_promoted_gap_uniform_prior
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (remainder : Set (NSRSAmbient d))
    (hmeas : MeasurableSet remainder)
    (hsub : remainder ⊆
      (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ x in remainder, residualGaussianLikelihood data epsilon x ∂mu) ≤
      Real.exp (-(Classical.choose hnonescape ^ 2 / (2 * epsilon ^ 2))) := by
  have hmass : (mu remainder).toReal ≤ (1 : ℝ) := by
    have hμ : mu remainder ≤ (1 : ENNReal) := by
      calc
        mu remainder ≤ mu Set.univ := measure_mono (subset_univ remainder)
        _ = 1 := IsProbabilityMeasure.measure_univ
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_mono (by exact ENNReal.one_ne_top) hμ)
  have hbase := setIntegral_residualGaussianLikelihood_le_remainder_gap_mul_measure
    data hclean howner hnonescape hne mu remainder hmeas hsub hepsilon
  have hexp_nonneg : 0 ≤
      Real.exp (-(Classical.choose hnonescape ^ 2 / (2 * epsilon ^ 2))) :=
    Real.exp_nonneg _
  calc
    (∫ x in remainder, residualGaussianLikelihood data epsilon x ∂mu) ≤
        Real.exp (-(Classical.choose hnonescape ^ 2 / (2 * epsilon ^ 2))) *
          (mu remainder).toReal := hbase
    _ ≤ Real.exp (-(Classical.choose hnonescape ^ 2 / (2 * epsilon ^ 2))) * 1 :=
      mul_le_mul_of_nonneg_left hmass hexp_nonneg
    _ = Real.exp (-(Classical.choose hnonescape ^ 2 / (2 * epsilon ^ 2))) := by ring

/-- The uniform envelope is super-polynomially small after every finite
normal rescaling.  This is the direct epsilon-uniform remainder caller for
`P2N3PhysicalRemainderBoundCaller20260926`. -/
theorem rescaled_setIntegral_residualGaussianLikelihood_tendsto_zero_uniform_prior
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (remainder : Set (NSRSAmbient d))
    (hmeas : MeasurableSet remainder)
    (hsub : remainder ⊆
      (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ)
    (q : ℕ) :
    Tendsto (fun epsilon : ℝ =>
      (∫ x in remainder, residualGaussianLikelihood data epsilon x ∂mu) /
        epsilon ^ q)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have htail : Tendsto (fun epsilon : ℝ =>
      Real.exp (-(Classical.choose hnonescape ^ 2 / (2 * epsilon ^ 2))) /
        epsilon ^ q) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    by
      simpa only [neg_div] using
        (rescaled_energyGap_tail_tendsto_zero
          (sq_pos_of_pos (Classical.choose_spec hnonescape).1) q)
  apply squeeze_zero'
    (by
      filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
      exact div_nonneg
        (integral_nonneg_of_ae
          (ae_restrict_of_ae (ae_of_all mu fun x => Real.exp_nonneg _)))
        (pow_pos hepsilon q).le)
    ?_ htail
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  have hbase := setIntegral_residualGaussianLikelihood_le_promoted_gap_uniform_prior
    data hclean howner hnonescape hne mu remainder hmeas hsub hepsilon
  exact div_le_div_of_nonneg_right hbase (pow_pos hepsilon q).le

/-- The corresponding bounded-observable numerator envelope is also uniform in
both the measurable remainder and the probability prior. -/
theorem norm_setIntegral_test_mul_residualGaussianLikelihood_le_promoted_gap_uniform_prior
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (remainder : Set (NSRSAmbient d))
    (hmeas : MeasurableSet remainder)
    (hsub : remainder ⊆
      (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ)
    (test : NSRSAmbient d → ℝ) (bound : ℝ)
    (hbound : ∀ x, ‖test x‖ ≤ bound)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ‖∫ x in remainder,
        test x * residualGaussianLikelihood data epsilon x ∂mu‖ ≤
      bound * Real.exp (-(Classical.choose hnonescape ^ 2 / (2 * epsilon ^ 2))) := by
  have hbound_nonneg : 0 ≤ bound := by
    rcases hne with ⟨x, _⟩
    exact (norm_nonneg _).trans (hbound x)
  have hbase := norm_setIntegral_test_mul_residualGaussianLikelihood_le_remainder_gap_mul_measure
    data hclean howner hnonescape hne mu remainder hmeas hsub test bound hbound hepsilon
  have hmass : (mu remainder).toReal ≤ (1 : ℝ) := by
    have hμ : mu remainder ≤ (1 : ENNReal) := by
      calc
        mu remainder ≤ mu Set.univ := measure_mono (subset_univ remainder)
        _ = 1 := IsProbabilityMeasure.measure_univ
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_mono (by exact ENNReal.one_ne_top) hμ)
  have hnonneg : 0 ≤ Real.exp (-(Classical.choose hnonescape ^ 2 / (2 * epsilon ^ 2))) :=
    Real.exp_nonneg _
  calc
    ‖∫ x in remainder, test x * residualGaussianLikelihood data epsilon x ∂mu‖ ≤
        bound * (Real.exp (-(Classical.choose hnonescape ^ 2 / (2 * epsilon ^ 2))) *
          (mu remainder).toReal) := hbase
    _ ≤ bound * (Real.exp (-(Classical.choose hnonescape ^ 2 / (2 * epsilon ^ 2))) * 1) := by
      gcongr
    _ = bound * Real.exp (-(Classical.choose hnonescape ^ 2 / (2 * epsilon ^ 2))) := by ring

end
end VPSP.P2N3UniformPriorMassEnvelope20260926

#print axioms VPSP.P2N3UniformPriorMassEnvelope20260926.setIntegral_residualGaussianLikelihood_le_promoted_gap_uniform_prior
#print axioms VPSP.P2N3UniformPriorMassEnvelope20260926.norm_setIntegral_test_mul_residualGaussianLikelihood_le_promoted_gap_uniform_prior
#print axioms VPSP.P2N3UniformPriorMassEnvelope20260926.rescaled_setIntegral_residualGaussianLikelihood_tendsto_zero_uniform_prior
