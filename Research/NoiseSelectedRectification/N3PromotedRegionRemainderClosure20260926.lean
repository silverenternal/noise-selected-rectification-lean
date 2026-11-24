import Research.NoiseSelectedRectification.P2N3UniformPriorMassEnvelope20260926
import Research.NoiseSelectedRectification.P2N3PromotedRegionGapBridge20260926

/-!
# N3 whole-promoted-region remainder closure

The promoted-region gap theorem and the uniform Gaussian envelope compose for
one specific remainder: the complement of the whole promoted allocation.  This
is a genuine global N3 atom.  It is intentionally not stated for an individual
allocated cell, whose complement contains the other cells.
-/
namespace VPSP.N3PromotedRegionRemainderClosure20260926

open Filter MeasureTheory Set Topology
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P1EnergyGapComplement
open VPSP.P2N3UniformPriorMassEnvelope20260926
open VPSP.P2NSRSPromotedComplementTail

noncomputable section

theorem rescaled_promotedRegion_complement_likelihood_tendsto_zero
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (q : ℕ) :
    Tendsto
      (fun epsilon : ℝ =>
        (∫ x in (nearLevelCanonicalAllocatedRegion data hclean howner
          hnonescape hne)ᶜ,
          residualGaussianLikelihood data epsilon x ∂mu) /
          epsilon ^ q)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hmeas : MeasurableSet
      ((nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ) :=
    (measurableSet_nearLevelCanonicalAllocatedRegion
      data hclean howner hnonescape hne).compl
  have hsub :
      (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ ⊆
        (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ :=
    Subset.rfl
  exact rescaled_setIntegral_residualGaussianLikelihood_tendsto_zero_uniform_prior
    data hclean howner hnonescape hne mu
    (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ
    hmeas hsub q

/-- The corresponding whole-region pointwise envelope for a bounded test. -/
theorem norm_promotedRegion_complement_test_integral_le_gap
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (test : NSRSAmbient d → ℝ) (bound : ℝ)
    (hbound : ∀ x, ‖test x‖ ≤ bound)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ‖∫ x in (nearLevelCanonicalAllocatedRegion data hclean howner
      hnonescape hne)ᶜ,
      test x * residualGaussianLikelihood data epsilon x ∂mu‖ ≤
      bound * Real.exp
        (-(Classical.choose hnonescape ^ 2 / (2 * epsilon ^ 2))) := by
  have hmeas : MeasurableSet
      ((nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ) :=
    (measurableSet_nearLevelCanonicalAllocatedRegion
      data hclean howner hnonescape hne).compl
  have hsub :
      (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ ⊆
        (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ :=
    Subset.rfl
  exact norm_setIntegral_test_mul_residualGaussianLikelihood_le_promoted_gap_uniform_prior
    data hclean howner hnonescape hne mu
    (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ
    hmeas hsub test bound hbound hepsilon


/-- A bounded test inherits the same super-polynomial rescaled decay on the
whole promoted-region complement. -/
theorem rescaled_promotedRegion_complement_test_integral_tendsto_zero
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (test : NSRSAmbient d → ℝ) (bound : ℝ)
    (hbound : ∀ x, ‖test x‖ ≤ bound)
    (q : ℕ) :
    Tendsto
      (fun epsilon : ℝ =>
        ‖∫ x in (nearLevelCanonicalAllocatedRegion data hclean howner
          hnonescape hne)ᶜ,
          test x * residualGaussianLikelihood data epsilon x ∂mu‖ /
          epsilon ^ q)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hbound_nonneg : 0 ≤ bound := by
    rcases hne with ⟨x, _⟩
    exact (norm_nonneg (test x)).trans (hbound x)
  have hgap : Tendsto (fun epsilon : ℝ =>
      Real.exp (-(Classical.choose hnonescape ^ 2 / (2 * epsilon ^ 2))) /
        epsilon ^ q) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [neg_div] using
      (rescaled_energyGap_tail_tendsto_zero
        (sq_pos_of_pos (Classical.choose_spec hnonescape).1) q)
  have htail : Tendsto (fun epsilon : ℝ =>
      bound * (Real.exp (-(Classical.choose hnonescape ^ 2 /
        (2 * epsilon ^ 2))) / epsilon ^ q))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds.mul hgap)
  apply squeeze_zero'
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact div_nonneg (norm_nonneg _) (pow_pos hepsilon q).le
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    have henv := norm_promotedRegion_complement_test_integral_le_gap
      data hclean howner hnonescape hne mu test bound
      hbound hepsilon
    have hdiv := div_le_div_of_nonneg_right henv (pow_pos hepsilon q).le
    simpa [mul_div_assoc] using hdiv
  · exact htail

end
end VPSP.N3PromotedRegionRemainderClosure20260926

#print axioms VPSP.N3PromotedRegionRemainderClosure20260926.rescaled_promotedRegion_complement_likelihood_tendsto_zero
#print axioms VPSP.N3PromotedRegionRemainderClosure20260926.norm_promotedRegion_complement_test_integral_le_gap
#print axioms VPSP.N3PromotedRegionRemainderClosure20260926.rescaled_promotedRegion_complement_test_integral_tendsto_zero
