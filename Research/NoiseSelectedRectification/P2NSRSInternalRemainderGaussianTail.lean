import Research.NoiseSelectedRectification.P2NSRSResidualContractionRate

/-!
# Quantitative tail atom for an internal ambient remainder

An ambient remainder needs no physical reassembly when it has a directly
verifiable residual barrier at the logarithmic noise scale.  This module
transfers the already-derived posterior residual tail to every such remainder.
It deliberately does not derive the barrier from allocation data.
-/

namespace VPSP.P2NSRSInternalRemainderGaussianTail

open Filter Topology MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility
open VPSP.P2NSRSResidualContractionRate

noncomputable section

/-- Any ambient remainder lying beyond the derived logarithmic residual
threshold has arbitrarily high polynomially vanishing posterior mass.  The
only remainder-specific premise is the displayed pointwise threshold
containment, so no source allocation, normal chart, or slice charge is used.
-/
theorem exists_offFibre_remainder_polynomial_tail
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (prior : GaussianPriorCompatibility data mu) (hne : data.zeroFibre.Nonempty) :
    ∃ q : ℕ,
      (∃ alpha x, x ∈ data.stratum alpha ∧ data.normalRank x = q) ∧
      (∀ alpha x, x ∈ data.stratum alpha → q ≤ data.normalRank x) ∧
      ∃ C : ℝ, 0 < C ∧ ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
        ∀ a : ℝ, 0 < a → ∀ remainder : ℝ → Set (NSRSAmbient d),
          (∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon0 →
            ∀ z, z ∈ remainder epsilon →
              residualThreshold q a epsilon ≤ ‖data.residual z‖) →
          (∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon0 →
            (residualPosteriorMeasure data mu epsilon (remainder epsilon)).toReal ≤
              C * epsilon ^ a) ∧
          Tendsto (fun epsilon : ℝ =>
            (residualPosteriorMeasure data mu epsilon (remainder epsilon)).toReal)
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨q, hq, hmin, C, hC, epsilon0, hepsilon0, hepsilon0_one, htail⟩ :=
    exists_minimumRank_actualPosterior_contraction_rate data hclean howner mu prior hne
  refine ⟨q, hq, hmin, C, hC, epsilon0, hepsilon0, hepsilon0_one, ?_⟩
  intro a ha remainder hbarrier
  obtain ⟨hthreshold, htendsto⟩ := htail a ha
  have hbound : ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon0 →
      (residualPosteriorMeasure data mu epsilon (remainder epsilon)).toReal ≤
        C * epsilon ^ a := by
    intro epsilon hepsilon hsmall
    letI : IsProbabilityMeasure (residualPosteriorMeasure data mu epsilon) :=
      residualPosteriorMeasure_isProbability data hclean mu hepsilon
    have hmono : residualPosteriorMeasure data mu epsilon (remainder epsilon) ≤
        residualPosteriorMeasure data mu epsilon
          {z | residualThreshold q a epsilon ≤ ‖data.residual z‖} :=
      measure_mono (fun z hz => hbarrier epsilon hepsilon hsmall z hz)
    exact (ENNReal.toReal_mono (measure_ne_top _ _) hmono).trans
      (hthreshold epsilon hepsilon hsmall)
  refine ⟨hbound, ?_⟩
  have hpow : Tendsto (fun epsilon : ℝ => epsilon ^ a)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.zero_rpow ha.ne'] using
      ((Real.continuousAt_rpow_const (0 : ℝ) a (Or.inr ha.le)).tendsto.mono_left
        nhdsWithin_le_nhds)
  apply squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
    (by simpa using hpow.const_mul C)
  filter_upwards [Ioc_mem_nhdsGT hepsilon0] with epsilon hepsilon
  exact hbound epsilon hepsilon.1 hepsilon.2

end
end VPSP.P2NSRSInternalRemainderGaussianTail

#print axioms VPSP.P2NSRSInternalRemainderGaussianTail.exists_offFibre_remainder_polynomial_tail
