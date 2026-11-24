import Research.NoiseSelectedRectification.P2NSRSCompactAmbientResidualGap
import Research.NoiseSelectedRectification.P2NSRSInternalRemainderGaussianTail

/-!
# Geometric logarithmic barriers for internal ambient remainders

A fixed residual gap is a checkable geometric sufficient condition for the
noise-dependent barrier used by the internal-remainder Gaussian-tail atom.
The compact specialization derives that fixed gap from a compact ambient set
and a literal open region containing its zero-fibre part.  No statement here
derives either condition from a general NSR-S allocation.
-/

namespace VPSP.P2NSRSInternalRemainderThresholdGeometry

open Filter Topology MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility
open VPSP.P2NSRSResidualContractionRate
open VPSP.P2NSRSInternalRemainderGaussianTail
open VPSP.P2NSRSCompactAmbientResidualGap

noncomputable section

/-- A strictly positive, fixed residual lower bound forces eventual
containment beyond every positive-exponent logarithmic threshold. -/
theorem eventually_threshold_containment_of_pos_residual_lowerBound
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (q : ℕ) {a level : ℝ}
    (ha : 0 < a) (hlevel : 0 < level)
    (remainder : ℝ → Set (NSRSAmbient d))
    (hlower : ∀ epsilon z, z ∈ remainder epsilon → level ≤ ‖data.residual z‖) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∀ z ∈ remainder epsilon,
        residualThreshold q a epsilon ≤ ‖data.residual z‖ := by
  have hthreshold := (tendsto_residualThreshold_zero q ha).eventually
    (Iio_mem_nhds hlevel)
  filter_upwards [hthreshold] with epsilon hepsilon z hz
  exact (le_of_lt hepsilon).trans (hlower epsilon z hz)

/-- The eventual containment above has a concrete positive noise window.
This conversion is kept explicit because the posterior-tail interface is
stated uniformly on such a window. -/
theorem exists_threshold_window_of_pos_residual_lowerBound
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (q : ℕ) {a level : ℝ}
    (ha : 0 < a) (hlevel : 0 < level)
    (remainder : ℝ → Set (NSRSAmbient d))
    (hlower : ∀ epsilon z, z ∈ remainder epsilon → level ≤ ‖data.residual z‖) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon0 →
        ∀ z ∈ remainder epsilon,
          residualThreshold q a epsilon ≤ ‖data.residual z‖ := by
  have hevent := eventually_nhdsWithin_iff.mp
    (eventually_threshold_containment_of_pos_residual_lowerBound
      data q ha hlevel remainder hlower)
  rcases Metric.mem_nhds_iff.mp hevent with ⟨delta, hdelta, hball⟩
  refine ⟨delta / 2, half_pos hdelta, ?_⟩
  intro epsilon hepsilon hsmall
  have hdist : dist epsilon 0 < delta := by
    rw [Real.dist_eq]
    have : epsilon < delta := lt_of_le_of_lt hsmall (half_lt_self hdelta)
    simpa [abs_of_pos hepsilon] using this
  exact hball hdist hepsilon

/-- A geometric fixed residual gap composes with the actual posterior
logarithmic tail.  Its posterior conclusion is eventual because the
threshold itself is a shrinking asymptotic scale. -/
theorem exists_offFibre_remainder_eventually_polynomial_tail_of_pos_residual_lowerBound
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (prior : GaussianPriorCompatibility data mu) (hne : data.zeroFibre.Nonempty)
    (remainder : ℝ → Set (NSRSAmbient d)) {level : ℝ} (hlevel : 0 < level)
    (hlower : ∀ epsilon z, z ∈ remainder epsilon → level ≤ ‖data.residual z‖) :
    ∃ q : ℕ,
      (∃ alpha x, x ∈ data.stratum alpha ∧ data.normalRank x = q) ∧
      (∀ alpha x, x ∈ data.stratum alpha → q ≤ data.normalRank x) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a →
        (∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
          (residualPosteriorMeasure data mu epsilon (remainder epsilon)).toReal ≤
            C * epsilon ^ a) ∧
        Tendsto (fun epsilon : ℝ =>
          (residualPosteriorMeasure data mu epsilon (remainder epsilon)).toReal)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨q, hq, hmin, C, hC, epsilon0, hepsilon0, hepsilon0_one, htail⟩ :=
    exists_minimumRank_actualPosterior_contraction_rate data hclean howner mu prior hne
  refine ⟨q, hq, hmin, C, hC, ?_⟩
  intro a ha
  obtain ⟨epsilon1, hepsilon1, hbarrier⟩ :=
    exists_threshold_window_of_pos_residual_lowerBound data q ha hlevel remainder hlower
  obtain ⟨hthreshold, _⟩ := htail a ha
  have hbound : ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ min epsilon0 epsilon1 →
      (residualPosteriorMeasure data mu epsilon (remainder epsilon)).toReal ≤
        C * epsilon ^ a := by
    intro epsilon hepsilon hsmall
    letI : IsProbabilityMeasure (residualPosteriorMeasure data mu epsilon) :=
      residualPosteriorMeasure_isProbability data hclean mu hepsilon
    have hmono : residualPosteriorMeasure data mu epsilon (remainder epsilon) ≤
        residualPosteriorMeasure data mu epsilon
          {z | residualThreshold q a epsilon ≤ ‖data.residual z‖} :=
      measure_mono (fun z hz =>
        hbarrier epsilon hepsilon (hsmall.trans (min_le_right _ _)) z hz)
    exact (ENNReal.toReal_mono (measure_ne_top _ _) hmono).trans
      (hthreshold epsilon hepsilon (hsmall.trans (min_le_left _ _)))
  constructor
  · filter_upwards [Ioc_mem_nhdsGT (lt_min hepsilon0 hepsilon1)] with epsilon hepsilon
    exact hbound epsilon hepsilon.1 hepsilon.2
  · have hpow : Tendsto (fun epsilon : ℝ => epsilon ^ a)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [Real.zero_rpow ha.ne'] using
        ((Real.continuousAt_rpow_const (0 : ℝ) a (Or.inr ha.le)).tendsto.mono_left
          nhdsWithin_le_nhds)
    apply squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
      (by simpa using hpow.const_mul C)
    filter_upwards [Ioc_mem_nhdsGT (lt_min hepsilon0 hepsilon1)] with epsilon hepsilon
    exact hbound epsilon hepsilon.1 hepsilon.2

/-- Compact residual geometry supplies the fixed gap required by the
preceding posterior theorem.  The only extra condition on the moving
remainder is its literal inclusion in the compact omitted part. -/
theorem exists_offFibre_remainder_eventually_polynomial_tail_of_compact_gap
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (prior : GaussianPriorCompatibility data mu) (hne : data.zeroFibre.Nonempty)
    (C R : Set (NSRSAmbient d)) (hC : IsCompact C)
    (hzero : data.zeroFibre ∩ C ⊆ interior R)
    (remainder : ℝ → Set (NSRSAmbient d))
    (hremainder : ∀ epsilon, remainder epsilon ⊆ C \ interior R) :
    ∃ q : ℕ,
      (∃ alpha x, x ∈ data.stratum alpha ∧ data.normalRank x = q) ∧
      (∀ alpha x, x ∈ data.stratum alpha → q ≤ data.normalRank x) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ a : ℝ, 0 < a →
        (∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
          (residualPosteriorMeasure data mu epsilon (remainder epsilon)).toReal ≤
            K * epsilon ^ a) ∧
        Tendsto (fun epsilon : ℝ =>
          (residualPosteriorMeasure data mu epsilon (remainder epsilon)).toReal)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨level, hlevel, hlower⟩ :=
    exists_pos_residual_lowerBound_on_compact_diff_interior data C R hC hzero
      (hclean.1.continuous.sub continuous_const)
  apply exists_offFibre_remainder_eventually_polynomial_tail_of_pos_residual_lowerBound
    data hclean howner mu prior hne remainder hlevel
  intro epsilon z hz
  exact hlower z (hremainder epsilon hz)

end
end VPSP.P2NSRSInternalRemainderThresholdGeometry

#print axioms VPSP.P2NSRSInternalRemainderThresholdGeometry.eventually_threshold_containment_of_pos_residual_lowerBound
#print axioms VPSP.P2NSRSInternalRemainderThresholdGeometry.exists_threshold_window_of_pos_residual_lowerBound
#print axioms VPSP.P2NSRSInternalRemainderThresholdGeometry.exists_offFibre_remainder_eventually_polynomial_tail_of_pos_residual_lowerBound
#print axioms VPSP.P2NSRSInternalRemainderThresholdGeometry.exists_offFibre_remainder_eventually_polynomial_tail_of_compact_gap
