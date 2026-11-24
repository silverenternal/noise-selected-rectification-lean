import Research.NoiseSelectedRectification.P2NSRSInternalRemainderThresholdGeometry
import Research.NoiseSelectedRectification.P2ActualCompactStratumCorePosteriorBound

/-!
# Compact-core and compact-gap posterior composition

A finite local analysis of a compact core and a compact residual gap for its
omitted ambient remainder combine at the level of the literal posterior
measure.  The core posterior control is an explicit premise: finite
zero-fibre rectangle coverage alone does not supply it for an ambient set.
-/

namespace VPSP.P2NSRSCompactCoreGapComposition

open Filter MeasureTheory Set Topology
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility
open VPSP.P2NSRSInternalRemainderThresholdGeometry
open VPSP.P2ActualCompactStratumCorePosteriorBound

noncomputable section

/-- A controlled compact core and an omitted part of a compact ambient
localization have a combined posterior bound.  The compact-gap hypothesis is
used only for the omitted moving ambient remainder; `hcore` is the separate
physical-rectangle/reassembly conclusion required for the core itself. -/
theorem exists_compactCore_union_compactGap_polynomial_control
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (prior : GaussianPriorCompatibility data mu) (hne : data.zeroFibre.Nonempty)
    (core C R : Set (NSRSAmbient d)) (hC : IsCompact C)
    (hzero : data.zeroFibre ∩ C ⊆ interior R)
    (remainder : ℝ → Set (NSRSAmbient d))
    (hremainder : ∀ epsilon, remainder epsilon ⊆ C \ interior R)
    (coreBound : ℝ)
    (hcore : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (residualPosteriorMeasure data mu epsilon core).toReal ≤ coreBound) :
    ∃ q : ℕ,
      (∃ alpha x, x ∈ data.stratum alpha ∧ data.normalRank x = q) ∧
      (∀ alpha x, x ∈ data.stratum alpha → q ≤ data.normalRank x) ∧
      ∃ tailConstant : ℝ, 0 < tailConstant ∧ ∀ a : ℝ, 0 < a →
        (∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
          (residualPosteriorMeasure data mu epsilon (core ∪ remainder epsilon)).toReal ≤
            coreBound + tailConstant * epsilon ^ a) ∧
        Tendsto (fun epsilon : ℝ =>
          (residualPosteriorMeasure data mu epsilon (remainder epsilon)).toReal)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨q, hq, hmin, tailConstant, htailConstant, htail⟩ :=
    exists_offFibre_remainder_eventually_polynomial_tail_of_compact_gap
      data hclean howner mu prior hne C R hC hzero remainder hremainder
  refine ⟨q, hq, hmin, tailConstant, htailConstant, ?_⟩
  intro a ha
  obtain ⟨htailBound, htailZero⟩ := htail a ha
  refine ⟨?_, htailZero⟩
  filter_upwards [hcore, htailBound, Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)]
    with epsilon hcoreE htailE hepsilon
  letI : IsProbabilityMeasure (residualPosteriorMeasure data mu epsilon) :=
    residualPosteriorMeasure_isProbability data hclean mu hepsilon.1
  have hunion : residualPosteriorMeasure data mu epsilon (core ∪ remainder epsilon) ≤
      residualPosteriorMeasure data mu epsilon core +
        residualPosteriorMeasure data mu epsilon (remainder epsilon) :=
    measure_union_le _ _
  have hfiniteCore : (residualPosteriorMeasure data mu epsilon core) ≠ ⊤ :=
    measure_ne_top _ _
  have hfiniteRemainder : (residualPosteriorMeasure data mu epsilon
      (remainder epsilon)) ≠ ⊤ := measure_ne_top _ _
  calc
    (residualPosteriorMeasure data mu epsilon (core ∪ remainder epsilon)).toReal ≤
        (residualPosteriorMeasure data mu epsilon core +
          residualPosteriorMeasure data mu epsilon (remainder epsilon)).toReal :=
      ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfiniteCore, hfiniteRemainder⟩) hunion
    _ = (residualPosteriorMeasure data mu epsilon core).toReal +
          (residualPosteriorMeasure data mu epsilon (remainder epsilon)).toReal :=
      ENNReal.toReal_add hfiniteCore hfiniteRemainder
    _ ≤ coreBound + tailConstant * epsilon ^ a := add_le_add hcoreE htailE

/-- The preceding estimate controls the whole compact ambient localization
when a caller supplies a literal ambient reassembly.  This premise is stronger
than a zero-fibre cover by local rectangles, and records exactly the missing
G1/G2 ambient coverage edge. -/
theorem exists_compactAmbient_polynomial_control_of_core_remainder_cover
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (prior : GaussianPriorCompatibility data mu) (hne : data.zeroFibre.Nonempty)
    (core C R : Set (NSRSAmbient d)) (hC : IsCompact C)
    (hzero : data.zeroFibre ∩ C ⊆ interior R)
    (remainder : ℝ → Set (NSRSAmbient d))
    (hremainder : ∀ epsilon, remainder epsilon ⊆ C \ interior R)
    (hcover : ∀ epsilon, C ⊆ core ∪ remainder epsilon)
    (coreBound : ℝ)
    (hcore : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (residualPosteriorMeasure data mu epsilon core).toReal ≤ coreBound) :
    ∃ q : ℕ,
      (∃ alpha x, x ∈ data.stratum alpha ∧ data.normalRank x = q) ∧
      (∀ alpha x, x ∈ data.stratum alpha → q ≤ data.normalRank x) ∧
      ∃ tailConstant : ℝ, 0 < tailConstant ∧ ∀ a : ℝ, 0 < a →
        ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
          (residualPosteriorMeasure data mu epsilon C).toReal ≤
            coreBound + tailConstant * epsilon ^ a := by
  obtain ⟨q, hq, hmin, tailConstant, htailConstant, htail⟩ :=
    exists_compactCore_union_compactGap_polynomial_control
      data hclean howner mu prior hne core C R hC hzero remainder hremainder coreBound hcore
  refine ⟨q, hq, hmin, tailConstant, htailConstant, ?_⟩
  intro a ha
  obtain ⟨hunion, _⟩ := htail a ha
  filter_upwards [hunion, Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)]
    with epsilon hunionE hepsilon
  letI : IsProbabilityMeasure (residualPosteriorMeasure data mu epsilon) :=
    residualPosteriorMeasure_isProbability data hclean mu hepsilon.1
  exact (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (hcover epsilon))).trans hunionE

/-- A literal compact ambient cover turns the finite physical-charge estimate
on a constant-rank compact stratum core into a posterior estimate for the
whole compact ambient set.  The core estimate is constructed here from the
same-rank full-evidence floor, so callers need not separately assume `hcore`.
The finite charge sum deliberately retains rectangle overlap. -/
theorem exists_finset_actualPhysicalChargeRectangles_eventually_compactAmbient_posterior_le_sum_div_add_tail
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (prior : GaussianPriorCompatibility data mu) (hne : data.zeroFibre.Nonempty)
    (alpha : ι) (K : Set (NSRSAmbient d)) (hKcompact : IsCompact K)
    (hK : K ⊆ data.stratum alpha) (q : ℕ)
    (hrank : ∀ x ∈ K, data.normalRank x = q)
    (hintegrable : ∀ epsilon : ℝ,
      Integrable (residualGaussianLikelihood data epsilon) mu)
    (floorAlpha : ι) (floorPoint : NSRSAmbient d)
    (hfloorPoint : floorPoint ∈ data.stratum floorAlpha)
    (hfloorRank : data.normalRank floorPoint = q)
    (C R : Set (NSRSAmbient d)) (hC : IsCompact C)
    (hzero : data.zeroFibre ∩ C ⊆ interior R)
    (remainder : ℝ → Set (NSRSAmbient d))
    (hremainder : ∀ epsilon, remainder epsilon ⊆ C \ interior R)
    (hcover : ∀ epsilon, C ⊆ K ∪ remainder epsilon) :
    ∃ rect : K → Set (NSRSAmbient d), ∃ t : Finset K, ∃ charge : K → ℝ,
      (∀ y, MeasurableSet (rect y)) ∧
      (∀ y, 0 < charge y) ∧
      K ⊆ ⋃ y ∈ (t : Set K), rect y ∧
      ∃ c : ℝ, 0 < c ∧ ∃ tailConstant : ℝ, 0 < tailConstant ∧
        ∀ a : ℝ, 0 < a →
          ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
            (residualPosteriorMeasure data mu epsilon C).toReal ≤
              (∑ y ∈ t, (2 * Real.pi) ^ ((q : ℝ) / 2) * (2 * charge y)) / c +
                tailConstant * epsilon ^ a := by
  obtain ⟨rect, t, charge, hrectMeas, hcharge, hKcover, c, hc, hcore⟩ :=
    exists_finset_actualPhysicalChargeRectangles_eventually_core_posterior_le_sum_div
      hclean howner prior alpha K hKcompact hK q hrank hintegrable
        floorAlpha floorPoint hfloorPoint hfloorRank
  obtain ⟨_, _, _, tailConstant, htailConstant, hambient⟩ :=
    exists_compactAmbient_polynomial_control_of_core_remainder_cover
      data hclean howner mu prior hne K C R hC hzero remainder hremainder hcover
        ((∑ y ∈ t, (2 * Real.pi) ^ ((q : ℝ) / 2) * (2 * charge y)) / c) hcore
  exact ⟨rect, t, charge, hrectMeas, hcharge, hKcover, c, hc,
    tailConstant, htailConstant, hambient⟩

end
end VPSP.P2NSRSCompactCoreGapComposition

#print axioms VPSP.P2NSRSCompactCoreGapComposition.exists_compactCore_union_compactGap_polynomial_control
#print axioms VPSP.P2NSRSCompactCoreGapComposition.exists_compactAmbient_polynomial_control_of_core_remainder_cover
#print axioms VPSP.P2NSRSCompactCoreGapComposition.exists_finset_actualPhysicalChargeRectangles_eventually_compactAmbient_posterior_le_sum_div_add_tail
