import Research.NoiseSelectedRectification.P2NSRSCanonicalSourceRankBound

namespace VPSP.P2NSRSFiniteHeadRankSuppression

open Filter Topology MeasureTheory Set
open scoped BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCanonicalGridCOV VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression VPSP.P2NSRSCanonicalSourceRankBound

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]
  (data : NSRSFibreSkeleton d m ι)
  (hclean : HasCleanStratumCompatibility data)
  (howner : HasLocalStratumOwnership data)
  (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
  (hne : data.zeroFibre.Nonempty)

def headRegion (head : Finset ℕ) : Set (NSRSAmbient d) :=
  ⋃ n ∈ head, nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n

def baseRank (n : ℕ) : ℕ :=
  Module.finrank ℝ (fderiv ℝ data.forward
    (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)).toLinearMap.range

/-- Exact reassembly of actual likelihood on a finite head of the original
disjoint allocation, with integrability obtained from its bounded sources. -/
theorem integral_headRegion_eq_sum {μ : Measure (NSRSAmbient d)}
    (prior : GaussianPriorCompatibility data μ) (head : Finset ℕ) (ε : ℝ) :
    (∫ z in headRegion data hclean howner hnonescape hne head,
      residualGaussianLikelihood data ε z ∂μ) =
      ∑ n ∈ head, ∫ z in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
        residualGaussianLikelihood data ε z ∂μ := by
  have hc := measurableSet_nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne
  have hh : MeasurableSet (headRegion data hclean howner hnonescape hne head) :=
    head.measurableSet_biUnion (fun n _ => hc n)
  rw [prior.setIntegral_residualGaussianLikelihood_eq_gaussianWeighted_volume _ hh]
  change (∫ z in ⋃ n ∈ head, nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
    (prior.normalizingConstant * data.gaussianWeight z) * residualGaussianLikelihood data ε z) = _
  rw [integral_biUnion_finset head (fun n _ => hc n)
    (fun i _ j _ hij => pairwiseDisjoint_nearLevelCanonicalAllocatedCell
      data hclean howner hnonescape hne hij)]
  · apply Finset.sum_congr rfl
    intro n hn
    exact (prior.setIntegral_residualGaussianLikelihood_eq_gaussianWeighted_volume _ (hc n) ε).symm
  · intro n hn
    let alpha := nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n
    let x := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let r : ℝ := 1 / ((reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner alpha x : ℝ) + 1)
    have hsub : nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ⊆
        Metric.ball (x : NSRSAmbient d) r :=
      nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex data hclean howner hnonescape hne n
    exact (prior.integrableOn_gaussianDensity_mul_residualGaussianLikelihood_of_isCompact
      hclean ε _ (isCompact_closedBall (x : NSRSAmbient d) r)).mono_set
      (hsub.trans Metric.ball_subset_closedBall)

/-- A finite actual head has an epsilon-independent rank-q bound whenever
every selected canonical base has derivative rank at least q. -/
theorem exists_headRegion_mass_le_noise_pow {μ : Measure (NSRSAmbient d)}
    (prior : GaussianPriorCompatibility data μ) (head : Finset ℕ) (q : ℕ)
    (hrank : ∀ n ∈ head, q ≤ baseRank data hclean howner hnonescape hne n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∫ z in headRegion data hclean howner hnonescape hne head,
        residualGaussianLikelihood data ε z ∂μ) ≤ K * ε ^ q := by
  classical
  choose K hK hbound using (fun n =>
    exists_canonicalAllocatedCell_mass_le_noise_pow_rank hclean howner hnonescape hne prior n)
  refine ⟨∑ n ∈ head, K n, Finset.sum_nonneg (fun n _ => hK n), ?_⟩
  intro ε hε hε1
  rw [integral_headRegion_eq_sum data hclean howner hnonescape hne prior head ε]
  calc
    (∑ n ∈ head, ∫ z in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
        residualGaussianLikelihood data ε z ∂μ) ≤ ∑ n ∈ head, K n * ε ^ q := by
      apply Finset.sum_le_sum
      intro n hn
      exact (hbound n ε hε).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hε.le hε1 (hrank n hn)) (hK n))
    _ = (∑ n ∈ head, K n) * ε ^ q := by rw [Finset.sum_mul]

/-- A strict rank gap kills the rescaled mass of any fixed finite physical
head. This does not interchange the finite-head and infinite-tail limits. -/
theorem tendsto_headRegion_mass_div_noise_pow_zero {μ : Measure (NSRSAmbient d)}
    (prior : GaussianPriorCompatibility data μ) (head : Finset ℕ) (q : ℕ)
    (hrank : ∀ n ∈ head, q < baseRank data hclean howner hnonescape hne n) :
    Tendsto (fun ε : ℝ =>
      (∫ z in headRegion data hclean howner hnonescape hne head,
        residualGaussianLikelihood data ε z ∂μ) / ε ^ q)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨K, hK, hbound⟩ := exists_headRegion_mass_le_noise_pow
    data hclean howner hnonescape hne prior head (q + 1) (fun n hn => hrank n hn)
  have hlimit : Tendsto (fun ε : ℝ => K * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hid.const_mul K
  apply squeeze_zero' ?_ ?_ hlimit
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact div_nonneg (integral_nonneg (fun z => Real.exp_nonneg _)) (pow_pos hε q).le
  · filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    calc
      (∫ z in headRegion data hclean howner hnonescape hne head,
          residualGaussianLikelihood data ε z ∂μ) / ε ^ q ≤ (K * ε ^ (q + 1)) / ε ^ q :=
        div_le_div_of_nonneg_right (hbound ε hε.1 hε.2) (pow_pos hε.1 q).le
      _ = K * ε := by rw [pow_succ]; field_simp [ne_of_gt hε.1]

end
end VPSP.P2NSRSFiniteHeadRankSuppression

#print axioms VPSP.P2NSRSFiniteHeadRankSuppression.integral_headRegion_eq_sum
#print axioms VPSP.P2NSRSFiniteHeadRankSuppression.exists_headRegion_mass_le_noise_pow
#print axioms VPSP.P2NSRSFiniteHeadRankSuppression.tendsto_headRegion_mass_div_noise_pow_zero
