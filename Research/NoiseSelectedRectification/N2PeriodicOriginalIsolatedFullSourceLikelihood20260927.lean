import Research.NoiseSelectedRectification.N2PeriodicOriginalIsolatedSourceLikelihood20260927
import Research.NoiseSelectedRectification.N2PeriodicCanonicalBallProjection20260927
import Research.NoiseSelectedRectification.N2RestrictedSublevelGaussianTail20260926

/-! Full, untruncated literal original isolated-source union: a residual
error bound turns its whole low-residual part into charged root balls. -/

namespace VPSP.N2PeriodicOriginalIsolatedFullSourceLikelihood20260927

open Set MeasureTheory ProbabilityTheory
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.N2PeriodicIsolatedOriginalSourceUniformity20260927
open VPSP.N2PeriodicOriginalIsolatedSourceCharge20260927
open VPSP.N2PeriodicOriginalIsolatedSourceLikelihood20260927
open VPSP.N2PeriodicCanonicalBallProjection20260927
open VPSP.N2PeriodicSelectedCompactCoreSourceTube20260927
open VPSP.N2PeriodicSheetCanonicalIncidenceCharge20260927
open VPSP.N2RestrictedSublevelGaussianTail20260926
open VPSP.P2SublevelEvidencePowerLaw
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924

noncomputable section

/-- The full union of the actual original least-grid isolated-root sources,
with no common truncation radius. -/
def originalIsolatedGridFullSource : Set Plane :=
  ⋃ k : ℤ,
    reciprocalGridCanonicalOwnedCOVCellSource periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inr k)
      (isolatedRootStratumPoint k)

theorem originalIsolatedGridFullSource_subset_canonicalRegion :
    originalIsolatedGridFullSource ⊆
      canonicalPhysicalRegion periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership := by
  intro z hz
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
  exact Set.mem_iUnion.mpr ⟨Sum.inr k,
    Set.mem_iUnion.mpr ⟨isolatedRootStratumPoint k, hk⟩⟩

theorem measurableSet_originalIsolatedGridFullSource :
    MeasurableSet originalIsolatedGridFullSource := by
  apply IsOpen.measurableSet
  unfold originalIsolatedGridFullSource
  exact isOpen_iUnion fun k =>
    reciprocalGridCanonicalOwnedCOVCellSource_isOpen
      periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inr k)
      (isolatedRootStratumPoint k)

/-- The original complete-grid certificate keeps every isolated source in
the half-ball where the uniform residual error bound holds. -/
theorem originalIsolatedGridSource_error_bound
    (k : ℤ) {z : Plane}
    (hk : z ∈ reciprocalGridCanonicalOwnedCOVCellSource periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inr k)
      (isolatedRootStratumPoint k)) :
    dist z (pairToPlane (periodicIsolatedPoint k)) ≤
      3 * ‖periodicNSRSSkeleton.residual z‖ := by
  have hrad := periodic_isolated_canonical_radius_le_half k
    (isolatedRootStratumPoint k)
  have hdist : dist z (pairToPlane (periodicIsolatedPoint k)) < 1 / 2 := by
    exact (Metric.mem_ball.mp (show z ∈ Metric.ball
      (pairToPlane (periodicIsolatedPoint k)) (isolatedOriginalGridRadius k) by
        simpa only [reciprocalGridCanonicalOwnedCOVCellSource,
          localCOVCellSource, isolatedOriginalGridRadius,
          isolatedRootStratumPoint] using hk)).trans_le hrad
  have hnorm : ‖z - pairToPlane (periodicIsolatedPoint k)‖ < 1 / 2 := by
    simpa [dist_eq_norm] using hdist
  have hfirst := abs_planeToPair_fst_le_norm
    (z - pairToPlane (periodicIsolatedPoint k))
  have hsecond := abs_planeToPair_snd_le_norm
    (z - pairToPlane (periodicIsolatedPoint k))
  have ht : |(planeToPair z).1 - (k : ℝ)| ≤ 1 / 2 := by
    have heq : (planeToPair (z - pairToPlane (periodicIsolatedPoint k))).1 =
        (planeToPair z).1 - (k : ℝ) := by
      rw [← planeToPairLinear_apply, map_sub,
        planeToPairLinear_apply, planeToPairLinear_apply,
        planeToPair_pairToPlane]
      rfl
    exact (heq ▸ hfirst).trans hnorm.le
  have hn : |(planeToPair z).2 - 1| ≤ 1 / 2 := by
    have heq : (planeToPair (z - pairToPlane (periodicIsolatedPoint k))).2 =
        (planeToPair z).2 - 1 := by
      rw [← planeToPairLinear_apply, map_sub,
        planeToPairLinear_apply, planeToPairLinear_apply,
        planeToPair_pairToPlane]
      rfl
    exact (heq ▸ hsecond).trans hnorm.le
  have herror := periodic_isolated_halfBall_center_dist_le_three_residual k
    (affineSheetGlobalProductCoordinate z) ht hn
  simpa [affineSheetGlobalProductCoordinate,
    periodicPhysicalNormalTangent, planeToPair_pairToPlane,
    pairToPlane_planeToPair] using herror

theorem originalIsolatedGridFullSource_error_bound
    {z : Plane} (hz : z ∈ originalIsolatedGridFullSource) :
    ∃ k : ℤ, dist z (pairToPlane (periodicIsolatedPoint k)) ≤
      3 * ‖periodicNSRSSkeleton.residual z‖ := by
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
  exact ⟨k, originalIsolatedGridSource_error_bound k hk⟩

/-- Any low-residual point in the *entire* original isolated-source union is
inside an `O(t)` ball around its own root, with no source-radius lower bound. -/
theorem originalIsolatedGridFullSource_sublevel_subset_truncatedTube
    {t : ℝ} (ht : 0 < t) :
    originalIsolatedGridFullSource ∩
      {z | ‖periodicNSRSSkeleton.residual z‖ ≤ t} ⊆
      originalIsolatedGridTruncatedTube (4 * t) := by
  intro z hz
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz.1
  have herror := originalIsolatedGridSource_error_bound k hk
  refine Set.mem_iUnion.mpr ⟨k, ⟨hk, ?_⟩⟩
  apply Metric.mem_ball.mpr
  have hbound : 3 * ‖periodicNSRSSkeleton.residual z‖ ≤ 3 * t := by
    exact mul_le_mul_of_nonneg_left hz.2 (by norm_num)
  have hstrict : 3 * t < 4 * t := by linarith
  exact (herror.trans hbound).trans_lt hstrict

/-- The complete original source union has a rank-two residual-sublevel
prior charge; the previous truncated-ball theorem is now used only after
the original COV half-radius and F-side error bound identify the root. -/
theorem originalIsolatedGridFullSource_sublevel_rankTwo
    {t : ℝ} (ht : 0 < t) (htsmall : t ≤ 1 / 16) :
    periodicStandardGaussianPrior.real
      (originalIsolatedGridFullSource ∩
        {z | ‖periodicNSRSSkeleton.residual z‖ ≤ t}) ≤
      (16 * ((2 * gaussianPDFReal 0 1 0) *
        (2 * gaussianPDFReal 0 1 0 * Real.exp (1 / 32) *
          ∑' i : ℕ, periodicIsolatedGaussianBudget i))) * t ^ 2 := by
  letI : IsProbabilityMeasure periodicStandardGaussianPrior :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  have hr : 0 < 4 * t := by positivity
  have hrsmall : 4 * t ≤ 1 / 4 := by linarith
  calc
    periodicStandardGaussianPrior.real
        (originalIsolatedGridFullSource ∩
          {z | ‖periodicNSRSSkeleton.residual z‖ ≤ t}) ≤
      periodicStandardGaussianPrior.real
        (originalIsolatedGridTruncatedTube (4 * t)) :=
          measureReal_mono
            (originalIsolatedGridFullSource_sublevel_subset_truncatedTube ht)
    _ ≤ ((2 * gaussianPDFReal 0 1 0) *
        (2 * gaussianPDFReal 0 1 0 * Real.exp (1 / 32) *
          ∑' i : ℕ, periodicIsolatedGaussianBudget i)) * (4 * t) ^ 2 :=
          originalIsolatedGridTruncatedTube_gaussian_rankTwo hr hrsmall
    _ = _ := by ring

/-- The genuine Gaussian likelihood over the **full, untruncated** union of
literal original isolated-root least-grid sources is rank two, up to the
standard exponentially suppressed exterior of the residual sublevel. -/
theorem originalIsolatedGridFullSource_likelihood_rankTwo_add_exponential
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ z in originalIsolatedGridFullSource,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
        periodicStandardGaussianPrior) ≤
      powerShellConstant 2 *
        (16 * ((2 * gaussianPDFReal 0 1 0) *
          (2 * gaussianPDFReal 0 1 0 * Real.exp (1 / 32) *
            ∑' i : ℕ, periodicIsolatedGaussianBudget i))) * epsilon ^ 2 +
        Real.exp (-(1 / 16 : ℝ) ^ 2 / (2 * epsilon ^ 2)) := by
  letI : IsProbabilityMeasure periodicStandardGaussianPrior :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  let rho : Plane → ℝ := fun z => ‖periodicNSRSSkeleton.residual z‖
  have hrho : Measurable rho := by
    unfold rho NSRSFibreSkeleton.residual
    exact ((periodicNSRSSkeleton_hasCleanStratumCompatibility.1.continuous.sub
      continuous_const).norm).measurable
  have htail := restricted_gaussianEvidence_le_power_add_exponential
    periodicStandardGaussianPrior rho hrho (fun z => norm_nonneg _)
    originalIsolatedGridFullSource measurableSet_originalIsolatedGridFullSource
    (show 0 < (1 / 8 : ℝ) by norm_num) 2
    (C := 16 * ((2 * gaussianPDFReal 0 1 0) *
      (2 * gaussianPDFReal 0 1 0 * Real.exp (1 / 32) *
        ∑' i : ℕ, periodicIsolatedGaussianBudget i)))
    (by
      intro t ht htsmall
      have hsmall : t ≤ 1 / 16 := by norm_num at htsmall ⊢; exact htsmall
      exact originalIsolatedGridFullSource_sublevel_rankTwo ht hsmall)
    hepsilon
  have hhalf : ((1 / 8 : ℝ) / 2) ^ 2 = (1 / 16 : ℝ) ^ 2 := by norm_num
  simpa only [rho, VPSP.P2SublevelEvidencePowerLaw.gaussianLikelihood,
    residualGaussianLikelihood, hhalf] using htail

/-- A finite-noise pure rank-two bound for the whole literal original
isolated-source union. The constant is explicit; no common source radius or
equivariance of selected strict-IFT neighborhoods is used. -/
theorem originalIsolatedGridFullSource_likelihood_rankTwo
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ z in originalIsolatedGridFullSource,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
        periodicStandardGaussianPrior) ≤
      (powerShellConstant 2 *
        (16 * ((2 * gaussianPDFReal 0 1 0) *
          (2 * gaussianPDFReal 0 1 0 * Real.exp (1 / 32) *
            ∑' i : ℕ, periodicIsolatedGaussianBudget i))) + 512) *
        epsilon ^ 2 := by
  let x : ℝ := (1 / 16 : ℝ) ^ 2 / (2 * epsilon ^ 2)
  have hx : 0 < x := by dsimp [x]; positivity
  have hexp : x ≤ Real.exp x := by
    have h := Real.add_one_le_exp x
    linarith
  have htail : Real.exp (-x) ≤ x⁻¹ := by
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le hx hexp
  have hxinv : x⁻¹ = 512 * epsilon ^ 2 := by
    dsimp [x]
    field_simp [hepsilon.ne']
    ring
  have hmain :=
    originalIsolatedGridFullSource_likelihood_rankTwo_add_exponential hepsilon
  calc
    (∫ z in originalIsolatedGridFullSource,
        residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
          periodicStandardGaussianPrior) ≤
      powerShellConstant 2 *
        (16 * ((2 * gaussianPDFReal 0 1 0) *
          (2 * gaussianPDFReal 0 1 0 * Real.exp (1 / 32) *
            ∑' i : ℕ, periodicIsolatedGaussianBudget i))) * epsilon ^ 2 +
        Real.exp (-x) := by simpa only [x, neg_div] using hmain
    _ ≤ powerShellConstant 2 *
        (16 * ((2 * gaussianPDFReal 0 1 0) *
          (2 * gaussianPDFReal 0 1 0 * Real.exp (1 / 32) *
            ∑' i : ℕ, periodicIsolatedGaussianBudget i))) * epsilon ^ 2 +
        x⁻¹ := add_le_add_right htail _
    _ = _ := by rw [hxinv]; ring

#print axioms originalIsolatedGridSource_error_bound
#print axioms originalIsolatedGridFullSource_sublevel_rankTwo
#print axioms originalIsolatedGridFullSource_likelihood_rankTwo_add_exponential
#print axioms originalIsolatedGridFullSource_likelihood_rankTwo

end
end VPSP.N2PeriodicOriginalIsolatedFullSourceLikelihood20260927
