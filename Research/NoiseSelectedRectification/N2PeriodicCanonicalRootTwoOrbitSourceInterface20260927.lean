import Research.NoiseSelectedRectification.N1PeriodicActualIFTOrbitWitness20260927
import Research.NoiseSelectedRectification.N2PeriodicCanonicalTwoBranchNonescapeCriterion20260927

/-! The minimal two-seed transport interface for the original independently
chosen strict-IFT sources at all integer isolated roots. This theorem keeps
the `Classical.choose` domains literal; it does not replace the allocation. -/

namespace VPSP.N2PeriodicCanonicalRootTwoOrbitSourceInterface20260927

open Set Metric
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.N2PeriodicSelectedStrictIFTSource20260927
open VPSP.N2PeriodicFullCertificateEquivariance20260927
open VPSP.N1PeriodicActualIFTOrbitWitness20260927
open VPSP.N2PeriodicIsolatedOriginalSourceUniformity20260927

noncomputable section

def rootChosenIFTSource (n : ℤ) : Set Plane :=
  Classical.choose (periodicSelectedImplicitData
    (pairToPlane (periodicIsolatedPoint n))).hasStrictFDerivAt.approximates_deriv_on_open_nhds

/-- The only additional source-selection property needed to transport the
two seed neighborhoods into all even and odd literal chosen neighborhoods. -/
def HasTwoSeedChosenIFTSourceOrbitInclusion : Prop :=
  (∀ k : ℤ, periodicPlaneTwoShift k '' rootChosenIFTSource 0 ⊆
      rootChosenIFTSource (2 * k)) ∧
  (∀ k : ℤ, periodicPlaneTwoShift k '' rootChosenIFTSource 1 ⊆
      rootChosenIFTSource (1 + 2 * k))

theorem periodicPlaneTwoShift_root (k n : ℤ) :
    periodicPlaneTwoShift k (pairToPlane (periodicIsolatedPoint n)) =
      pairToPlane (periodicIsolatedPoint (n + 2 * k)) := by
  change pairToPlane _ = pairToPlane _
  congr 1
  ext <;> simp [periodicIsolatedPoint,
    planeToPair_pairToPlane]

/-- The two finite seed sources then give a uniform radius inside every
actual independently chosen root source. This is the missing orbit interface
for original `Classical.choose`, not an assertion that it holds. -/
theorem two_seed_inclusion_gives_uniform_chosen_root_source
    (hsource : HasTwoSeedChosenIFTSourceOrbitInclusion) :
    ∃ r : ℝ, 0 < r ∧ ∀ n : ℤ,
      Metric.ball (pairToPlane (periodicIsolatedPoint n)) r ⊆
        rootChosenIFTSource n := by
  obtain ⟨r0, hr0, hb0⟩ :=
    periodic_chosen_approximating_neighborhood_pointwise_ball
      (pairToPlane (periodicIsolatedPoint 0))
  obtain ⟨r1, hr1, hb1⟩ :=
    periodic_chosen_approximating_neighborhood_pointwise_ball
      (pairToPlane (periodicIsolatedPoint 1))
  refine ⟨min r0 r1, lt_min hr0 hr1, ?_⟩
  intro n
  rcases n.even_or_odd with ⟨k, rfl⟩ | ⟨k, rfl⟩
  ·
    have hball : Metric.ball (pairToPlane (periodicIsolatedPoint 0))
        (min r0 r1) ⊆ rootChosenIFTSource 0 :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans hb0
    have hmove : periodicPlaneTwoShift k ''
        Metric.ball (pairToPlane (periodicIsolatedPoint 0)) (min r0 r1) ⊆
        periodicPlaneTwoShift k '' rootChosenIFTSource 0 :=
      Set.image_mono hball
    rw [periodicPlaneTwoShift_ball, periodicPlaneTwoShift_root] at hmove
    have hEq : k + k = 2 * k := by ring
    rw [hEq]
    have hz0 : (0 : ℤ) + 2 * k = 2 * k := by ring
    rw [hz0] at hmove
    have hsrc := hsource.1 k
    exact hmove.trans hsrc
  ·
    have hball : Metric.ball (pairToPlane (periodicIsolatedPoint 1))
        (min r0 r1) ⊆ rootChosenIFTSource 1 :=
      (Metric.ball_subset_ball (min_le_right _ _)).trans hb1
    have hmove : periodicPlaneTwoShift k ''
        Metric.ball (pairToPlane (periodicIsolatedPoint 1)) (min r0 r1) ⊆
        periodicPlaneTwoShift k '' rootChosenIFTSource 1 :=
      Set.image_mono hball
    rw [periodicPlaneTwoShift_ball, periodicPlaneTwoShift_root] at hmove
    have hsrc := hsource.2 k
    have hz' : 2 * k + 1 = 1 + 2 * k := by ring
    rw [hz']
    exact hmove.trans hsrc

#print axioms periodicPlaneTwoShift_root
#print axioms two_seed_inclusion_gives_uniform_chosen_root_source

end
end VPSP.N2PeriodicCanonicalRootTwoOrbitSourceInterface20260927
