import Research.NoiseSelectedRectification.P2NSRSFibreSkeleton
import Research.NoiseSelectedRectification.P2ProfilePosteriorMeasure
import Research.NoiseSelectedRectification.P2ProfileRootCountability
import Research.NoiseSelectedRectification.P2ProfileSharedAllocation
import Research.NoiseSelectedRectification.P2ProfileSheetDerivative
import Research.NoiseSelectedRectification.P2NearLevelGapCounterexample
import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionPublicationTheorem
import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionPhysicalAllocation
import Research.NoiseSelectedRectification.P1EscapingTubeComplexity
import Research.NoiseSelectedRectification.P1RadialComplexityDichotomy

/-!
# Field-by-field witness audit for NSR-S

This module is the formal counterpart of `P2_N0_WITNESS_AUDIT.md`.  It tests
the proposed NSR-S fields on actual residuals.  It introduces neither an
atlas, a summable majorant, a posterior measure, nor a limit measure as a
field of the NSR-S skeleton.

The positive theorem is an audit of the existing periodic mixed-codimension
calibration.  The two negative theorems are complementary: one refutes
near-level nonescape despite uniform local regularity, and the other refutes
the replacement of global complexity by branchwise regularity.
-/

namespace VPSP.P2NSRSWitnessAudit

open Filter MeasureTheory Set Topology
open VPSP.P1EscapingTubeComplexity
open VPSP.P1EscapingPosteriorCounterexample
open VPSP.P1EscapingPosteriorModel
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1PeriodicMixedCodimensionPublicationTheorem
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.P1UniformlySeparatedCleanFibreClass
open VPSP.P1UniformlySeparatedCleanFibreClass.UniformlySeparatedSimpleRootProfile
open VPSP.P2NearLevelGapCounterexample
open VPSP.P2ProfileRootCountability
open VPSP.P2ProfileSharedAllocation
open VPSP.P2ProfileSheetDerivative
open VPSP.P2StrictProfileTubeGeometry

noncomputable section

/-- The periodic calibration meets every currently formalized **geometric**
NSR-S field: literal mixed fibre, derivative-derived local normal data,
one strict physical allocation, and a literal near-level cover.  Its genuine
posterior BL limit is included only to keep the positive calibration tied to
the same finite posterior that the eventual theorem must handle.

The root-series clause is intentionally identified as the profile-level
countable tail calibration.  It is not asserted to be the future general
Hausdorff `G_q(F)` theorem. -/
theorem periodic_positive_witness_field_audit :
    (∀ z : ℝ × ℝ,
      periodicMixedForward z = (0, 0) ↔
        z.2 = 0 ∨ ∃ n : ℤ, z = periodicIsolatedPoint n) ∧
    (∀ s : ℝ,
      HasFDerivAt periodicMixedForward (periodicMixedForwardDerivative (s, 0)) (s, 0)) ∧
    (∀ n : ℤ,
      Function.Surjective (periodicMixedForwardDerivative (periodicIsolatedPoint n))) ∧
    (∀ epsilon : ℝ,
      IsProbabilityMeasure
        (VPSP.P1PeriodicMixedCodimensionFullRescaledLaw.periodicPosteriorMeasure epsilon)) ∧
    (Pairwise (Function.onFun Disjoint (periodicTubeCell 0))) ∧
    (∀ z : ℝ × ℝ, periodicMixedEnergy z ≤ (1 / 16 : ℝ) →
      z ∈ ⋃ i : ℕ, periodicTubeCell 0 i) ∧
    (∀ z : ℝ × ℝ, z ∈ periodicTubeCemetery 0 →
      (1 / 16 : ℝ) ≤ periodicMixedEnergy z) ∧
    VPSP.P1StratifiedTaggedPosteriorLaw.BoundedLipschitzConverges
      VPSP.P1PeriodicMixedCodimensionFullRescaledLaw.periodicPosteriorMeasure
      VPSP.P1PeriodicMixedCodimensionAmbientLaw.periodicAmbientLimitMeasure := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    exact periodicMixedForward_eq_zero_iff z
  · intro s
    exact hasFDerivAt_periodicMixedForward (s, 0)
  · intro n
    intro q
    refine ⟨(q.1 / (Real.pi * ((-1 : ℝ) ^ n)), q.2), ?_⟩
    rw [periodicMixedForwardDerivative_at_isolatedPoint]
    apply Prod.ext
    · field_simp [zpow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0), Real.pi_ne_zero]
    · simp
  · intro epsilon
    exact VPSP.P1PeriodicMixedCodimensionFullRescaledLaw.periodicPosteriorMeasure_isProbability epsilon
  · exact periodicTubeCell_pairwise_disjoint 0
  · intro z hz
    exact lowEnergy_mem_periodicAllocatedTubeUnion z hz
  · intro z hz
    exact one_sixteenth_le_periodicEnergy_on_periodicTubeCemetery hz
  · exact VPSP.P1PeriodicMixedCodimensionAmbientLaw.periodicPosteriorMeasure_boundedLipschitzConverges_periodicAmbientLimit

/-- The nonperiodic profile family supplies the countable Gaussian packing
calibration directly from literal separated roots.  No chosen root
enumeration and no stored summable majorant occurs in the profile data. -/
theorem profile_root_tail_is_derived_from_literal_geometry
    (profile : UniformlySeparatedSimpleRootProfile) :
    ∃ separation : ℝ, 0 < separation ∧
      (∀ ⦃r s : ℝ⦄, r ∈ profile.roots → s ∈ profile.roots → r ≠ s →
        separation ≤ |r - s|) ∧
      Summable (fun r : profile.roots => Real.exp (-(r : ℝ) ^ 2 / 4)) := by
  rcases profile.exists_root_separation with ⟨separation, hsep, hrootsep⟩
  refine ⟨separation, hsep, hrootsep, ?_⟩
  exact summable_rootGaussian profile hsep hrootsep

/-- The gap-only residual keeps a literal smooth one-sheet fibre and a
uniformly surjective normal derivative, while no positive residual barrier
exists off the fixed physical strip.  This is the exact N0 reason that
near-level nonescape remains a separate F-side field. -/
theorem near_level_nonescape_is_not_implied_by_uniform_local_regularity :
    (∀ p : ℝ × ℝ,
      gapOnlyForward p = 0 ↔ p ∈ gapOnlyZeroFibre) ∧
    (∀ a : ℝ, Function.Surjective (fderiv ℝ gapOnlyForward (a, 0))) ∧
    ¬ ∃ delta : ℝ, 0 < delta ∧ ∀ p : ℝ × ℝ,
      p ∉ gapOnlyHalfNormalStrip → delta ≤ |gapOnlyForward p| := by
  refine ⟨?_, ?_, no_positive_residual_gap_outside_gapOnlyHalfNormalStrip⟩
  · intro p
    exact gapOnlyForward_eq_zero_iff_mem_gapOnlyZeroFibre p
  · intro a
    exact fderiv_gapOnlyForward_on_zeroFibre_surjective a

/-- Separated smooth branches cannot replace the global complexity field:
every honest fixed-atlas complexity assignment diverges, and the genuine
normalized posterior loses every fixed compact amount of mass on the stated
noise schedule. -/
theorem escaping_complexity_failure_is_real_posterior_failure
    (q : ℕ) (radius remainder overlap : ℕ → ℝ)
    (hradius : ∀ n, 0 < radius n)
    (hremainder : ∀ n, 0 ≤ remainder n)
    (hoverlap : ∀ n, 1 ≤ overlap n) :
    ¬ Summable (escapingDisplayedAtlasComplexityTerm q radius remainder overlap) ∧
      ∀ (K : Set ℝ), IsCompact K → ∀ ⦃eta : ℝ⦄, 0 < eta →
        ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
          escapingPosteriorMass (escapingNoise N) K < eta := by
  exact VPSP.P1RadialComplexityDichotomy.escaping_fixedAtlas_complexity_failure_and_actual_nonTightness
    q radius remainder overlap hradius hremainder hoverlap

end

end VPSP.P2NSRSWitnessAudit

#print axioms VPSP.P2NSRSWitnessAudit.periodic_positive_witness_field_audit
#print axioms VPSP.P2NSRSWitnessAudit.profile_root_tail_is_derived_from_literal_geometry
#print axioms VPSP.P2NSRSWitnessAudit.near_level_nonescape_is_not_implied_by_uniform_local_regularity
#print axioms VPSP.P2NSRSWitnessAudit.escaping_complexity_failure_is_real_posterior_failure
