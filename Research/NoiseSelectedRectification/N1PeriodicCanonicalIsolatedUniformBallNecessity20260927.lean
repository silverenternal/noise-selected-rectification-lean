import Research.NoiseSelectedRectification.N2PeriodicIsolatedOriginalSourceUniformity20260927
import Research.NoiseSelectedRectification.P2NSRSPeriodicIsolatedCoordinateIsometry
import Research.NoiseSelectedRectification.N1PeriodicCanonicalSheetStripNecessity20260927

/-! A necessary uniform isolated-root *union* radius for nonescape of the
original chosen-source canonical atlas. The radius does not claim that one
selected source contains each ball. -/

namespace VPSP.N1PeriodicCanonicalIsolatedUniformBallNecessity20260927

open Set Metric
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSPeriodicIsolatedGermTransport
open VPSP.P2NSRSPeriodicIsolatedPlaneAffineConjugacy
open VPSP.P2NSRSPeriodicIsolatedCoordinateIsometry
open VPSP.N2PeriodicIsolatedOriginalSourceUniformity20260927
open VPSP.N1PeriodicCanonicalSheetStripNecessity20260927

noncomputable section

/-- The true residual has one common smallness radius around all isolated
roots, using the exact affine output reflection and its Euclidean isometry. -/
theorem isolated_roots_uniform_residual_ball (level : ℝ) (hlevel : 0 < level) :
    ∃ r : ℝ, 0 < r ∧ ∀ (n : ℤ) (x : Plane),
      x ∈ Metric.ball (pairToPlane (periodicIsolatedPoint n)) r →
      ‖periodicNSRSSkeleton.residual x‖ < level := by
  let U : Set Plane := {x | ‖periodicPlaneForward x‖ < level}
  have hopen : IsOpen U := by
    dsimp [U]
    exact isOpen_lt (contDiff_periodicPlaneForward.continuous.norm) continuous_const
  have hroot : pairToPlane (periodicIsolatedPoint 0) ∈ U := by
    change ‖periodicPlaneForward (pairToPlane (periodicIsolatedPoint 0))‖ < level
    have hf : periodicPlaneForward (pairToPlane (periodicIsolatedPoint 0)) = 0 := by
      change pairToPlane (periodicMixedForward (periodicIsolatedPoint 0)) = 0
      rw [periodicMixedForward_isolatedPoint]
      simp [pairToPlane]
    rw [hf, norm_zero]
    exact hlevel
  obtain ⟨r, hr, hball⟩ := (Metric.mem_nhds_iff).mp (hopen.mem_nhds hroot)
  refine ⟨r, hr, ?_⟩
  intro n x hx
  let y := periodicIsolatedPlaneSourceTranslation (-n) x
  have hrootshift : periodicIsolatedPlaneSourceTranslation (-n)
      (pairToPlane (periodicIsolatedPoint n)) =
      pairToPlane (periodicIsolatedPoint 0) := by
    apply planeToPair_injective
    simp [planeToPair_periodicIsolatedPlaneSourceTranslation,
      periodicIsolatedSourceTranslation, periodicIsolatedPoint,
      planeToPair_pairToPlane]
  have hy : y ∈ Metric.ball (pairToPlane (periodicIsolatedPoint 0)) r := by
    change dist y (pairToPlane (periodicIsolatedPoint 0)) < r
    rw [← hrootshift, isolatedPlaneSourceTranslation_dist]
    exact hx
  have hysmall := hball hy
  have hnorm : ‖periodicPlaneForward y‖ = ‖periodicPlaneForward x‖ := by
    rw [show periodicPlaneForward y =
      periodicIsolatedPlaneOutputSign (-n) (periodicPlaneForward x) from
        periodicPlaneForward_sourceOutput_conjugacy (-n) x]
    exact periodicIsolatedPlaneOutputSign_norm (-n) _
  change ‖periodicPlaneForward y‖ < level at hysmall
  have hzero : periodicPlaneTarget = 0 := by
    simp [periodicPlaneTarget, pairToPlane]
  simpa only [NSRSFibreSkeleton.residual, periodicNSRSSkeleton, hzero, sub_zero,
    ← hnorm] using hysmall

/-- Canonical nonescape forces a fixed root-centred ball into the literal
canonical union at every isolated root. It does not force a common radius
inside any particular `Classical.choose` source. -/
theorem canonical_nonescape_forces_uniform_isolated_root_union_balls
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership) :
    ∃ r : ℝ, 0 < r ∧ ∀ n : ℤ,
      Metric.ball (pairToPlane (periodicIsolatedPoint n)) r ⊆
        canonicalPhysicalRegion periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership := by
  obtain ⟨level, hlevel, hcover⟩ := hnonescape
  obtain ⟨r, hr, hsmall⟩ := isolated_roots_uniform_residual_ball level hlevel
  exact ⟨r, hr, fun n x hx => hcover x (hsmall n x hx)⟩

/-- A single radius simultaneously controls the necessary sheet strip
and all isolated-root balls of the original canonical union. -/
theorem canonical_nonescape_forces_uniform_sheet_and_root_neighborhoods
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership) :
    ∃ r : ℝ, 0 < r ∧
      (∀ s y : ℝ, |y| < r →
        pairToPlane (s, y) ∈ canonicalPhysicalRegion periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership) ∧
      (∀ n : ℤ, Metric.ball (pairToPlane (periodicIsolatedPoint n)) r ⊆
        canonicalPhysicalRegion periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership) := by
  obtain ⟨rs, hrs, hsheet⟩ :=
    canonical_nonescape_forces_uniform_sheet_strip hnonescape
  obtain ⟨ri, hri, hroots⟩ :=
    canonical_nonescape_forces_uniform_isolated_root_union_balls hnonescape
  refine ⟨min rs ri, lt_min hrs hri, ?_, ?_⟩
  · intro s y hy
    exact hsheet s y (lt_of_lt_of_le hy (min_le_left _ _))
  · intro n x hx
    exact hroots n (Metric.ball_subset_ball (min_le_right _ _) hx)

/-- Arbitrarily small holes near isolated roots disprove nonescape for the
original canonical region, even if each root belongs to that region. -/
theorem no_canonical_nonescape_of_isolated_root_union_holes
    (hholes : ∀ r : ℝ, 0 < r → ∃ (n : ℤ) (x : Plane),
      x ∈ Metric.ball (pairToPlane (periodicIsolatedPoint n)) r ∧
      x ∉ canonicalPhysicalRegion periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership) :
    ¬ HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership := by
  intro hnonescape
  obtain ⟨r, hr, hball⟩ :=
    canonical_nonescape_forces_uniform_isolated_root_union_balls hnonescape
  obtain ⟨n, x, hx, hout⟩ := hholes r hr
  exact hout (hball n hx)

end
end VPSP.N1PeriodicCanonicalIsolatedUniformBallNecessity20260927

#print axioms VPSP.N1PeriodicCanonicalIsolatedUniformBallNecessity20260927.isolated_roots_uniform_residual_ball
#print axioms VPSP.N1PeriodicCanonicalIsolatedUniformBallNecessity20260927.canonical_nonescape_forces_uniform_isolated_root_union_balls
#print axioms VPSP.N1PeriodicCanonicalIsolatedUniformBallNecessity20260927.canonical_nonescape_forces_uniform_sheet_and_root_neighborhoods
#print axioms VPSP.N1PeriodicCanonicalIsolatedUniformBallNecessity20260927.no_canonical_nonescape_of_isolated_root_union_holes
