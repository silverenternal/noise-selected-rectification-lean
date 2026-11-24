import Research.NoiseSelectedRectification.N2PeriodicFullCertificateEquivariance20260927
import Research.NoiseSelectedRectification.N2PeriodicSelectedStrictIFTSource20260927

/-! Literal least-grid source balls at the periodic isolated roots. -/

namespace VPSP.N2PeriodicIsolatedOriginalSourceUniformity20260927

open Set Metric
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalCellCover
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSLocalCOVCell
open VPSP.N2PeriodicSelectedStrictIFTSource20260927
open VPSP.P2NSRSPeriodicIsolatedPlaneAffineConjugacy
open VPSP.P2NSRSPeriodicIsolatedGermTransport

noncomputable section

/-- The actual stratum-indexed root, rather than a new chart centre. -/
def isolatedRootStratumPoint (n : ℤ) :
    periodicNSRSSkeleton.stratum (Sum.inr n) :=
  ⟨pairToPlane (periodicIsolatedPoint n), by rfl⟩

/-- The radius selected by the original least reciprocal-grid COV certificate
at the isolated root. -/
def isolatedOriginalGridRadius (n : ℤ) : ℝ :=
  1 / ((reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inr n)
    (isolatedRootStratumPoint n) : ℝ) + 1)

theorem isolatedOriginalGridRadius_pos (n : ℤ) :
    0 < isolatedOriginalGridRadius n := by
  unfold isolatedOriginalGridRadius
  positivity

/-- Every literal isolated-root source gives a root-centred ball in the
original canonical union. The radius here is the actual least-grid radius. -/
theorem isolated_original_source_ball_subset_region (n : ℤ) :
    Metric.ball (pairToPlane (periodicIsolatedPoint n))
      (isolatedOriginalGridRadius n) ⊆
      canonicalPhysicalRegion periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership := by
  intro z hz
  refine Set.mem_iUnion.mpr ⟨Sum.inr n,
    Set.mem_iUnion.mpr ⟨isolatedRootStratumPoint n, ?_⟩⟩
  simpa only [reciprocalGridCanonicalOwnedCOVCellSource,
    localCOVCellSource, isolatedRootStratumPoint,
    isolatedOriginalGridRadius] using hz

/-- A uniform bound on the actual least indices supplies one common radius
for all original isolated-root source balls. -/
theorem isolated_original_uniform_ball_of_gridIndex_bound
    (N : ℕ)
    (hbound : ∀ n : ℤ,
      reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inr n)
        (isolatedRootStratumPoint n) ≤ N) :
    ∀ n : ℤ,
      Metric.ball (pairToPlane (periodicIsolatedPoint n))
        (1 / ((N : ℝ) + 1)) ⊆
        canonicalPhysicalRegion periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership := by
  intro n z hz
  have hden :
      (reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inr n)
        (isolatedRootStratumPoint n) : ℝ) + 1 ≤ (N : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_succ (hbound n)
  have hr : 1 / ((N : ℝ) + 1) ≤ isolatedOriginalGridRadius n := by
    unfold isolatedOriginalGridRadius
    exact one_div_le_one_div_of_le (by positivity) hden
  exact isolated_original_source_ball_subset_region n
    (Metric.ball_subset_ball hr hz)

/-- The exact selected-source condition forced by a uniform upper bound on
the original least-grid indices. This is the outstanding condition not
supplied by affine forward-map or inverse-germ conjugacy alone. -/
theorem isolated_uniform_gridIndex_bound_forces_chosen_IFT_source_radius
    (N : ℕ)
    (hbound : ∀ n : ℤ,
      reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inr n)
        (isolatedRootStratumPoint n) ≤ N) :
    ∀ n : ℤ,
      Metric.ball (pairToPlane (periodicIsolatedPoint n))
        (1 / ((N : ℝ) + 1)) ⊆
        Classical.choose (periodicSelectedImplicitData
          (pairToPlane (periodicIsolatedPoint n))).hasStrictFDerivAt.approximates_deriv_on_open_nhds := by
  intro n
  have hcert := reciprocalGridCanonicalOwnedCOVCellIndex_spec
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inr n)
    (isolatedRootStratumPoint n)
  have hsource := hcert.2.2.1
  rw [← periodic_rankSelected_source_eq_chosen_approximating_neighborhood]
  have hden :
      (reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inr n)
        (isolatedRootStratumPoint n) : ℝ) + 1 ≤ (N : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_succ (hbound n)
  have hr : 1 / ((N : ℝ) + 1) ≤ isolatedOriginalGridRadius n := by
    unfold isolatedOriginalGridRadius
    exact one_div_le_one_div_of_le (by positivity) hden
  apply (Metric.ball_subset_ball hr).trans
  change Metric.ball (pairToPlane (periodicIsolatedPoint n))
      (isolatedOriginalGridRadius n) ⊆ _
  simpa only [isolatedOriginalGridRadius,
    isolatedRootStratumPoint, localCOVCellSource,
    periodicNSRSSkeleton] using hsource

/-- Source translation is a Euclidean translation, independently of the
forward/output conjugacy. -/
theorem isolatedPlaneSourceTranslation_eq_add (n : ℤ) (x : Plane) :
    periodicIsolatedPlaneSourceTranslation n x =
      pairToPlane ((n : ℝ), 0) + x := by
  unfold periodicIsolatedPlaneSourceTranslation periodicIsolatedSourceTranslation
  rw [← pairToPlane_planeToPair x]
  rw [← pairToPlaneLinear_apply, ← pairToPlaneLinear_apply,
    ← pairToPlaneLinear_apply, ← map_add]
  congr 1
  ext <;> simp [pairToPlaneLinear_apply, planeToPair_pairToPlane]

theorem isolatedPlaneSourceTranslation_dist (n : ℤ) (x y : Plane) :
    dist (periodicIsolatedPlaneSourceTranslation n x)
      (periodicIsolatedPlaneSourceTranslation n y) = dist x y := by
  rw [isolatedPlaneSourceTranslation_eq_add,
    isolatedPlaneSourceTranslation_eq_add]
  exact dist_add_left _ _ _

/-- A root-zero original source ball globalizes to every isolated root if
the *original canonical union itself* is invariant backward under the
isolated source translations. This names the precise missing union-level
transport, distinct from the already-proved forward-map conjugacy. -/
theorem isolated_original_uniform_ball_of_region_translation_back
    (hback : ∀ (n : ℤ) (x : Plane),
      periodicIsolatedPlaneSourceTranslation (-n) x ∈
        canonicalPhysicalRegion periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership →
      x ∈ canonicalPhysicalRegion periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership) :
    ∀ n : ℤ,
      Metric.ball (pairToPlane (periodicIsolatedPoint n))
        (isolatedOriginalGridRadius 0) ⊆
        canonicalPhysicalRegion periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership := by
  intro n x hx
  apply hback n x
  apply isolated_original_source_ball_subset_region 0
  have hroot : periodicIsolatedPlaneSourceTranslation (-n)
      (pairToPlane (periodicIsolatedPoint n)) =
        pairToPlane (periodicIsolatedPoint 0) := by
    apply planeToPair_injective
    simp [planeToPair_periodicIsolatedPlaneSourceTranslation,
      periodicIsolatedSourceTranslation, periodicIsolatedPoint,
      planeToPair_pairToPlane]
  change dist x (pairToPlane (periodicIsolatedPoint n)) <
    isolatedOriginalGridRadius 0 at hx
  change dist (periodicIsolatedPlaneSourceTranslation (-n) x)
      (pairToPlane (periodicIsolatedPoint 0)) < isolatedOriginalGridRadius 0
  rw [← hroot, isolatedPlaneSourceTranslation_dist]
  exact hx

#print axioms isolated_original_source_ball_subset_region
#print axioms isolated_original_uniform_ball_of_gridIndex_bound
#print axioms isolated_uniform_gridIndex_bound_forces_chosen_IFT_source_radius
#print axioms isolated_original_uniform_ball_of_region_translation_back

end
end VPSP.N2PeriodicIsolatedOriginalSourceUniformity20260927
