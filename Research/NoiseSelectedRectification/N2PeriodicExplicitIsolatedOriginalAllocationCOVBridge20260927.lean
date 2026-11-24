import Research.NoiseSelectedRectification.N2PeriodicExplicitIsolatedCOV20260927
import Research.NoiseSelectedRectification.N2PeriodicOriginalSelectedIsolatedLabelCharge20260927

/-!
The explicit upper-strip COV chart is applied to the exact original
disjointified isolated-label subunion, with no re-enumeration or substitute
physical allocation.
-/

namespace VPSP.N2PeriodicExplicitIsolatedOriginalAllocationCOVBridge20260927

open Set Metric MeasureTheory
open VPSP.N2PeriodicExplicitIsolatedCOV20260927
open VPSP.N2PeriodicOriginalSelectedIsolatedLabelCharge20260927
open VPSP.N2PeriodicOriginalIsolatedFullSourceLikelihood20260927
open VPSP.N2PeriodicIsolatedOriginalSourceUniformity20260927
open VPSP.N2PeriodicCanonicalBallProjection20260927
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.P1PeriodicMixedCodimensionWitness

noncomputable section

def originalSelectedIsolatedPairSet
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) : Set (ℝ × ℝ) :=
  pairToPlane ⁻¹' originalSelectedIsolatedLabelUnion hnonescape hne

theorem originalSelectedIsolatedPairSet_measurable
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    MeasurableSet (originalSelectedIsolatedPairSet hnonescape hne) :=
  (measurableSet_originalSelectedIsolatedLabelUnion hnonescape hne).preimage
    measurableEmbedding_pairToPlane.measurable

/-- The original least-grid isolated source balls all lie strictly above
`y=1/2`; their radii are individually selected but each is at most `1/2`.
Consequently the entire original isolated-label allocation lies in one
common explicit nonlinear COV strip. -/
theorem originalSelectedIsolatedPairSet_subset_explicit_source
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    originalSelectedIsolatedPairSet hnonescape hne ⊆ isolatedCOVSource := by
  intro z hz
  have hzsource : pairToPlane z ∈ originalIsolatedGridFullSource :=
    originalSelectedIsolatedLabelUnion_subset_fullSource hnonescape hne hz
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hzsource
  have hrad : isolatedOriginalGridRadius k ≤ 1 / 2 :=
    periodic_isolated_canonical_radius_le_half k (isolatedRootStratumPoint k)
  have hball : pairToPlane z ∈ Metric.ball
      (pairToPlane (periodicIsolatedPoint k)) (isolatedOriginalGridRadius k) := by
    simpa only [reciprocalGridCanonicalOwnedCOVCellSource,
      localCOVCellSource, isolatedOriginalGridRadius,
      isolatedRootStratumPoint] using hk
  have hdist : dist (pairToPlane z) (pairToPlane (periodicIsolatedPoint k)) <
      1 / 2 := (Metric.mem_ball.mp hball).trans_le hrad
  have hsub : pairToPlane z - pairToPlane (periodicIsolatedPoint k) =
      pairToPlane (z.1 - (k : ℝ), z.2 - 1) := by
    rw [← pairToPlaneLinear_apply, ← pairToPlaneLinear_apply,
      ← pairToPlaneLinear_apply, ← map_sub]
    congr 1
  have hnorm : ‖pairToPlane (z.1 - (k : ℝ), z.2 - 1)‖ < 1 / 2 := by
    simpa [dist_eq_norm, hsub] using hdist
  have hybound : |z.2 - 1| < 1 / 2 := by
    have hcoord := abs_planeToPair_snd_le_norm
      (pairToPlane (z.1 - (k : ℝ), z.2 - 1))
    have hycoord : |z.2 - 1| ≤ ‖pairToPlane (z.1 - (k : ℝ), z.2 - 1)‖ := by
      simpa only [planeToPair_pairToPlane] using hcoord
    exact hycoord.trans_lt hnorm
  exact ⟨by linarith [(abs_lt.mp hybound).1],
    by linarith [(abs_lt.mp hybound).2]⟩

/-- An exact square COV identity on the entire original disjointified
isolated-label physical subunion, with the scalar Jacobian `2y-1`. -/
theorem originalSelectedIsolatedPairSet_explicitCOV
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (g : ℝ × ℝ → ℝ) :
    ∫ w in isolatedCOVChart '' originalSelectedIsolatedPairSet hnonescape hne,
      g w =
      ∫ z in originalSelectedIsolatedPairSet hnonescape hne,
        (2 * z.2 - 1) * g (isolatedCOVChart z) := by
  exact isolatedCOV_integralOn_image_eq_explicit _
    (originalSelectedIsolatedPairSet_measurable hnonescape hne)
    (originalSelectedIsolatedPairSet_subset_explicit_source hnonescape hne) g

end
end VPSP.N2PeriodicExplicitIsolatedOriginalAllocationCOVBridge20260927

#print axioms VPSP.N2PeriodicExplicitIsolatedOriginalAllocationCOVBridge20260927.originalSelectedIsolatedPairSet_subset_explicit_source
#print axioms VPSP.N2PeriodicExplicitIsolatedOriginalAllocationCOVBridge20260927.originalSelectedIsolatedPairSet_explicitCOV
