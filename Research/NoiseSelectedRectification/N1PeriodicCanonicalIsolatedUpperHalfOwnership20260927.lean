import Research.NoiseSelectedRectification.N2PeriodicOriginalSelectedIsolatedImageJPositiveCell20260927

/-! The literal near-level allocation assigns every point at or above the
isolated-root height to an isolated label. This includes the roots themselves,
but does not assert a two-sided owner neighbourhood: sheet source balls may
still approach height one from below. -/

namespace VPSP.N1PeriodicCanonicalIsolatedUpperHalfOwnership20260927

open Set
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.N2PeriodicOriginalSelectedIsolatedLabelCharge20260927
open VPSP.N2PeriodicOriginalSelectedIsolatedImageJPositiveCell20260927
open VPSP.N2PeriodicOriginalSelectedAllSheetGqSourceCharge20260927
open VPSP.N2PeriodicCanonicalSelectedSafeWindow20260927
open VPSP.P2NSRSCanonicalGridCOV

noncomputable section

theorem nearLevel_upperClosedHalf_isolatedLabel
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {z : Plane}
    (hz : z ∈ residualNearLevelSet periodicNSRSSkeleton
      (Classical.choose hnonescape))
    (hy : 1 ≤ (planeToPair z).2) :
    z ∈ originalSelectedIsolatedLabelUnion hnonescape hne := by
  have hregion := residualNearLevelSet_subset_nearLevelCanonicalAllocatedRegion
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne hz
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hregion
  let i := nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  cases hlabel : i.1 with
  | inr k =>
      exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨k, ⟨hlabel, hn⟩⟩⟩
  | inl u =>
      have hu : u = () := Subsingleton.elim _ _
      subst u
      obtain ⟨s₀, hcentre⟩ := originalSelected_sheetLabel_has_sheetCentre
        hnonescape hne n hlabel
      have hsrc := nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex
        periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n hn
      have hball : dist z (pairToPlane (s₀, 0)) <
          periodicOriginalSelectedRadius hnonescape hne n := by
        change dist z (i.2 : Plane) <
          1 / ((reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
            periodicNSRSSkeleton_hasCleanStratumCompatibility
            periodicNSRSSkeleton_hasLocalStratumOwnership i.1 i.2 : ℝ) + 1) at hsrc
        simpa only [i, hcentre, periodicOriginalSelectedRadius] using hsrc
      have hcoord := (periodic_sheetCentre_ball_coordinates
        (p := planeToPair z) (by simpa only [pairToPlane_planeToPair] using hball)).2
      have hlt : (planeToPair z).2 < 1 := by
        exact (lt_of_le_of_lt (le_abs_self _) hcoord).trans_le
          (originalSelected_radius_le_one hnonescape hne n)
      exact False.elim ((not_lt_of_ge hy) hlt)

theorem every_isolatedRoot_has_isolatedLabel
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (k : ℤ) :
    pairToPlane (periodicIsolatedPoint k) ∈
      originalSelectedIsolatedLabelUnion hnonescape hne := by
  apply nearLevel_upperClosedHalf_isolatedLabel hnonescape hne
  · change ‖periodicNSRSSkeleton.residual
      (pairToPlane (periodicIsolatedPoint k))‖ < Classical.choose hnonescape
    have hzero : periodicNSRSSkeleton.residual
        (pairToPlane (periodicIsolatedPoint k)) = 0 := by
      change periodicPlaneForward (pairToPlane (periodicIsolatedPoint k)) -
        periodicPlaneTarget = 0
      have hf : periodicPlaneForward (pairToPlane (periodicIsolatedPoint k)) = 0 := by
        change pairToPlane (periodicMixedForward (periodicIsolatedPoint k)) = 0
        rw [periodicMixedForward_isolatedPoint]
        simp [pairToPlane]
      rw [hf]
      simp [periodicPlaneTarget, pairToPlane]
    rw [hzero, norm_zero]
    exact (Classical.choose_spec hnonescape).1
  · simpa only [periodicIsolatedPoint, planeToPair_pairToPlane] using
      (le_refl (1 : ℝ))

#print axioms nearLevel_upperClosedHalf_isolatedLabel
#print axioms every_isolatedRoot_has_isolatedLabel

end
end VPSP.N1PeriodicCanonicalIsolatedUpperHalfOwnership20260927
