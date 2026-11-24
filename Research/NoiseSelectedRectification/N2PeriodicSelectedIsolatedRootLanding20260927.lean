import Research.NoiseSelectedRectification.N2PeriodicSelectedIsolatedAreaFloor20260927
import Research.NoiseSelectedRectification.N2PeriodicOriginalSelectedAllSheetGqSourceCharge20260927
import Research.NoiseSelectedRectification.N2PeriodicCanonicalBallProjection20260927

/-! Root incidence and disjointification for the literal original periodic
selected allocation. A nonempty isolated-labelled owner cannot lose its
isolated root to an earlier distinct canonical source. -/

namespace VPSP.N2PeriodicSelectedIsolatedRootLanding20260927
set_option maxHeartbeats 2000000

open Set Metric
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCanonicalCellCover VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSLocalCOVCell VPSP.P2NSRSCountableOwnershipCover
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.N2PeriodicCanonicalBallProjection20260927
open VPSP.N2PeriodicIsolatedOriginalSourceUniformity20260927
open VPSP.N2PeriodicCanonicalSelectedSafeWindow20260927
open VPSP.N2PeriodicOriginalSelectedAllSheetGqSourceCharge20260927
open VPSP.N2PeriodicOriginalIsolatedGqGaussianTransferObstruction20260927
open VPSP.N2SelectedCellGlobalZeroNormalArea20260926
open VPSP.N2SelectedCellGapGeometry20260926
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSPeriodicIsolatedRankSelectedAlgebra
open VPSP.N2SelectedCellIntrinsicInverseGram20260926

noncomputable section

private theorem pair_fst_diff_le_dist (p q : ℝ × ℝ) :
    |p.1 - q.1| ≤ dist (pairToPlane p) (pairToPlane q) := by
  have hsub : pairToPlane p - pairToPlane q =
      pairToPlane (p.1 - q.1, p.2 - q.2) := by
    rw [← pairToPlaneLinear_apply, ← pairToPlaneLinear_apply,
      ← pairToPlaneLinear_apply, ← map_sub]
    congr 1
  have h := abs_planeToPair_fst_le_norm (pairToPlane (p.1 - q.1, p.2 - q.2))
  simpa [dist_eq_norm, hsub, planeToPair_pairToPlane] using h

/-- A root lies in a canonical periodic source only when that source is the
canonical ball centered at the *same* isolated root. Sheet balls have radius
at most one and miss height one; different isolated balls have radius at most
one half and miss the integer-spaced root. -/
theorem isolatedRoot_mem_canonicalSource_forces_same_index
    (k : ℤ) (i : CanonicalSourceIndex periodicNSRSSkeleton)
    (hi : pairToPlane (periodicIsolatedPoint k) ∈
      canonicalSourceOfIndex periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership i) :
    i = ⟨Sum.inr k, isolatedRootStratumPoint k⟩ := by
  let r : ℝ := 1 / ((reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership i.1 i.2 : ℝ) + 1)
  have hball : dist (pairToPlane (periodicIsolatedPoint k)) (i.2 : Plane) < r := by
    simpa only [canonicalSourceOfIndex, reciprocalGridCanonicalOwnedCOVCellSource,
      localCOVCellSource, Metric.mem_ball, r] using hi
  have hrone : r ≤ 1 := by
    dsimp [r]
    have hden : (1 : ℝ) ≤
        (reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership i.1 i.2 : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    nlinarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hden]
  cases i with
  | mk alpha x =>
    cases alpha with
    | inl u =>
      have hxheight : (planeToPair (x : Plane)).2 = 0 := x.property
      have hx : (x : Plane) = pairToPlane ((planeToPair (x : Plane)).1, 0) := by
        rw [← hxheight, pairToPlane_planeToPair]
      have hball' : dist (pairToPlane (periodicIsolatedPoint k))
          (pairToPlane ((planeToPair (x : Plane)).1, 0)) < r := by
        rw [← hx]
        exact hball
      have hcoord := periodic_sheetCentre_ball_coordinates
        (s₀ := (planeToPair (x : Plane)).1)
        (p := periodicIsolatedPoint k) hball'
      have : (1 : ℝ) < r := by
        simpa [periodicIsolatedPoint] using hcoord.2
      linarith
    | inr j =>
      have hx : (x : Plane) = pairToPlane (periodicIsolatedPoint j) := x.property
      have hdiff : |(k : ℝ) - (j : ℝ)| < 1 := by
        have hf := pair_fst_diff_le_dist (periodicIsolatedPoint k) (periodicIsolatedPoint j)
        simp only [periodicIsolatedPoint] at hf
        rw [hx] at hball
        exact lt_of_le_of_lt hf (hball.trans_le hrone)
      have hdiffI : |k - j| < (1 : ℤ) := by
        have hdiffR : ((|k - j| : ℤ) : ℝ) < 1 := by
          simpa only [Int.cast_sub, Int.cast_abs] using hdiff
        exact_mod_cast hdiffR
      have hkj : k = j := by
        have : k - j = 0 := Int.abs_lt_one_iff.mp hdiffI
        omega
      subst j
      congr 1
      exact Subtype.ext hx

/-- A nonempty disjointified owner with an isolated root label still contains
that root. Earlier sources that could contain it are necessarily the same
canonical source, which would otherwise make the later owner empty. -/
theorem isolatedLabel_nonempty_owner_contains_root
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (k : ℤ)
    (hlabel : nearLevelCanonicalAllocationLabel periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n = Sum.inr k)
    (hcell : (nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).Nonempty) :
    pairToPlane (periodicIsolatedPoint k) ∈
      nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n := by
  let U : ℕ → Set Plane := fun j => nearLevelCanonicalAllocationSource
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne j
  let i := nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  have hcenter : (i.2 : Plane) = pairToPlane (periodicIsolatedPoint k) :=
    originalSelected_isolatedLabel_has_rootCentre hnonescape hne n k hlabel
  have hrootU : pairToPlane (periodicIsolatedPoint k) ∈ U n := by
    rw [show U n = canonicalSourceOfIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership i from
        nearLevelCanonicalAllocationSource_eq_canonicalSourceOfIndex
          periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n]
    rw [← hcenter]
    exact mem_reciprocalGridCanonicalOwnedCOVCellSource
      periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership i.1 i.2
  obtain ⟨z, hz⟩ := hcell
  change z ∈ disjointifyCover U n at hz
  change pairToPlane (periodicIsolatedPoint k) ∈ disjointifyCover U n
  refine ⟨hrootU, ?_⟩
  intro hprior
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hprior
  obtain ⟨hjlt, hrootj⟩ := Set.mem_iUnion.mp hj
  have hjindex := isolatedRoot_mem_canonicalSource_forces_same_index k
    (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne j)
    (by
      rw [← nearLevelCanonicalAllocationSource_eq_canonicalSourceOfIndex]
      exact hrootj)
  have hnindex := isolatedRoot_mem_canonicalSource_forces_same_index k i (by
    rw [← nearLevelCanonicalAllocationSource_eq_canonicalSourceOfIndex]
    exact hrootU)
  have hUeq : U j = U n := by
    change canonicalSourceOfIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership
      (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne j) =
      canonicalSourceOfIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership i
    rw [hjindex, hnindex]
  exact hz.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hjlt, hUeq ▸ hz.1⟩⟩)

/-- Every nonempty original isolated-labelled owner has an inhabited selected
zero section. Since its tangent kernel is zero-dimensional, every tangent
coordinate in its entire curved chart image lands in that same section. -/
theorem isolatedLabel_nonempty_owner_fullImage_tangentLanding
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (k : ℤ)
    (hlabel : nearLevelCanonicalAllocationLabel periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n = Sum.inr k)
    (hcell : (nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).Nonempty) :
    let x : Plane := nearLevelCanonicalAllocationBase periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
    let e := euclideanRankSelectedProductDerivativeEquiv periodicNSRSSkeleton.forward
      (periodicNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)) x
    (selectedZeroNormalSection periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).Nonempty ∧
      ∀ w ∈ selectedCellChartImage periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
        (e w).snd ∈ selectedZeroNormalSection periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n := by
  let x : Plane := nearLevelCanonicalAllocationBase periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  let p0 := euclideanRankSelectedProductCoordinate periodicNSRSSkeleton.forward
    (periodicNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)) x x
  let e := euclideanRankSelectedProductDerivativeEquiv periodicNSRSSkeleton.forward
    (periodicNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)) x
  let T := selectedZeroNormalSection periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  let f := fun t => selectedCellEuclideanInverse periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
    (WithLp.toLp 2 (p0.fst, t))
  have hrootcell := isolatedLabel_nonempty_owner_contains_root
    hnonescape hne n k hlabel hcell
  have hrootzero : pairToPlane (periodicIsolatedPoint k) ∈
      periodicNSRSSkeleton.zeroFibre := by
    rw [periodicNSRSSkeleton.zeroFibre_eq_iUnion]
    exact Set.mem_iUnion.mpr ⟨Sum.inr k, (by rfl)⟩
  have himage : f '' T = nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n ∩
      periodicNSRSSkeleton.zeroFibre := by
    simpa only [f, T, p0, x] using
      (selectedZeroNormalSection_inverse_image_eq_physical_zero_cell
        periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)
  have hT : T.Nonempty := by
    have hrootImage : pairToPlane (periodicIsolatedPoint k) ∈ f '' T := by
      rw [himage]
      exact ⟨hrootcell, hrootzero⟩
    obtain ⟨t, ht, _⟩ := hrootImage
    exact ⟨t, ht⟩
  have hx : x = pairToPlane (periodicIsolatedPoint k) :=
    originalSelected_isolatedLabel_has_rootCentre hnonescape hne n k hlabel
  have hker : (fderiv ℝ (derivativeRangeResidual periodicNSRSSkeleton.forward x) x).toLinearMap.ker = ⊥ := by
    change (fderiv ℝ (derivativeRangeResidual periodicPlaneForward x) x).toLinearMap.ker = ⊥
    rw [hx]
    exact periodicIsolated_fderiv_derivativeRangeResidual_ker_eq_bot k
  letI : Subsingleton (fderiv ℝ
      (derivativeRangeResidual periodicNSRSSkeleton.forward x) x).toLinearMap.ker :=
    Submodule.subsingleton_iff_eq_bot.mpr hker
  refine ⟨hT, ?_⟩
  intro w hw
  obtain ⟨t, ht⟩ := hT
  have heq : (e w).snd = t := Subsingleton.elim _ _
  exact heq ▸ ht

/-- The exact `hbase` product-set premise of the N2 whole-image weighted
majorant, specialized to the same nonempty original isolated owner. -/
theorem isolatedLabel_nonempty_owner_weightedMajorant_hbase
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (k : ℤ)
    (hlabel : nearLevelCanonicalAllocationLabel periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n = Sum.inr k)
    (hcell : (nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).Nonempty) :
    let x : Plane := nearLevelCanonicalAllocationBase periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
    let e := euclideanRankSelectedProductDerivativeEquiv periodicNSRSSkeleton.forward
      (periodicNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)) x
    let L := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)
    L '' selectedCellChartImage periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n ⊆
      Set.univ ×ˢ selectedZeroNormalSection periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n := by
  obtain ⟨_, hlanding⟩ := isolatedLabel_nonempty_owner_fullImage_tangentLanding
    hnonescape hne n k hlabel hcell
  dsimp only
  rintro p ⟨w, hw, rfl⟩
  refine ⟨Set.mem_univ _, ?_⟩
  simpa only [ContinuousLinearEquiv.trans_apply,
    WithLp.prodContinuousLinearEquiv_apply, WithLp.ofLp_snd] using hlanding w hw

/-- The `hbase` premise holds for every literal isolated-labelled allocation
index. Nonempty owners contain their roots; empty duplicate owners have empty
chart image and satisfy the containment vacuously. -/
theorem isolatedLabel_weightedMajorant_hbase
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (k : ℤ)
    (hlabel : nearLevelCanonicalAllocationLabel periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n = Sum.inr k) :
    let x : Plane := nearLevelCanonicalAllocationBase periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
    let e := euclideanRankSelectedProductDerivativeEquiv periodicNSRSSkeleton.forward
      (periodicNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)) x
    let L := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)
    L '' selectedCellChartImage periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n ⊆
      Set.univ ×ˢ selectedZeroNormalSection periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n := by
  by_cases hcell : (nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).Nonempty
  · exact isolatedLabel_nonempty_owner_weightedMajorant_hbase
      hnonescape hne n k hlabel hcell
  · dsimp only
    rintro p ⟨w, hw, _⟩
    obtain ⟨z, hz, _⟩ := hw
    exact False.elim (hcell ⟨z, hz⟩)

end
end VPSP.N2PeriodicSelectedIsolatedRootLanding20260927

#print axioms VPSP.N2PeriodicSelectedIsolatedRootLanding20260927.isolatedRoot_mem_canonicalSource_forces_same_index
#print axioms VPSP.N2PeriodicSelectedIsolatedRootLanding20260927.isolatedLabel_nonempty_owner_contains_root
#print axioms VPSP.N2PeriodicSelectedIsolatedRootLanding20260927.isolatedLabel_nonempty_owner_fullImage_tangentLanding
#print axioms VPSP.N2PeriodicSelectedIsolatedRootLanding20260927.isolatedLabel_nonempty_owner_weightedMajorant_hbase
#print axioms VPSP.N2PeriodicSelectedIsolatedRootLanding20260927.isolatedLabel_weightedMajorant_hbase
