import Research.NoiseSelectedRectification.N2AffineDiskIncidenceLocalization20260927
import Research.NoiseSelectedRectification.N2PeriodicFullCanonicalOwnerIncidenceSplit20260927

/-! The canonical periodic parents are genuine Euclidean balls.  This module
isolates the exact source-preserving zero projection on the sheet-centered
parents, before any residual or incidence estimate is used. -/

namespace VPSP.N2PeriodicCanonicalBallProjection20260927

open Set Metric
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicSheetDerivative
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSCountableOwnershipCover
open VPSP.P2NSRSNearLevelFrozenGramInterface VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.N2PeriodicSelectedCompactCoreSourceTube20260927
open VPSP.N2CanonicalSelectedBoundaryOwner20260927
open VPSP.N2PeriodicSheetCanonicalIncidenceCharge20260927
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1RankSelectedProductCoV
open VPSP.P2NSRSCanonicalCellCover
open VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.N2GenericCommonFrameIncidenceCharge20260927

noncomputable section

private theorem pairToPlane_sub_sheet_center (a t c : ℝ) :
    pairToPlane (t, a) - pairToPlane (c, 0) = pairToPlane (t - c, a) := by
  rw [← pairToPlaneLinear_apply, ← pairToPlaneLinear_apply,
    ← pairToPlaneLinear_apply, ← map_sub]
  congr 1
  ext <;> simp

private theorem sheet_projection_dist_le (a t c : ℝ) :
    dist (pairToPlane (t, 0)) (pairToPlane (c, 0)) ≤
      dist (pairToPlane (t, a)) (pairToPlane (c, 0)) := by
  rw [dist_eq_norm, dist_eq_norm, pairToPlane_sub_sheet_center,
    pairToPlane_sub_sheet_center]
  have h0 := norm_sq_pairToPlane (t - c) 0
  have ha := norm_sq_pairToPlane (t - c) a
  nlinarith [sq_nonneg a, norm_nonneg (pairToPlane (t - c, 0)),
    norm_nonneg (pairToPlane (t - c, a))]

/-- The canonical sheet-centered parent ball is stable under vertical
projection to the actual periodic zero sheet. This is a same-index statement. -/
theorem periodic_sheetProjection_mem_rawSource
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ)
    (hcenter : (planeToPair ((nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 :
        NSRSAmbient 2)).2 = 0)
    {p : ℝ × ℝ} (hp : p ∈ periodicSelectedRawSource hnonescape hne n) :
    (0, p.2) ∈ periodicSelectedRawSource hnonescape hne n := by
  let i := nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  have hcenter' : (i.2 : NSRSAmbient 2) =
      pairToPlane ((planeToPair (i.2 : NSRSAmbient 2)).1, 0) := by
    rw [← hcenter, pairToPlane_planeToPair]
  change periodicPhysicalNormalTangent p ∈
    nearLevelCanonicalAllocationSource periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n at hp
  change periodicPhysicalNormalTangent (0, p.2) ∈
    nearLevelCanonicalAllocationSource periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  rw [nearLevelCanonicalAllocationSource_eq_canonicalSourceOfIndex] at hp ⊢
  change periodicPhysicalNormalTangent (0, p.2) ∈
    Metric.ball (i.2 : NSRSAmbient 2) _
  change periodicPhysicalNormalTangent p ∈
    Metric.ball (i.2 : NSRSAmbient 2) _ at hp
  simp only [Metric.mem_ball, periodicPhysicalNormalTangent] at hp ⊢
  rw [hcenter'] at hp ⊢
  exact lt_of_le_of_lt (sheet_projection_dist_le p.1 p.2
    (planeToPair (i.2 : NSRSAmbient 2)).1) hp

/-- Least-index disjointification can change the owner of the projected
point, but only to an earlier index.  Thus it remains in the literal
same-index boundary-owner trace of a sheet-centered canonical parent. -/
theorem periodic_sheetProjection_mem_ownerTrace
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ)
    (hcenter : (planeToPair ((nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 :
        NSRSAmbient 2)).2 = 0)
    {p : ℝ × ℝ}
    (hp : p ∈ disjointifyCover (periodicSelectedRawSource hnonescape hne) n) :
    (0, p.2) ∈ periodicSheetZeroOwnerTrace hnonescape hne n := by
  let q : ℝ × ℝ := (0, p.2)
  have hqsource : q ∈ periodicSelectedRawSource hnonescape hne n :=
    periodic_sheetProjection_mem_rawSource hnonescape hne n hcenter hp.1
  have hqzero : periodicPhysicalNormalTangent q ∈
      periodicNSRSSkeleton.zeroFibre := by
    rw [periodicNSRSSkeleton.zeroFibre_eq_iUnion]
    refine Set.mem_iUnion.mpr ⟨Sum.inl (), ?_⟩
    change (planeToPair (pairToPlane (p.2, 0))).2 = 0
    simp [planeToPair_pairToPlane]
  have hqtrace : periodicPhysicalNormalTangent q ∈
      selectedBoundaryOwnerZeroTrace periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n := by
    by_cases hqcell : q ∈ disjointifyCover (periodicSelectedRawSource hnonescape hne) n
    · have hqphysical : periodicPhysicalNormalTangent q ∈
          nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
            periodicNSRSSkeleton_hasCleanStratumCompatibility
            periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n := by
        rw [← periodic_sheetChart_disjointifiedRawSource_eq_selectedCell
          hnonescape hne n]
        simpa [affineSheetGlobalProductCoordinate, periodicPhysicalNormalTangent,
          planeToPair_pairToPlane] using hqcell
      exact Or.inl (Or.inl ⟨hqphysical, hqzero⟩)
    · obtain ⟨k, hk, hkcell⟩ :=
        exists_earlier_disjointified_owner_of_source_not_cell
          (periodicSelectedRawSource hnonescape hne) n hqsource hqcell
      have hkphysical : periodicPhysicalNormalTangent q ∈
          nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
            periodicNSRSSkeleton_hasCleanStratumCompatibility
            periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne k := by
        rw [← periodic_sheetChart_disjointifiedRawSource_eq_selectedCell
          hnonescape hne k]
        simpa [affineSheetGlobalProductCoordinate, periodicPhysicalNormalTangent,
          planeToPair_pairToPlane] using hkcell
      exact Or.inr (Set.mem_iUnion₂.mpr
        ⟨k, Finset.mem_range.mpr hk, ⟨hkphysical, hqzero⟩⟩)
  exact ⟨hqtrace, rfl⟩

/-- The literal nonlinear periodic residual controls distance to its sheet
throughout the physical sheet tube, uniformly along the noncompact tangent. -/
theorem periodic_sheet_normal_le_two_residual
    (p : ℝ × ℝ) (hsheet : |p.1| ≤ 1 / 2) :
    |p.1| ≤ 2 * ‖periodicNSRSSkeleton.residual
      (periodicPhysicalNormalTangent p)‖ := by
  let a := p.1
  have ha : a ≤ 1 / 2 := (abs_le.mp hsheet).2
  have ha1 : a - 1 ≤ 0 := by dsimp [a] at ha ⊢; linarith
  have hfactor : 1 / 2 ≤ |a - 1| := by
    rw [abs_of_nonpos ha1]
    linarith
  have hprod : |a| / 2 ≤ |a * (a - 1)| := by
    rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left hfactor (abs_nonneg a)]
  have hnorm : |a * (a - 1)| ≤ ‖periodicNSRSSkeleton.residual
      (periodicPhysicalNormalTangent p)‖ := by
    change |a * (a - 1)| ≤ ‖periodicNSRSSkeleton.residual
      (pairToPlane (p.2, p.1))‖
    rw [periodicNSRS_residual_pairToPlane]
    change |a * (a - 1)| ≤ ‖pairToPlane
      (periodicMixedForward (p.2, a))‖
    simpa [periodicMixedForward, planeToPair_pairToPlane, abs_mul] using
      abs_planeToPair_snd_le_norm (pairToPlane
        (periodicMixedForward (p.2, a)))
  linarith

/-- Sheet-centered canonical cells have exact matching-scale incidence
whenever their physical point is in the sheet tube.  The owner may change
to an earlier selected cell, as recorded in the literal owner trace. -/
theorem periodic_sheetCentered_sublevel_mem_ownerThickening
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ)
    (hcenter : (planeToPair ((nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 :
        NSRSAmbient 2)).2 = 0)
    {p : ℝ × ℝ} (hp : p ∈ disjointifyCover
      (periodicSelectedRawSource hnonescape hne) n)
    (hsheet : |p.1| ≤ 1 / 2)
    {t : ℝ} (ht : 0 < t)
    (hres : ‖periodicNSRSSkeleton.residual
      (periodicPhysicalNormalTangent p)‖ ≤ t) :
    p ∈ Metric.thickening (3 * t)
      (periodicSheetZeroOwnerTrace hnonescape hne n) := by
  apply Metric.mem_thickening_iff.mpr
  refine ⟨(0, p.2), periodic_sheetProjection_mem_ownerTrace
    hnonescape hne n hcenter hp, ?_⟩
  have hdist : dist p ((0 : ℝ), p.2) = |p.1| := by
    rw [Prod.dist_eq]
    simp
  rw [hdist]
  have hnormal := periodic_sheet_normal_le_two_residual p hsheet
  linarith

/-- A unit ball centered at any isolated periodic root contains two distinct
points with the same literal forward image.  Therefore a valid injective
full-rank COV source cannot use radius one at such a center. -/
theorem periodic_isolated_unitBall_forward_not_injOn (k : ℤ) :
    ¬ Set.InjOn periodicPlaneForward
      (Metric.ball (pairToPlane (periodicIsolatedPoint k)) 1) := by
  intro hinj
  let x : NSRSAmbient 2 := pairToPlane ((k : ℝ), 1 / 4)
  let y : NSRSAmbient 2 := pairToPlane ((k : ℝ), 3 / 4)
  have hxin : x ∈ Metric.ball (pairToPlane (periodicIsolatedPoint k)) 1 := by
    change dist (pairToPlane ((k : ℝ), 1 / 4))
      (pairToPlane ((k : ℝ), 1)) < 1
    rw [dist_eq_norm]
    have hsub : pairToPlane ((k : ℝ), 1 / 4) - pairToPlane ((k : ℝ), 1) =
        pairToPlane (0, -(3 / 4 : ℝ)) := by
      rw [← pairToPlaneLinear_apply, ← pairToPlaneLinear_apply,
        ← pairToPlaneLinear_apply, ← map_sub]
      congr 1
      ext <;> norm_num
    rw [hsub]
    have hsq := norm_sq_pairToPlane 0 (-(3 / 4 : ℝ))
    have hnonneg := norm_nonneg (pairToPlane (0, -(3 / 4 : ℝ)))
    nlinarith
  have hyin : y ∈ Metric.ball (pairToPlane (periodicIsolatedPoint k)) 1 := by
    change dist (pairToPlane ((k : ℝ), 3 / 4))
      (pairToPlane ((k : ℝ), 1)) < 1
    rw [dist_eq_norm]
    have hsub : pairToPlane ((k : ℝ), 3 / 4) - pairToPlane ((k : ℝ), 1) =
        pairToPlane (0, -(1 / 4 : ℝ)) := by
      rw [← pairToPlaneLinear_apply, ← pairToPlaneLinear_apply,
        ← pairToPlaneLinear_apply, ← map_sub]
      congr 1
      ext <;> norm_num
    rw [hsub]
    have hsq := norm_sq_pairToPlane 0 (-(1 / 4 : ℝ))
    have hnonneg := norm_nonneg (pairToPlane (0, -(1 / 4 : ℝ)))
    nlinarith
  have hsin : Real.sin (Real.pi * (k : ℝ)) = 0 := by
    rw [mul_comm]
    exact Real.sin_int_mul_pi k
  have hforward : periodicPlaneForward x = periodicPlaneForward y := by
    unfold x y periodicPlaneForward
    simp [planeToPair_pairToPlane, periodicMixedForward, hsin]
    norm_num
  have hxy := hinj hxin hyin hforward
  have hpair := congrArg planeToPair hxy
  simp [x, y, planeToPair_pairToPlane] at hpair
  norm_num at hpair

/-- At an isolated full-rank base, equality of the physical forward map
forces equality of the actual ambientized rank-selected chart coordinates.
The second coordinate belongs to the zero tangent kernel. -/
theorem periodic_isolated_chart_eq_of_forward_eq (k : ℤ)
    {z w : NSRSAmbient 2} (hfw : periodicPlaneForward z = periodicPlaneForward w) :
    localCOVCellChart periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      (pairToPlane (periodicIsolatedPoint k))
      (canonicalTargetToAmbient periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        (pairToPlane (periodicIsolatedPoint k))) z =
    localCOVCellChart periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      (pairToPlane (periodicIsolatedPoint k))
      (canonicalTargetToAmbient periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        (pairToPlane (periodicIsolatedPoint k))) w := by
  let x : NSRSAmbient 2 := pairToPlane (periodicIsolatedPoint k)
  let hf : ContDiff ℝ 1 periodicPlaneForward :=
    contDiff_periodicPlaneForward.of_le (by norm_num)
  let A := fderiv ℝ periodicPlaneForward x
  let T := (fderiv ℝ (derivativeRangeResidual periodicPlaneForward x) x).toLinearMap.ker
  have hT : T = ⊥ := by
    dsimp [T]
    rw [ker_fderiv_derivativeRangeResidual_eq periodicPlaneForward hf x]
    exact LinearMap.ker_eq_bot.mpr
      (fderiv_periodicPlaneForward_injective_at_isolatedPoint k)
  letI : Subsingleton T := by
    rw [hT]
    infer_instance
  let e := canonicalTargetToAmbient periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility x
  change e (rankSelectedOrthogonalProductChart periodicPlaneForward hf x z) =
    e (rankSelectedOrthogonalProductChart periodicPlaneForward hf x w)
  congr 1
  apply Prod.ext
  · rw [rankSelectedOrthogonalProductChart_fst,
      rankSelectedOrthogonalProductChart_fst, hfw]
  · exact Subsingleton.elim _ _

/-- A radius-one COV certificate at an isolated periodic root would make
the forward map injective on its unit ball, contradicting the explicit
two-point witness above. Thus the actual least reciprocal-grid index is
positive at every isolated root, uniformly over the integer family. -/
theorem periodic_isolated_canonical_gridIndex_pos
    (k : ℤ) (x : periodicNSRSSkeleton.stratum (Sum.inr k)) :
    0 < reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inr k) x := by
  have hx : (x : NSRSAmbient 2) =
      pairToPlane (periodicIsolatedPoint k) := x.property
  let j := reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inr k) x
  by_contra hpos
  have hj : j = 0 := Nat.eq_zero_of_not_pos hpos
  have hcert := reciprocalGridCanonicalOwnedCOVCellIndex_spec
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inr k) x
  change IsReciprocalGridCanonicalOwnedCOVCell periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility (Sum.inr k) x j at hcert
  rw [hj] at hcert
  have hcert1 : IsCanonicalOwnedCOVCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility (Sum.inr k) x 1 1 := by
    simpa [IsReciprocalGridCanonicalOwnedCOVCell] using hcert
  have hinjChart : Set.InjOn
      (localCOVCellChart periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        (pairToPlane (periodicIsolatedPoint k))
        (canonicalTargetToAmbient periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          (pairToPlane (periodicIsolatedPoint k))))
      (Metric.ball (pairToPlane (periodicIsolatedPoint k)) 1) := by
    have hsourceInj := hcert1.2.2.2.2.1
    rw [hx] at hsourceInj
    simpa [localCOVCellSource] using hsourceInj
  apply periodic_isolated_unitBall_forward_not_injOn k
  intro z hz w hw hfw
  exact hinjChart hz hw (periodic_isolated_chart_eq_of_forward_eq k hfw)

/-- Every actual isolated-centered canonical source ball has radius at most
one half. This removes the only reciprocal-grid radius that could approach
the sheet tangentially at a sublinear rate. -/
theorem periodic_isolated_canonical_radius_le_half
    (k : ℤ) (x : periodicNSRSSkeleton.stratum (Sum.inr k)) :
    1 / ((reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inr k) x : ℝ) + 1) ≤
      (1 / 2 : ℝ) := by
  have hpos := periodic_isolated_canonical_gridIndex_pos k x
  have hden : (2 : ℝ) ≤
      (reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inr k) x : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_succ hpos
  exact one_div_le_one_div_of_le (by norm_num) hden

/-- The dependent canonical source index has exactly the two physical
branches needed for the matching-scale argument. The isolated branch carries
the derived radius bound, not an extra hypothesis. -/
theorem periodic_canonical_index_center_split
    (i : CanonicalSourceIndex periodicNSRSSkeleton) :
    (planeToPair (i.2 : NSRSAmbient 2)).2 = 0 ∨
      ∃ k : ℤ, (i.2 : NSRSAmbient 2) = pairToPlane (periodicIsolatedPoint k) ∧
        1 / ((reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership i.1 i.2 : ℝ) + 1) ≤
          (1 / 2 : ℝ) := by
  rcases i with ⟨alpha, x⟩
  cases alpha with
  | inl u =>
      exact Or.inl x.property
  | inr k =>
      exact Or.inr ⟨k, x.property,
        periodic_isolated_canonical_radius_le_half k x⟩

/-- Uniform error bound on the entire isolated half-ball.  In particular,
the constant does not depend on the integer root or its canonical source
radius. -/
theorem periodic_isolated_halfBall_center_dist_le_three_residual
    (k : ℤ) (p : ℝ × ℝ)
    (htangent : |p.2 - (k : ℝ)| ≤ 1 / 2)
    (hnormal : |p.1 - 1| ≤ 1 / 2) :
    dist (periodicPhysicalNormalTangent p)
      (pairToPlane (periodicIsolatedPoint k)) ≤
      3 * ‖periodicNSRSSkeleton.residual
        (periodicPhysicalNormalTangent p)‖ := by
  let a := p.1
  let u := p.2 - (k : ℝ)
  let d := ‖periodicNSRSSkeleton.residual
    (periodicPhysicalNormalTangent p)‖
  have ha : (1 / 2 : ℝ) ≤ a := by
    have := (abs_le.mp hnormal).1
    dsimp [a]
    linarith
  have hfirst : |a * Real.sin (Real.pi * p.2)| ≤ d := by
    have hcoord := abs_planeToPair_fst_le_norm
      (periodicNSRSSkeleton.residual (periodicPhysicalNormalTangent p))
    change |(planeToPair (periodicNSRSSkeleton.residual
      (periodicPhysicalNormalTangent p))).1| ≤ d at hcoord
    rw [show periodicPhysicalNormalTangent p = pairToPlane (p.2, p.1) by rfl,
      periodicNSRS_residual_pairToPlane] at hcoord
    simpa [periodicMixedForward, planeToPair_pairToPlane, a] using hcoord
  have hsecond : |a * (a - 1)| ≤ d := by
    have hcoord := abs_planeToPair_snd_le_norm
      (periodicNSRSSkeleton.residual (periodicPhysicalNormalTangent p))
    change |(planeToPair (periodicNSRSSkeleton.residual
      (periodicPhysicalNormalTangent p))).2| ≤ d at hcoord
    rw [show periodicPhysicalNormalTangent p = pairToPlane (p.2, p.1) by rfl,
      periodicNSRS_residual_pairToPlane] at hcoord
    simpa [periodicMixedForward, planeToPair_pairToPlane, a] using hcoord
  have hsin : 2 * |u| ≤ |Real.sin (Real.pi * p.2)| := by
    exact two_mul_abs_sub_le_abs_periodic_sine htangent
  have hsinBound : |Real.sin (Real.pi * p.2)| ≤ 2 * d := by
    have hnonneg : 0 ≤ |Real.sin (Real.pi * p.2)| := abs_nonneg _
    have hmul := mul_nonneg (show 0 ≤ a - 1 / 2 by linarith) hnonneg
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ a)] at hfirst
    nlinarith
  have hu : |u| ≤ d := by linarith
  have hv : |a - 1| ≤ 2 * d := by
    have hnonneg : 0 ≤ |a - 1| := abs_nonneg _
    have hmul := mul_nonneg (show 0 ≤ a - 1 / 2 by linarith) hnonneg
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ a)] at hsecond
    nlinarith
  have hdnonneg : 0 ≤ d := norm_nonneg _
  have huSq : u ^ 2 ≤ d ^ 2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ d - |u|)
      (by positivity : 0 ≤ d + |u|), sq_abs u]
  have hvSq : (a - 1) ^ 2 ≤ (2 * d) ^ 2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * d - |a - 1|)
      (by positivity : 0 ≤ 2 * d + |a - 1|), sq_abs (a - 1)]
  have hdistSq : (dist (periodicPhysicalNormalTangent p)
      (pairToPlane (periodicIsolatedPoint k))) ^ 2 = u ^ 2 + (a - 1) ^ 2 := by
    rw [dist_eq_norm]
    have hsub : periodicPhysicalNormalTangent p -
        pairToPlane (periodicIsolatedPoint k) = pairToPlane (u, a - 1) := by
      change pairToPlane (p.2, p.1) -
        pairToPlane ((k : ℝ), 1) = pairToPlane (u, a - 1)
      rw [← pairToPlaneLinear_apply, ← pairToPlaneLinear_apply,
        ← pairToPlaneLinear_apply, ← map_sub]
      congr 1
    rw [hsub, norm_sq_pairToPlane]
  have hdistNonneg : 0 ≤ dist (periodicPhysicalNormalTangent p)
      (pairToPlane (periodicIsolatedPoint k)) := dist_nonneg
  nlinarith

/-- Every canonical source center belongs to its own or an earlier zero
owner in the original selected allocation. This is independent of whether
its stratum is the sheet or an isolated point. -/
theorem periodic_canonical_base_mem_fullOwnerTrace
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    affineSheetGlobalProductCoordinate
      (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 ∈
      VPSP.N2PeriodicFullCanonicalOwnerIncidenceSplit20260927.periodicFullZeroOwnerTrace
        hnonescape hne n := by
  let i := nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  let b : NSRSAmbient 2 := i.2
  have hbsource : b ∈ nearLevelCanonicalAllocationSource periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n := by
    rw [nearLevelCanonicalAllocationSource_eq_canonicalSourceOfIndex]
    exact mem_reciprocalGridCanonicalOwnedCOVCellSource
      periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership i.1 i.2
  have hbzero : b ∈ periodicNSRSSkeleton.zeroFibre := by
    rw [periodicNSRSSkeleton.zeroFibre_eq_iUnion]
    exact Set.mem_iUnion.mpr ⟨i.1, i.2.property⟩
  have hbtrace : b ∈ selectedBoundaryOwnerZeroTrace periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n := by
    by_cases hbcell : b ∈ nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
    · exact Or.inl (Or.inl ⟨hbcell, hbzero⟩)
    · obtain ⟨j, hj, hjcell⟩ :=
        exists_earlier_disjointified_owner_of_source_not_cell
          (nearLevelCanonicalAllocationSource periodicNSRSSkeleton
            periodicNSRSSkeleton_hasCleanStratumCompatibility
            periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne)
          n hbsource hbcell
      exact Or.inr (Set.mem_iUnion₂.mpr
        ⟨j, Finset.mem_range.mpr hj, ⟨hjcell, hbzero⟩⟩)
  change periodicPhysicalNormalTangent (affineSheetGlobalProductCoordinate b) ∈
    selectedBoundaryOwnerZeroTrace periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  rw [periodicPhysicalNormalTangent_sheetChart]
  exact hbtrace

/-- The global normal/tangent product metric is dominated by the actual
Euclidean physical distance to an isolated center. -/
theorem periodic_chart_dist_isolated_le_physical_dist (k : ℤ) (p : ℝ × ℝ) :
    dist p (1, (k : ℝ)) ≤
      dist (periodicPhysicalNormalTangent p)
        (pairToPlane (periodicIsolatedPoint k)) := by
  have hsub : periodicPhysicalNormalTangent p -
      pairToPlane (periodicIsolatedPoint k) =
        pairToPlane (p.2 - (k : ℝ), p.1 - 1) := by
    change pairToPlane (p.2, p.1) - pairToPlane ((k : ℝ), 1) = _
    rw [← pairToPlaneLinear_apply, ← pairToPlaneLinear_apply,
      ← pairToPlaneLinear_apply, ← map_sub]
    congr 1
  simp only [dist_eq_norm]
  rw [hsub]
  have hswap : p - (1, (k : ℝ)) =
      (p.1 - 1, p.2 - (k : ℝ)) := rfl
  rw [hswap]
  simpa [Prod.norm_def, max_comm] using
    prod_norm_le_norm_pairToPlane (p.2 - (k : ℝ), p.1 - 1)

/-- Once an actual isolated-centered source has its proved half-ball bound,
its low-residual selected points localize at matching scale to that same
cell's literal full owner trace. -/
theorem periodic_isolatedCentered_sublevel_mem_fullOwnerThickening
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (k : ℤ)
    (hbase : ((nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 :
        NSRSAmbient 2) = pairToPlane (periodicIsolatedPoint k))
    {p : ℝ × ℝ}
    (hnear : dist (periodicPhysicalNormalTangent p)
      (pairToPlane (periodicIsolatedPoint k)) ≤ 1 / 2)
    {t : ℝ} (ht : 0 < t)
    (hres : ‖periodicNSRSSkeleton.residual
      (periodicPhysicalNormalTangent p)‖ ≤ t) :
    p ∈ Metric.thickening (4 * t)
      (VPSP.N2PeriodicFullCanonicalOwnerIncidenceSplit20260927.periodicFullZeroOwnerTrace
        hnonescape hne n) := by
  have hq := periodic_canonical_base_mem_fullOwnerTrace hnonescape hne n
  rw [hbase] at hq
  have howner : ((1 : ℝ), (k : ℝ)) ∈
      VPSP.N2PeriodicFullCanonicalOwnerIncidenceSplit20260927.periodicFullZeroOwnerTrace
        hnonescape hne n := by
    simpa [affineSheetGlobalProductCoordinate, periodicIsolatedPoint,
      planeToPair_pairToPlane] using hq
  have hprod : dist p (1, (k : ℝ)) ≤ 1 / 2 :=
    (periodic_chart_dist_isolated_le_physical_dist k p).trans hnear
  have hcoords := (max_le_iff.mp (show
      max (dist p.1 (1 : ℝ)) (dist p.2 (k : ℝ)) ≤ 1 / 2 by
        simpa [Prod.dist_eq] using hprod))
  have hnormal : |p.1 - 1| ≤ 1 / 2 := by
    simpa [Real.dist_eq] using hcoords.1
  have htangent : |p.2 - (k : ℝ)| ≤ 1 / 2 := by
    simpa [Real.dist_eq] using hcoords.2
  have herror := periodic_isolated_halfBall_center_dist_le_three_residual
    k p htangent hnormal
  have hchartError := (periodic_chart_dist_isolated_le_physical_dist k p).trans herror
  apply Metric.mem_thickening_iff.mpr
  refine ⟨(1, (k : ℝ)), howner, ?_⟩
  linarith

/-- Every actual canonical selected low-residual point either lies in its
same-index full owner incidence at radius `4t` or lies outside the physical
sheet tube. The latter region has an independently proved `o(epsilon)`
likelihood, so no sheet-source radius bound is required. -/
theorem periodic_selected_sublevel_ownerThickening_or_offSheet
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ)
    {p : ℝ × ℝ}
    (hp : p ∈ disjointifyCover (periodicSelectedRawSource hnonescape hne) n)
    {t : ℝ} (ht : 0 < t)
    (hres : ‖periodicNSRSSkeleton.residual
      (periodicPhysicalNormalTangent p)‖ ≤ t) :
    p ∈ Metric.thickening (4 * t)
      (VPSP.N2PeriodicFullCanonicalOwnerIncidenceSplit20260927.periodicFullZeroOwnerTrace
        hnonescape hne n) ∨ |p.1| > 1 / 2 := by
  let i := nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  rcases periodic_canonical_index_center_split i with hsheetCenter |
    ⟨k, hbase, hradius⟩
  · by_cases hsheet : |p.1| ≤ 1 / 2
    · left
      have hpSheet := periodic_sheetCentered_sublevel_mem_ownerThickening
        hnonescape hne n hsheetCenter hp hsheet ht hres
      obtain ⟨q, hq, hdist⟩ := Metric.mem_thickening_iff.mp hpSheet
      apply Metric.mem_thickening_iff.mpr
      refine ⟨q, hq.1, ?_⟩
      nlinarith
    · exact Or.inr (lt_of_not_ge hsheet)
  · left
    have hpSource : periodicPhysicalNormalTangent p ∈
        nearLevelCanonicalAllocationSource periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n := hp.1
    rw [nearLevelCanonicalAllocationSource_eq_canonicalSourceOfIndex] at hpSource
    have hnear : dist (periodicPhysicalNormalTangent p)
        (pairToPlane (periodicIsolatedPoint k)) ≤ 1 / 2 := by
      have hball : dist (periodicPhysicalNormalTangent p)
          (i.2 : NSRSAmbient 2) <
          1 / ((reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
            periodicNSRSSkeleton_hasCleanStratumCompatibility
            periodicNSRSSkeleton_hasLocalStratumOwnership i.1 i.2 : ℝ) + 1) := by
        simpa [canonicalSourceOfIndex,
          reciprocalGridCanonicalOwnedCOVCellSource,
          localCOVCellSource, Metric.mem_ball] using hpSource
      rw [hbase] at hball
      exact (hball.trans_le hradius).le
    exact periodic_isolatedCentered_sublevel_mem_fullOwnerThickening
      hnonescape hne n k hbase hnear ht hres

/-- The original countable selected tail has matching-scale incidence
localization modulo the literal off-sheet physical region. The incidence is
charged once and retains every original canonical owner index. -/
theorem periodic_selectedTail_sublevel_subset_ownerIncidence_union_offSheet
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (N : ℕ)
    {t : ℝ} (ht : 0 < t) :
    (⋃ n ≥ N, disjointifyCover (periodicSelectedRawSource hnonescape hne) n) ∩
        {p : ℝ × ℝ | ‖periodicNSRSSkeleton.residual
          (periodicPhysicalNormalTangent p)‖ ≤ t} ⊆
      commonFrameIncidenceTube (periodicSelectedRawSource hnonescape hne)
        (VPSP.N2PeriodicFullCanonicalOwnerIncidenceSplit20260927.periodicFullZeroOwnerTrace
          hnonescape hne) N (4 * t) ∪
        {p : ℝ × ℝ | |p.1| > 1 / 2} := by
  intro p hp
  obtain ⟨n, hn, hcell⟩ := Set.mem_iUnion₂.mp hp.1
  rcases periodic_selected_sublevel_ownerThickening_or_offSheet
      hnonescape hne n hcell ht hp.2 with hnear | hoff
  · exact Or.inl (Set.mem_iUnion₂.mpr ⟨n, hn, ⟨hcell, hnear⟩⟩)
  · exact Or.inr hoff

end
end VPSP.N2PeriodicCanonicalBallProjection20260927

#print axioms VPSP.N2PeriodicCanonicalBallProjection20260927.periodic_sheetProjection_mem_rawSource
#print axioms VPSP.N2PeriodicCanonicalBallProjection20260927.periodic_sheetProjection_mem_ownerTrace
#print axioms VPSP.N2PeriodicCanonicalBallProjection20260927.periodic_sheet_normal_le_two_residual
#print axioms VPSP.N2PeriodicCanonicalBallProjection20260927.periodic_sheetCentered_sublevel_mem_ownerThickening
#print axioms VPSP.N2PeriodicCanonicalBallProjection20260927.periodic_isolated_unitBall_forward_not_injOn
#print axioms VPSP.N2PeriodicCanonicalBallProjection20260927.periodic_isolated_chart_eq_of_forward_eq
#print axioms VPSP.N2PeriodicCanonicalBallProjection20260927.periodic_isolated_canonical_gridIndex_pos
#print axioms VPSP.N2PeriodicCanonicalBallProjection20260927.periodic_isolated_canonical_radius_le_half
#print axioms VPSP.N2PeriodicCanonicalBallProjection20260927.periodic_canonical_index_center_split
#print axioms VPSP.N2PeriodicCanonicalBallProjection20260927.periodic_isolated_halfBall_center_dist_le_three_residual
#print axioms VPSP.N2PeriodicCanonicalBallProjection20260927.periodic_canonical_base_mem_fullOwnerTrace
#print axioms VPSP.N2PeriodicCanonicalBallProjection20260927.periodic_chart_dist_isolated_le_physical_dist
#print axioms VPSP.N2PeriodicCanonicalBallProjection20260927.periodic_isolatedCentered_sublevel_mem_fullOwnerThickening
#print axioms VPSP.N2PeriodicCanonicalBallProjection20260927.periodic_selected_sublevel_ownerThickening_or_offSheet
#print axioms VPSP.N2PeriodicCanonicalBallProjection20260927.periodic_selectedTail_sublevel_subset_ownerIncidence_union_offSheet
