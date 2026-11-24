import Research.NoiseSelectedRectification.N2PeriodicCanonicalChartDetGerm20260927
import Research.NoiseSelectedRectification.N2PeriodicOriginalSelectedLabelPartition20260927
import Research.NoiseSelectedRectification.N2PeriodicOriginalSelectedAllSheetGqSourceCharge20260927

/-! The original least-grid sheet chart has a positive signed determinant on
its entire source. Near an isolated root its explicit determinant is negative,
uniformly in the sheet centre. This excludes all sheet-labelled selected
cells from one open root neighbourhood, including the lower half. -/

namespace VPSP.N1PeriodicCanonicalIsolatedRootWindowOwnership20260927

open Set
open Topology
open Filter
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSLocalCOVCell
open VPSP.N2PeriodicFrozenProjectionDistortion20260927
open VPSP.N2PeriodicCanonicalChartDetGerm20260927
open VPSP.N2PeriodicOriginalSelectedLabelPartition20260927
open VPSP.N2PeriodicOriginalSelectedIsolatedLabelCharge20260927
open VPSP.N2PeriodicOriginalSelectedAllSheetGqSourceCharge20260927

noncomputable section

/-- A fixed open physical window around every isolated root. -/
def isolatedRootSineHeightWindow : Set Plane :=
  {z | |Real.sin (Real.pi * (planeToPair z).1)| +
    2 * |(planeToPair z).2 - 1| < 1}

theorem frozenNumerator_neg_on_rootWindow
    (s₀ : ℝ) {z : Plane} (hz : z ∈ isolatedRootSineHeightWindow) :
    periodicFrozenNormalProjectionNumerator s₀
      (planeToPair z).1 (planeToPair z).2 < 0 := by
  let a := Real.sin (Real.pi * s₀)
  let b := Real.sin (Real.pi * (planeToPair z).1)
  let h := (planeToPair z).2
  have ha : |a| ≤ 1 := Real.abs_sin_le_one _
  have hab : a * b ≤ |b| := by
    calc
      a * b ≤ |a * b| := le_abs_self _
      _ = |a| * |b| := abs_mul _ _
      _ ≤ 1 * |b| := mul_le_mul_of_nonneg_right ha (abs_nonneg b)
      _ = |b| := one_mul _
  have hh : 1 - h ≤ |h - 1| := by
    have hle := neg_le_abs (h - 1)
    linarith
  change |b| + 2 * |h - 1| < 1 at hz
  dsimp [periodicFrozenNormalProjectionNumerator]
  dsimp [a, b, h] at hab hh hz ⊢
  linarith

theorem originalSelected_sheetLabel_disjoint_rootWindow
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Disjoint (originalSelectedSheetLabelUnion hnonescape hne)
      isolatedRootSineHeightWindow := by
  rw [Set.disjoint_left]
  intro z hzsheet hwindow
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hzsheet
  let i := nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  obtain ⟨s₀, hcentre⟩ := originalSelected_sheetLabel_has_sheetCentre
    hnonescape hne n hn.1
  have hs := nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n hn.2
  have hsource : z ∈ reciprocalGridCanonicalOwnedCOVCellSource
      periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership i.1 i.2 := by
    simpa only [i, canonicalSourceOfIndex, nearLevelCanonicalAllocationIndex]
      using hs
  have hdet := canonical_grid_signed_det_pos periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership i.1 i.2 z hsource
  have hi : (i.2 : Plane) = pairToPlane (periodicSheetPoint s₀) := by
    simpa only [i, periodicSheetPoint] using hcentre
  rw [hi, periodicCanonicalChart_det_at_sheet_germ] at hdet
  have hG : 0 < 1 + Real.sin (Real.pi * s₀) ^ 2 := by positivity
  have hD : 0 < periodicFrozenNormalProjectionNumerator s₀
      (planeToPair z).1 (planeToPair z).2 :=
    by simpa using (lt_div_iff₀ hG).mp hdet
  exact (not_lt_of_ge hD.le) (frozenNumerator_neg_on_rootWindow s₀ hwindow)

theorem nearLevel_rootWindow_isolatedLabel
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {z : Plane}
    (hz : z ∈ residualNearLevelSet periodicNSRSSkeleton
      (Classical.choose hnonescape))
    (hwindow : z ∈ isolatedRootSineHeightWindow) :
    z ∈ originalSelectedIsolatedLabelUnion hnonescape hne := by
  have hregion := residualNearLevelSet_subset_nearLevelCanonicalAllocatedRegion
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne hz
  rw [originalSelected_region_eq_sheet_union_isolated hnonescape hne] at hregion
  rcases hregion with hsheet | hiso
  · exact False.elim ((Set.disjoint_left.mp
      (originalSelected_sheetLabel_disjoint_rootWindow hnonescape hne)) hsheet hwindow)
  · exact hiso

theorem isOpen_isolatedRootSineHeightWindow :
    IsOpen isolatedRootSineHeightWindow := by
  unfold isolatedRootSineHeightWindow
  have hcont : Continuous (fun z : Plane =>
      |Real.sin (Real.pi * (planeToPair z).1)| +
        2 * |(planeToPair z).2 - 1|) := by
    fun_prop
  exact isOpen_lt hcont continuous_const

theorem isolatedRoot_mem_sineHeightWindow (k : ℤ) :
    pairToPlane (periodicIsolatedPoint k) ∈ isolatedRootSineHeightWindow := by
  change |Real.sin (Real.pi * (planeToPair
    (pairToPlane (periodicIsolatedPoint k))).1)| +
    2 * |(planeToPair (pairToPlane (periodicIsolatedPoint k))).2 - 1| < 1
  simp only [planeToPair_pairToPlane, periodicIsolatedPoint]
  rw [mul_comm Real.pi (k : ℝ), Real.sin_int_mul_pi]
  norm_num

theorem isolatedRoot_mem_nearLevel
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership) (k : ℤ) :
    pairToPlane (periodicIsolatedPoint k) ∈
      residualNearLevelSet periodicNSRSSkeleton
        (Classical.choose hnonescape) := by
  change ‖periodicNSRSSkeleton.residual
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

/-- A root-specific ball lies in the original isolated-labelled selected
subunion. Its radius is independent of the noise scale. -/
theorem isolatedRoot_has_originalSelected_isolatedBall
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (k : ℤ) :
    ∃ r : ℝ, 0 < r ∧
      Metric.ball (pairToPlane (periodicIsolatedPoint k)) r ⊆
        originalSelectedIsolatedLabelUnion hnonescape hne := by
  let U := residualNearLevelSet periodicNSRSSkeleton
    (Classical.choose hnonescape) ∩ isolatedRootSineHeightWindow
  have hopen : IsOpen U := by
    apply IsOpen.inter
    · exact isOpen_lt
        ((periodicNSRSSkeleton_hasCleanStratumCompatibility.1.continuous.sub
          continuous_const).norm) continuous_const
    · exact isOpen_isolatedRootSineHeightWindow
  have hroot : pairToPlane (periodicIsolatedPoint k) ∈ U :=
    ⟨isolatedRoot_mem_nearLevel hnonescape k,
      isolatedRoot_mem_sineHeightWindow k⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen _ hroot
  exact ⟨r, hr, fun z hz =>
    nearLevel_rootWindow_isolatedLabel hnonescape hne (hball hz).1 (hball hz).2⟩

/-- The original selected-label indicator is eventually one at each fixed
rescaled normal coordinate of every isolated root. -/
theorem originalSelectedIsolatedLabel_scaledIndicator_eventually_one
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (k : ℤ) (p : ℝ × ℝ) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      pairToPlane (periodicIsolatedTubeCoordinate k
        (epsilon * p.1, epsilon * p.2)) ∈
        originalSelectedIsolatedLabelUnion hnonescape hne := by
  obtain ⟨r, hr, hball⟩ :=
    isolatedRoot_has_originalSelected_isolatedBall hnonescape hne k
  let f : ℝ → Plane := fun epsilon =>
    pairToPlane (periodicIsolatedTubeCoordinate k
      (epsilon * p.1, epsilon * p.2))
  have hf : Continuous f := by
    have hcont : Continuous (fun epsilon : ℝ =>
        pairToPlaneLinear ((k : ℝ) + epsilon * p.1, 1 + epsilon * p.2)) :=
      pairToPlaneLinear.continuous.comp (by fun_prop)
    simpa only [f, periodicIsolatedTubeCoordinate, pairToPlaneLinear_apply,
      Prod.fst, Prod.snd] using hcont
  have hf0 : f 0 = pairToPlane (periodicIsolatedPoint k) := by
    simp [f, periodicIsolatedTubeCoordinate, periodicIsolatedPoint]
  have hevent : ∀ᶠ epsilon : ℝ in 𝓝 (0 : ℝ),
      f epsilon ∈ Metric.ball (pairToPlane (periodicIsolatedPoint k)) r :=
    hf.continuousAt.eventually
      (Metric.isOpen_ball.mem_nhds (hf0 ▸ Metric.mem_ball_self hr))
  exact (hevent.filter_mono inf_le_left).mono (fun epsilon he => hball he)

#print axioms frozenNumerator_neg_on_rootWindow
#print axioms originalSelected_sheetLabel_disjoint_rootWindow
#print axioms nearLevel_rootWindow_isolatedLabel
#print axioms isolatedRoot_has_originalSelected_isolatedBall
#print axioms originalSelectedIsolatedLabel_scaledIndicator_eventually_one

end
end VPSP.N1PeriodicCanonicalIsolatedRootWindowOwnership20260927
