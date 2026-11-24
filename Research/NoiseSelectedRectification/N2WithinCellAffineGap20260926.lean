import Research.NoiseSelectedRectification.N2SelectedCellGapGeometry20260926

/-!
# The affine selected-cell coordinate

The canonical rank-selected square chart of a linear residual with zero at
its base is translation by the base. This identity is the relevant mechanism
for the actual within-cell gap, since allocated cells live in physical ambient
coordinates while their chart images are centred at the coordinate origin.
-/

namespace VPSP.N2WithinCellAffineGap20260926

open Set MeasureTheory
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1OrthogonalSubmersionProductChart
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1CleanStratumLocalRecognition
open VPSP.P1RankSelectedInverseTubeDifferential
open VPSP.P1RankSelectedProductCoV
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCanonicalCellCover
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N2SelectedCellGapGeometry20260926

noncomputable section

/-- The physical inverse of the selected ambientized square coordinate.
Its input is a coordinate value, and its output is a physical point. -/
def selectedCellPhysicalInverse
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    NSRSAmbient d → NSRSAmbient d :=
  fun w =>
    (rankSelectedOrthogonalProductChart data.forward
      (hclean.1.of_le (by norm_num))
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)).symm
      ((nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne n).symm w)

/-- The inverse chart recovers every point of the *actual* disjointified
physical cell from its selected coordinate image. -/
theorem selectedCellPhysicalInverse_image_eq_cell
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    selectedCellPhysicalInverse data hclean howner hnonescape hne n ''
      selectedCellChartImage data hclean howner hnonescape hne n =
      nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let chart := rankSelectedOrthogonalProductChart data.forward
    (hclean.1.of_le (by norm_num)) x
  let e := nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne n
  have hsource : nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ⊆
      chart.source := by
    have hcell := nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex
      data hclean howner hnonescape hne n
    have hcert := (reciprocalGridCanonicalOwnedCOVCell_spec data hclean howner
      (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n)
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n)).2.2.1
    exact hcell.trans (by simpa only [chart, x, canonicalSourceOfIndex,
      reciprocalGridCanonicalOwnedCOVCellSource,
      nearLevelCanonicalAllocationIndex, nearLevelCanonicalAllocationLabel,
      nearLevelCanonicalAllocationBase] using hcert)
  ext z
  constructor
  · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
    change chart.symm (e.symm (e (chart y))) ∈ _
    simpa only [e.symm_apply_apply, chart.left_inv (hsource hy)] using hy
  · intro hz
    refine ⟨e (chart z), ⟨z, hz, ?_⟩, ?_⟩
    · rfl
    · change chart.symm (e.symm (e (chart z))) = z
      simpa only [e.symm_apply_apply] using chart.left_inv (hsource hz)

theorem linear_canonical_chart_eq_sub
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E]
    [_hvolume : Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (A : E →L[ℝ] F) (x z : E) (hx : A x = 0) :
    ambientizedRankSelectedProductChart A A.contDiff x
      (rankSelectedOrthogonalProductDerivativeEquiv A A.contDiff x).symm z = z - x := by
  apply (rankSelectedOrthogonalProductDerivativeEquiv A A.contDiff x).injective
  simp only [ambientizedRankSelectedProductChart,
    ContinuousLinearEquiv.apply_symm_apply]
  change rankSelectedOrthogonalProductChart A A.contDiff x z =
    rankSelectedOrthogonalProductDerivative A A.contDiff x (z - x)
  apply Prod.ext
  · rw [rankSelectedOrthogonalProductChart_fst]
    change derivativeRangeProjection (fderiv ℝ A x) (A z) =
      fderiv ℝ (derivativeRangeResidual A x) x (z - x)
    rw [fderiv_derivativeRangeResidual A A.contDiff x]
    simp only [ContinuousLinearMap.comp_apply]
    simp only [A.fderiv, map_sub, hx, sub_zero]
  · rw [rankSelectedOrthogonalProductChart_snd]
    rfl

theorem canonical_chart_eq_sub_of_linear
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E]
    [hvolume : Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (A : E →L[ℝ] F)
    (hlin : f = A) (x z : E) (hx : A x = 0) :
    ambientizedRankSelectedProductChart f hf x
      (rankSelectedOrthogonalProductDerivativeEquiv f hf x).symm z = z - x := by
  subst f
  exact linear_canonical_chart_eq_sub A x z hx

/-- The actual affine F-side selected coordinate translates by its own
canonical stratum base point. -/
theorem affine_selected_chart_eq_sub
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ)
    (z : NSRSAmbient 2) :
    localCOVCellChart affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (nearLevelCanonicalAllocationBase affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n : NSRSAmbient 2)
      (nearLevelCanonicalAllocationTargetToAmbient affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n) z =
      z - (nearLevelCanonicalAllocationBase affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n : NSRSAmbient 2) := by
  let x : NSRSAmbient 2 := nearLevelCanonicalAllocationBase affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  have hx : affineSheetPlaneForwardLinear x = 0 := by
    rw [affineSheetPlaneForwardLinear_apply]
    have hstratum := (nearLevelCanonicalAllocationBase affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).property
    have htarget : affineSheetPlaneForward x = affineSheetPlaneTarget :=
      (affineSheetPlaneForward_eq_target_iff x).2 hstratum
    have hzero : VPSP.P2NSRSPositiveWitnessOwnership.scalarToLine 0 = 0 := by
      ext i
      fin_cases i
      rfl
    simpa [affineSheetPlaneTarget, hzero] using htarget
  change ambientizedRankSelectedProductChart affineSheetPlaneForward
    (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
    x (canonicalTargetToAmbient affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility x) z = z - x
  have hfun : affineSheetPlaneForward = affineSheetPlaneForwardLinear := by
    funext w
    exact (affineSheetPlaneForwardLinear_apply w).symm
  exact canonical_chart_eq_sub_of_linear affineSheetPlaneForward
    (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
    affineSheetPlaneForwardLinear hfun x z hx

/-- Every actual selected affine chart image lies in the unit ball at the
coordinate origin. The radius is the pre-existing reciprocal-grid radius. -/
theorem affine_selected_image_subset_unitBall
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    selectedCellChartImage affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n ⊆
      Metric.ball (0 : NSRSAmbient 2) 1 := by
  let x : NSRSAmbient 2 := nearLevelCanonicalAllocationBase affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  let k : ℕ := reciprocalGridCanonicalOwnedCOVCellIndex affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership
    (nearLevelCanonicalAllocationLabel affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)
    (nearLevelCanonicalAllocationBase affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)
  let r : ℝ := 1 / ((k : ℝ) + 1)
  have hr : r ≤ 1 := by
    dsimp [r]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hden : 0 < (k : ℝ) + 1 := by linarith
    apply (div_le_iff₀ hden).2
    nlinarith
  have hsource : nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n ⊆
      Metric.ball x r := by
    simpa only [x, r, k, canonicalSourceOfIndex,
      reciprocalGridCanonicalOwnedCOVCellSource, localCOVCellSource,
      nearLevelCanonicalAllocationIndex, nearLevelCanonicalAllocationLabel,
      nearLevelCanonicalAllocationBase] using
      (nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex
        affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)
  rintro z ⟨w, hw, rfl⟩
  rw [affine_selected_chart_eq_sub hnonescape hne n w]
  have hwball := hsource hw
  have hnorm : ‖w - x‖ < r := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hwball
  have : ‖w - x‖ < 1 := lt_of_lt_of_le hnorm hr
  simpa only [Metric.mem_ball, dist_zero_right] using this

/-- Some actual disjointified affine allocation cell contains a zero-fibre
point omitted by its own selected chart image. -/
theorem affine_exists_zeroFibre_in_withinCell_gap
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    ∃ n : ℕ, ∃ z : NSRSAmbient 2,
      z ∈ nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n ∧
      z ∉ selectedCellChartImage affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n ∧
      affineSheetNSRSSkeleton.residual z = 0 := by
  have hfar : ∃ z ∈ affineSheetNSRSSkeleton.zeroFibre, 1 ≤ ‖z‖ := by
    by_contra h
    push Not at h
    apply affineSheet_zeroFibre_unbounded
    exact ((isCompact_closedBall (0 : NSRSAmbient 2) 1).isBounded).subset (by
      intro z hz
      have hzlt := h z hz
      simpa only [Metric.mem_closedBall, dist_zero_right] using le_of_lt hzlt)
  obtain ⟨z, hz, hzfar⟩ := hfar
  have hregion := zeroFibre_subset_nearLevelCanonicalAllocatedRegion
    affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne hz
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hregion
  refine ⟨n, z, hn, ?_, hz⟩
  intro himage
  have hball := affine_selected_image_subset_unitBall hnonescape hne n himage
  have hlt : ‖z‖ < 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hball
  linarith

/-- Exact self-coverage fails for at least one actual affine allocated cell. -/
theorem affine_not_all_selected_cells_self_covered
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    ¬ ∀ n : ℕ,
      nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n ⊆
      selectedCellChartImage affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n := by
  intro hall
  obtain ⟨n, z, hzcell, hnot, _⟩ :=
    affine_exists_zeroFibre_in_withinCell_gap hnonescape hne
  exact hnot (hall n hzcell)

/-- A positive residual lower bound cannot hold in every actual affine
within-cell gap. -/
theorem affine_no_uniform_positive_withinCell_gap
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    ¬ ∃ delta : ℝ, 0 < delta ∧ ∀ n (z : NSRSAmbient 2),
      z ∈ nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n →
      z ∉ selectedCellChartImage affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n →
      delta ≤ ‖affineSheetNSRSSkeleton.residual z‖ := by
  rintro ⟨delta, hdelta, hgap⟩
  obtain ⟨n, z, hzcell, hnot, hzero⟩ :=
    affine_exists_zeroFibre_in_withinCell_gap hnonescape hne
  have hbound := hgap n z hzcell hnot
  rw [hzero, norm_zero] at hbound
  linarith

/-- The same exact gap point rules out any uniform positive squared-energy
barrier on the literal within-cell omissions. -/
theorem affine_no_uniform_positive_withinCell_energy_gap
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    ¬ ∃ delta : ℝ, 0 < delta ∧ ∀ n (z : NSRSAmbient 2),
      z ∈ nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n →
      z ∉ selectedCellChartImage affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n →
      delta ≤ ‖affineSheetNSRSSkeleton.residual z‖ ^ 2 := by
  rintro ⟨delta, hdelta, hgap⟩
  obtain ⟨n, z, hzcell, hnot, hzero⟩ :=
    affine_exists_zeroFibre_in_withinCell_gap hnonescape hne
  have hbound := hgap n z hzcell hnot
  rw [hzero, norm_zero] at hbound
  norm_num at hbound
  linarith

end
end VPSP.N2WithinCellAffineGap20260926

#print axioms VPSP.N2WithinCellAffineGap20260926.linear_canonical_chart_eq_sub
#print axioms VPSP.N2WithinCellAffineGap20260926.selectedCellPhysicalInverse_image_eq_cell
#print axioms VPSP.N2WithinCellAffineGap20260926.affine_exists_zeroFibre_in_withinCell_gap
#print axioms VPSP.N2WithinCellAffineGap20260926.affine_not_all_selected_cells_self_covered
#print axioms VPSP.N2WithinCellAffineGap20260926.affine_no_uniform_positive_withinCell_gap
#print axioms VPSP.N2WithinCellAffineGap20260926.affine_no_uniform_positive_withinCell_energy_gap
