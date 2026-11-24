import Research.NoiseSelectedRectification.N2PeriodicSheetCenteredChartModelSupport20260927
import Research.NoiseSelectedRectification.P1CleanStratumLocalRecognition
import Research.NoiseSelectedRectification.P1ProjectedDerivativeRankChart
import Research.NoiseSelectedRectification.P2NSRSPeriodicCleanCompatibility

namespace VPSP.N2PeriodicActualSheetChartModelIdentification20260927

open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicSheetDerivative
open VPSP.P2NSRSPeriodicNormalGram
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.N2SelectedCellGapGeometry20260926
open VPSP.N2PeriodicCanonicalSelectedSafeWindow20260927
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1CleanStratumLocalRecognition
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1OrthogonalSubmersionProductChart
open VPSP.N2PeriodicSheetCenteredChartModelSupport20260927

noncomputable section

private theorem inner_pairToPlane (a b c d : ℝ) :
    inner ℝ (pairToPlane (a,b)) (pairToPlane (c,d)) = a*c+b*d := by
  change inner ℝ (WithLp.toLp 2 ![a,b]) (WithLp.toLp 2 ![c,d]) = _
  rw [EuclideanSpace.inner_toLp_toLp]
  simp [dotProduct]
  ring

private theorem projected_periodic_residual_eq_frozen_derivative_model
    (s₀ s h : ℝ) :
    let x := pairToPlane (periodicSheetPoint s₀)
    let z := pairToPlane (s,h)
    let A := fderiv ℝ periodicPlaneForward x
    derivativeRangeProjection A (periodicPlaneForward z) =
      derivativeRangeProjection A (A (periodicSheetCenteredChartModel s₀ s h)) := by
  let x := pairToPlane (periodicSheetPoint s₀)
  let z := pairToPlane (s,h)
  let A := fderiv ℝ periodicPlaneForward x
  let a := Real.sin (Real.pi * s₀)
  let u := h * (1 + a * Real.sin (Real.pi * s) - h) / (1 + a^2)
  have hA : A (periodicSheetCenteredChartModel s₀ s h) =
      pairToPlane (a*u,-u) := by
    rw [fderiv_periodicPlaneForward_apply_on_sheet]
    simp [periodicSheetCenteredChartModel, x, A, a, u,
      planeToPair_pairToPlane, smul_eq_mul]
    ring
  have hnormal : inner ℝ (pairToPlane (a,-1))
      (periodicPlaneForward z - A (periodicSheetCenteredChartModel s₀ s h)) = 0 := by
    rw [inner_sub_right]
    have hF := periodicPlaneForward_inner_normal_image s₀ z
    rw [hA, inner_pairToPlane] 
    dsimp [z, a, u] at hF ⊢
    rw [planeToPair_pairToPlane] at hF
    have hG : 0 < 1 + Real.sin (Real.pi*s₀)^2 := by positivity
    rw [hF]
    field_simp
    ring
  have hperp : periodicPlaneForward z -
      A (periodicSheetCenteredChartModel s₀ s h) ∈ A.toLinearMap.rangeᗮ := by
    rw [fderiv_periodicPlaneForward_range_eq_normal_image_on_sheet s₀]
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr hnormal
  have hproj : derivativeRangeProjection A
      (periodicPlaneForward z - A (periodicSheetCenteredChartModel s₀ s h)) = 0 :=
    (Submodule.orthogonalProjectionOnto_eq_zero_iff).mpr hperp
  rw [map_sub, sub_eq_zero] at hproj
  exact hproj

theorem periodic_actual_canonical_sheet_chart_eq_model (s₀ s h : ℝ) :
    localCOVCellChart periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      (pairToPlane (periodicSheetPoint s₀))
      (canonicalTargetToAmbient periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        (pairToPlane (periodicSheetPoint s₀)))
      (pairToPlane (s,h)) = periodicSheetCenteredChartModel s₀ s h := by
  let x : Plane := pairToPlane (periodicSheetPoint s₀)
  let z : Plane := pairToPlane (s,h)
  let f := periodicPlaneForward
  let hf : ContDiff ℝ 1 f := contDiff_periodicPlaneForward.of_le (by norm_num)
  let D := rankSelectedOrthogonalProductDerivativeEquiv f hf x
  have hD : D (periodicSheetCenteredChartModel s₀ s h) =
      rankSelectedOrthogonalProductChart f hf x z := by
    apply Prod.ext
    · change fderiv ℝ (derivativeRangeResidual f x) x
        (periodicSheetCenteredChartModel s₀ s h) =
          derivativeRangeResidual f x z
      rw [fderiv_derivativeRangeResidual f hf x]
      simpa [f, x, z, derivativeRangeResidual] using
        (projected_periodic_residual_eq_frozen_derivative_model s₀ s h).symm
    · let A := fderiv ℝ (derivativeRangeResidual f x) x
      let u := h * (1 + Real.sin (Real.pi * s₀) *
        Real.sin (Real.pi * s) - h) /
        (1 + Real.sin (Real.pi * s₀)^2)
      change orthogonalKernelCoordinate A (periodicSheetCenteredChartModel s₀ s h) =
        orthogonalKernelCoordinate A (z - x)
      have hdiff : periodicSheetCenteredChartModel s₀ s h - (z - x) =
          pairToPlane (0,u-h) := by
        have hzx : z - x = pairToPlane (s-s₀,h) := by
          change pairToPlane (s,h) - pairToPlane (s₀,0) = _
          rw [← pairToPlaneLinear_apply, ← pairToPlaneLinear_apply,
            ← pairToPlaneLinear_apply, ← map_sub]
          congr 1
          ext <;> simp
        rw [hzx]
        change pairToPlane (s-s₀,u) - pairToPlane (s-s₀,h) = _
        rw [← pairToPlaneLinear_apply, ← pairToPlaneLinear_apply,
          ← pairToPlaneLinear_apply, ← map_sub]
        congr 1
        ext <;> simp
      have hker : A.toLinearMap.ker = ℝ ∙ pairToPlane (1,0) := by
        dsimp [A]
        rw [ker_fderiv_derivativeRangeResidual_eq f hf x]
        have hbase := fderiv_periodicPlaneForward_ker_on_sheet s₀
        rw [periodicPlane_basis_zero_eq_pairToPlane] at hbase
        simpa [f, x] using hbase
      have hperp : pairToPlane (0,u-h) ∈ A.toLinearMap.kerᗮ := by
        rw [hker]
        apply (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr
        rw [inner_pairToPlane]
        ring
      have hproj0 : orthogonalKernelCoordinate A
          (periodicSheetCenteredChartModel s₀ s h - (z - x)) = 0 := by
        rw [hdiff]
        exact (Submodule.orthogonalProjectionOnto_eq_zero_iff).mpr hperp
      rw [map_sub, sub_eq_zero] at hproj0
      exact hproj0
  change D.symm (rankSelectedOrthogonalProductChart f hf x z) = _
  exact D.apply_eq_iff_eq_symm_apply.mp hD |>.symm

/-- Every original sheet-centred selected chart image is contained in one
fixed ball in the common image plane. This uses only the original least-grid
radius bound `r ≤ 1`; no safe-window smallness assumption is needed. -/
theorem periodic_originalSelectedSheet_chartImage_subset_ball_four
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (s₀ : ℝ)
    (hcentre : (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 =
        pairToPlane (s₀,0)) :
    selectedCellChartImage periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n ⊆
        Metric.ball (0 : Plane) 4 := by
  intro w hw
  obtain ⟨z, hz, rfl⟩ := hw
  have hsource := nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n hz
  let i := nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  let r := periodicOriginalSelectedRadius hnonescape hne n
  have hball : z ∈ Metric.ball (pairToPlane (s₀,0)) r := by
    change z ∈ Metric.ball (i.2 : Plane) r at hsource
    rw [show (i.2 : Plane) = pairToPlane (s₀,0) from hcentre] at hsource
    exact hsource
  have hr : r ≤ 1 := by
    dsimp [r, periodicOriginalSelectedRadius]
    let k := reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership i.1 i.2
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    simpa [i, k] using (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hk)
  have hcoords : |(planeToPair z).1-s₀| < 1 ∧ |(planeToPair z).2| < 1 := by
    have hdist : dist z (pairToPlane (s₀,0)) < 1 :=
      lt_of_lt_of_le hball hr
    have hcoord := periodic_sheetCentre_ball_coordinates
      (p := planeToPair z) (s₀ := s₀) (r := (1:ℝ))
      (by simpa [pairToPlane_planeToPair] using hdist)
    exact hcoord
  have hbase : (nearLevelCanonicalAllocationBase periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n : Plane) =
        pairToPlane (periodicSheetPoint s₀) := by
    simpa [nearLevelCanonicalAllocationBase, periodicSheetPoint] using hcentre
  have hchart : localCOVCellChart periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      (nearLevelCanonicalAllocationBase periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n : Plane)
      (nearLevelCanonicalAllocationTargetToAmbient periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n) z =
      periodicSheetCenteredChartModel s₀ (planeToPair z).1 (planeToPair z).2 := by
    change localCOVCellChart periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      (i.2 : Plane)
      (canonicalTargetToAmbient periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        (i.2 : Plane)) z = _
    rw [show (i.2 : Plane) = pairToPlane (periodicSheetPoint s₀) from hbase]
    rw [← pairToPlane_planeToPair z]
    exact periodic_actual_canonical_sheet_chart_eq_model s₀ _ _
  rw [Metric.mem_ball, dist_zero_right, hchart]
  exact periodicSheetCenteredChartModel_norm_lt_four s₀ _ _ hcoords.1 hcoords.2

#print axioms periodic_actual_canonical_sheet_chart_eq_model
#print axioms periodic_originalSelectedSheet_chartImage_subset_ball_four

end
end VPSP.N2PeriodicActualSheetChartModelIdentification20260927
