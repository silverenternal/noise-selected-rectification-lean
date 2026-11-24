import Research.NoiseSelectedRectification.N1FixedPivotCanonicalDeterminantIdentification20260925
import Research.NoiseSelectedRectification.P2NSRSPeriodicSheetPivotCramer
import Research.NoiseSelectedRectification.N2PeriodicFrozenProjectionDistortion20260927
import Research.NoiseSelectedRectification.P2NSRSPeriodicCleanCompatibility
import Research.NoiseSelectedRectification.N2PeriodicCanonicalSelectedGqDeterminantInterface20260927

/-! The original canonical square chart at a periodic sheet base. -/

namespace VPSP.N2PeriodicCanonicalChartDetGerm20260927

open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSPeriodicSheetDerivative
open VPSP.P2NSRSPeriodicNormalGram
open VPSP.P2NSRSPeriodicSheetPivotCramer
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2NSRSLocalCOVCell
open VPSP.P1CleanStratumBorelPivotAtlas
open VPSP.P2NSRSPivotNormalScale
open VPSP.N1FixedPivotCanonicalDeterminantContinuity20260925
open VPSP.N1FixedPivotCanonicalDeterminantIdentification20260925
open VPSP.N2PeriodicFrozenProjectionDistortion20260927
open VPSP.N2PeriodicCanonicalSelectedGqDeterminantInterface20260927
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSStratumOwnership
open VPSP.N2SelectedCellPhysicalInverseCOV20260926
open VPSP.N2SelectedCellGapGeometry20260926
open VPSP.N2PeriodicCanonicalSelectedSafeWindow20260927
open VPSP.N2WithinCellAffineGap20260926

noncomputable section

/-- The true canonical square chart is normalized at every periodic sheet
base, regardless of which rank-one Borel pivot is active there. -/
theorem periodicCanonicalChart_det_at_sheet_base (s₀ : ℝ) :
    (localCOVCellDerivative periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      (pairToPlane (periodicSheetPoint s₀))
      (canonicalTargetToAmbient periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        (pairToPlane (periodicSheetPoint s₀)))
      (pairToPlane (periodicSheetPoint s₀))).det = 1 := by
  rw [fderiv_canonical_localCOVCellChart_base]
  change (LinearMap.id : Plane →ₗ[ℝ] Plane).det = 1
  exact LinearMap.det_id

/-- The exact pointwise rank-one reduction of the *actual* canonical chart.
The scalar is the Cramer pairing against the base pivot image. This theorem
does not introduce a projected surrogate chart. -/
theorem periodicCanonicalChart_det_eq_pivot_pairing
    (s₀ : ℝ) (I : Finset (Fin 2))
    (hx : pairToPlane (periodicSheetPoint s₀) ∈
      normalPivotCell periodicPlaneForward I)
    (z : Plane) (i : {j : Fin 2 // j ∈ I}) :
    (localCOVCellDerivative periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      (pairToPlane (periodicSheetPoint s₀))
      (canonicalTargetToAmbient periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        (pairToPlane (periodicSheetPoint s₀))) z).det =
      (‖pivotDerivativeCoordinate periodicPlaneForward I i
        (pairToPlane (periodicSheetPoint s₀))‖ ^ 2)⁻¹ *
        inner ℝ (pivotDerivativeCoordinate periodicPlaneForward I i
          (pairToPlane (periodicSheetPoint s₀)))
          ((fderiv ℝ periodicPlaneForward z)
            (pivotNormalFrame periodicPlaneForward I
              (pairToPlane (periodicSheetPoint s₀)) i)) := by
  let x : normalPivotCell periodicPlaneForward I := ⟨_, hx⟩
  have hcard : Fintype.card {j : Fin 2 // j ∈ I} = 1 :=
    periodicSheet_pivotCard_eq_one s₀ I hx
  obtain ⟨hunique⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hcard
  letI : Unique {j : Fin 2 // j ∈ I} := hunique
  rw [det_canonicalLocalCOVDerivative_eq_fixedPivot
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility I x z]
  rw [Matrix.det_unique]
  change fixedPivotNormalTransitionMatrix periodicPlaneForward I x z default default = _
  simp only [fixedPivotNormalTransitionMatrix, Fintype.sum_unique]
  dsimp only [x, Subtype.coe_mk]
  rw [periodicSheet_pivotGramInverseEntry_eq_inv_norm_sq s₀ I hx default default]
  simp only [Unique.eq_default i]

/-- The actual derivative on a vertical displacement, at a live point. -/
theorem periodic_fderiv_vertical (s h t : ℝ) :
    (fderiv ℝ periodicPlaneForward (pairToPlane (s, h)))
        (pairToPlane (0, t)) =
      pairToPlane (t • (Real.sin (Real.pi * s), 2 * h - 1)) := by
  rw [fderiv_periodicPlaneForward]
  simp only [ContinuousLinearMap.comp_apply, planeToPairLinear_apply,
    pairToPlaneLinear_apply, planeToPair_pairToPlane]
  congr 1
  unfold periodicMixedForwardDerivative
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  ext <;> simp [smul_eq_mul, mul_comm]

private theorem inner_pairToPlane (a b c d : ℝ) :
    inner ℝ (pairToPlane (a, b)) (pairToPlane (c, d)) = a * c + b * d := by
  change inner ℝ (WithLp.toLp 2 ![a, b]) (WithLp.toLp 2 ![c, d]) = _
  rw [EuclideanSpace.inner_toLp_toLp]
  simp [dotProduct]
  ring

private theorem pivot_frame_vertical
    (s₀ : ℝ) (I : Finset (Fin 2))
    (hx : pairToPlane (periodicSheetPoint s₀) ∈
      normalPivotCell periodicPlaneForward I)
    (i : {j : Fin 2 // j ∈ I}) :
    ∃ t : ℝ,
      pivotNormalFrame periodicPlaneForward I
          (pairToPlane (periodicSheetPoint s₀)) i = pairToPlane (0, t) ∧
      t ^ 2 = 1 := by
  have hmem := pivotNormalFrame_mem_periodicSheet_normalSpace s₀ I hx i
  rw [periodicPlaneForward_normalSpace_eq_vertical_on_sheet] at hmem
  rcases Submodule.mem_span_singleton.mp hmem with ⟨t, ht⟩
  refine ⟨t, ?_, ?_⟩
  · rw [← ht, periodicPlane_basis_one_eq_pairToPlane]
    change t • pairToPlane (0, 1) = pairToPlane (0, t)
    rw [← pairToPlaneLinear_apply, ← pairToPlaneLinear_apply,
      show ((0 : ℝ), t) = t • ((0 : ℝ), (1 : ℝ)) by
        ext <;> simp, map_smul]
  · have hunit : ‖pivotNormalFrame periodicPlaneForward I
        (pairToPlane (periodicSheetPoint s₀)) i‖ = 1 :=
      (pivotNormalFrame_orthonormal_on_cell periodicPlaneForward I
        (pairToPlane (periodicSheetPoint s₀)) hx).norm_eq_one i
    rw [← ht, norm_smul, Real.norm_eq_abs,
      (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one] at hunit
    norm_num at hunit
    nlinarith [sq_abs t]

/-- Exact original canonical square-chart determinant at every point, with a
fixed periodic sheet base. The formula is independent of the selected Borel
pivot label. -/
theorem periodicCanonicalChart_det_at_sheet_germ
    (s₀ : ℝ) (z : Plane) :
    (localCOVCellDerivative periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      (pairToPlane (periodicSheetPoint s₀))
      (canonicalTargetToAmbient periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        (pairToPlane (periodicSheetPoint s₀))) z).det =
      periodicFrozenNormalProjectionNumerator s₀
        (planeToPair z).1 (planeToPair z).2 /
        (1 + Real.sin (Real.pi * s₀) ^ 2) := by
  have hcover : pairToPlane (periodicSheetPoint s₀) ∈
      ⋃ I : Finset (Fin 2), normalPivotCell periodicPlaneForward I := by
    rw [iUnion_normalPivotCell_eq_univ]
    trivial
  rcases Set.mem_iUnion.mp hcover with ⟨I, hx⟩
  have hcard := periodicSheet_pivotCard_eq_one s₀ I hx
  obtain ⟨hunique⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hcard
  letI : Unique {j : Fin 2 // j ∈ I} := hunique
  let i : {j : Fin 2 // j ∈ I} := default
  obtain ⟨t, ht, ht2⟩ := pivot_frame_vertical s₀ I hx i
  rw [periodicCanonicalChart_det_eq_pivot_pairing s₀ I hx z i]
  have hz : z = pairToPlane (planeToPair z) :=
    (pairToPlane_planeToPair z).symm
  rw [hz]
  simp only [pivotDerivativeCoordinate, ht]
  simp only [periodicSheetPoint]
  rw [periodic_fderiv_vertical s₀ 0 t,
    periodic_fderiv_vertical (planeToPair z).1 (planeToPair z).2 t]
  rw [norm_sq_pairToPlane]
  rw [inner_pairToPlane]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    planeToPair_pairToPlane]
  unfold periodicFrozenNormalProjectionNumerator
  norm_num only at *
  have hG : 1 + Real.sin (Real.pi * s₀) ^ 2 ≠ 0 := by positivity
  have hden :
      (t * Real.sin (Real.pi * s₀)) ^ 2 + (t * (-1)) ^ 2 =
        1 + Real.sin (Real.pi * s₀) ^ 2 := by nlinarith [ht2]
  rw [hden]
  field_simp
  have hmul := congrArg (fun q : ℝ => q *
      (Real.sin (Real.pi * s₀) * Real.sin (Real.pi * (planeToPair z).1) -
        2 * (planeToPair z).2 + 1)) ht2
  nlinarith [hmul]

/-- Selected-cell corollary with its actual allocation centre identified as a
periodic sheet point. Positivity is local and can be supplied by the safe
window; no global cell assertion is needed. -/
theorem periodicOriginalSelectedForwardDet_eq_D_div_G
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (s₀ : ℝ)
    (hcentre : (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 =
        pairToPlane (s₀, 0))
    (w : Plane)
    (hD : 0 ≤ periodicFrozenNormalProjectionNumerator s₀
      (planeToPair (periodicOriginalSelectedInverse hnonescape hne n w)).1
      (planeToPair (periodicOriginalSelectedInverse hnonescape hne n w)).2) :
    periodicOriginalSelectedForwardDet hnonescape hne n w =
      periodicFrozenNormalProjectionNumerator s₀
        (planeToPair (periodicOriginalSelectedInverse hnonescape hne n w)).1
        (planeToPair (periodicOriginalSelectedInverse hnonescape hne n w)).2 /
          (1 + Real.sin (Real.pi * s₀) ^ 2) := by
  have hb : (nearLevelCanonicalAllocationBase periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n : Plane) =
        pairToPlane (periodicSheetPoint s₀) := by
    simpa [nearLevelCanonicalAllocationBase, periodicSheetPoint] using hcentre
  unfold periodicOriginalSelectedForwardDet
  change |(localCOVCellDerivative periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    (nearLevelCanonicalAllocationBase periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n : Plane)
    (canonicalTargetToAmbient periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      (nearLevelCanonicalAllocationBase periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n : Plane))
    (periodicOriginalSelectedInverse hnonescape hne n w)).det| = _
  rw [hb, periodicCanonicalChart_det_at_sheet_germ]
  exact abs_of_nonneg (div_nonneg hD (by positivity))

/-- On the selected image's safe sheet window, the inverse Jacobian of the
original canonical chart is exactly `G₀ / D`. -/
theorem periodicOriginalSelectedJacobian_eq_G_div_D
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (s₀ : ℝ)
    (hcentre : (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 =
        pairToPlane (s₀, 0))
    (hrheight : periodicOriginalSelectedRadius hnonescape hne n ≤ 1 / 8)
    (hrphase : periodicOriginalSelectedRadius hnonescape hne n ≤
      1 / (4 * Real.pi))
    {w : Plane}
    (hw : w ∈ selectedCellChartImage periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n) :
    periodicOriginalSelectedJacobian hnonescape hne n w =
      (1 + Real.sin (Real.pi * s₀) ^ 2) /
        periodicFrozenNormalProjectionNumerator s₀
          (planeToPair (periodicOriginalSelectedInverse hnonescape hne n w)).1
          (planeToPair (periodicOriginalSelectedInverse hnonescape hne n w)).2 := by
  apply (periodicOriginalSelectedJacobian_eq_corrected_iff_forwardDet
    hnonescape hne n s₀ hcentre hrheight hrphase hw).2
  exact periodicOriginalSelectedForwardDet_eq_D_div_G
    hnonescape hne n s₀ hcentre w
      (periodicOriginalSelectedInverse_frozenD_pos hnonescape hne n s₀
        hcentre hrheight hrphase hw).le

/-- The least-grid COV certificate itself forces positivity of the signed
canonical chart determinant on its entire source. The fixed oscillation
tolerance `1` is compared with the normalized base determinant `1`. -/
theorem canonical_grid_signed_det_pos
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (x : data.stratum alpha) (z : NSRSAmbient d)
    (hz : z ∈ reciprocalGridCanonicalOwnedCOVCellSource
      data hclean howner alpha x) :
    0 < (localCOVCellDerivative data hclean (x : NSRSAmbient d)
      (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)) z).det := by
  have hcert := reciprocalGridCanonicalOwnedCOVCell_spec
    data hclean howner alpha x
  have hosc := hcert.2.2.2.2.2.2.2.2.1 z (by
    simpa only [reciprocalGridCanonicalOwnedCOVCellSource,
      localCOVCellSource] using hz)
  rw [fderiv_canonical_localCOVCellChart_base] at hosc
  have hId : (ContinuousLinearMap.id ℝ (NSRSAmbient d)).det = 1 := by
    change (LinearMap.id : NSRSAmbient d →ₗ[ℝ] NSRSAmbient d).det = 1
    exact LinearMap.det_id
  rw [hId] at hosc
  linarith [(abs_lt.mp hosc).1]

/-- The original selected allocation has `D > 0` on its entire chart image
at any sheet-centred index. This uses the built-in COV determinant
oscillation, so it requires no index lower bound or radius restriction. -/
theorem periodicOriginalSelected_frozenD_pos_of_sheet_centre
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (s₀ : ℝ)
    (hcentre : (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 =
        pairToPlane (s₀, 0))
    {w : Plane}
    (hw : w ∈ selectedCellChartImage periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n) :
    0 < periodicFrozenNormalProjectionNumerator s₀
      (planeToPair (periodicOriginalSelectedInverse hnonescape hne n w)).1
      (planeToPair (periodicOriginalSelectedInverse hnonescape hne n w)).2 := by
  let i := nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  let z := periodicOriginalSelectedInverse hnonescape hne n w
  have hz := periodicOriginalSelectedInverse_mem_cell hnonescape hne n hw
  have hs := nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n hz
  have hsource : z ∈ reciprocalGridCanonicalOwnedCOVCellSource
      periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership i.1 i.2 := by
    simpa only [z, i, canonicalSourceOfIndex, nearLevelCanonicalAllocationIndex]
      using hs
  have hdet := canonical_grid_signed_det_pos periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership i.1 i.2 z hsource
  have hi : (i.2 : Plane) = pairToPlane (periodicSheetPoint s₀) := by
    simpa only [i, periodicSheetPoint] using hcentre
  rw [hi, periodicCanonicalChart_det_at_sheet_germ] at hdet
  have hG : 0 < 1 + Real.sin (Real.pi * s₀) ^ 2 := by positivity
  simpa only [zero_mul, z] using (lt_div_iff₀ hG).mp hdet

/-- Radius-free selected inverse-Jacobian identity. The only geometric
premises are the selected image membership and that this allocation index is
centred on the periodic sheet. -/
theorem periodicOriginalSelectedJacobian_eq_G_div_D_of_sheet_centre
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (s₀ : ℝ)
    (hcentre : (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 =
        pairToPlane (s₀, 0))
    {w : Plane}
    (hw : w ∈ selectedCellChartImage periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n) :
    periodicOriginalSelectedJacobian hnonescape hne n w =
      (1 + Real.sin (Real.pi * s₀) ^ 2) /
        periodicFrozenNormalProjectionNumerator s₀
          (planeToPair (periodicOriginalSelectedInverse hnonescape hne n w)).1
          (planeToPair (periodicOriginalSelectedInverse hnonescape hne n w)).2 := by
  have hD := periodicOriginalSelected_frozenD_pos_of_sheet_centre
    hnonescape hne n s₀ hcentre hw
  have hG : 0 < 1 + Real.sin (Real.pi * s₀) ^ 2 := by positivity
  have hforward := periodicOriginalSelectedForwardDet_eq_D_div_G
    hnonescape hne n s₀ hcentre w hD.le
  change (periodicOriginalSelectedForwardDet hnonescape hne n w)⁻¹ = _
  rw [hforward]
  field_simp [hD.ne', hG.ne']

/-- Pointwise positivity on every physical point of one original allocated
sheet cell, including points not presented through an inverse parameter. -/
theorem periodic_originalSelectedSheetCell_frozenD_pos
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (s₀ : ℝ)
    (hcentre : (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 =
        pairToPlane (s₀, 0))
    {z : Plane}
    (hz : z ∈ nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n) :
    0 < periodicFrozenNormalProjectionNumerator s₀
      (planeToPair z).1 (planeToPair z).2 := by
  rw [← selectedCellPhysicalInverse_image_eq_cell periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact periodicOriginalSelected_frozenD_pos_of_sheet_centre
    hnonescape hne n s₀ hcentre hw

#print axioms periodicCanonicalChart_det_at_sheet_base
#print axioms periodicCanonicalChart_det_eq_pivot_pairing
#print axioms periodicCanonicalChart_det_at_sheet_germ
#print axioms periodicOriginalSelectedForwardDet_eq_D_div_G
#print axioms periodicOriginalSelectedJacobian_eq_G_div_D
#print axioms canonical_grid_signed_det_pos
#print axioms periodicOriginalSelected_frozenD_pos_of_sheet_centre
#print axioms periodicOriginalSelectedJacobian_eq_G_div_D_of_sheet_centre
#print axioms periodic_originalSelectedSheetCell_frozenD_pos

end
end VPSP.N2PeriodicCanonicalChartDetGerm20260927
