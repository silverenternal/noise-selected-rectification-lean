import Research.NoiseSelectedRectification.N1AffineLiveCorrectionRealization20260924

/-!
# The affine live correction is not cellwise constant

On the literal zero-fibre line inside every actual aligned physical square,
the logarithmic mismatch is a quadratic polynomial with nonzero quadratic
coefficient.  Three explicit same-cell points therefore prove unconditional
nonconstancy, independently of the noise scale.
-/

namespace VPSP.N1AffineLogMismatchNonconstancy20260924

open Set MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicSheetDerivative
open VPSP.P2AffineSheetGeometry
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineSelectedSourceChoiceObstruction20260924
open VPSP.G2_2AffineSelectedGlobalCoordinateRectangle20260924
open VPSP.G2_2AffineSelectedSquareRawFrozenCOV20260924
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineCertifiedNormalTubeChargeClosure20260924
open VPSP.N1AffineExplicitFibrewisePhysicalReassembly20260924
open VPSP.N1AffineLiveCorrectionRealization20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- Exact restriction of the logarithmic mismatch to the literal affine
zero fibre.  The likelihood term vanishes there, for every `epsilon`. -/
theorem affineAlignedPhysicalLogMismatch_pairToPlane_zero
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    (epsilon s : ℝ) :
    affineAlignedPhysicalLogMismatch P epsilon (pairToPlane (s, 0)) =
      -(s ^ 2) / 2 +
        2 * (s - (planeToPair
          (affineAnchoredStratumCenter P.R.A 0 : Plane)).1) ^ 2 := by
  have hcenter :
      (planeToPair (affineAnchoredStratumCenter P.R.A 0 : Plane)).2 = 0 :=
    (affineAnchoredStratumCenter P.R.A 0).property
  have hres : affineSheetNSRSSkeleton.residual (pairToPlane (s, 0)) = 0 := by
    change affineSheetPlaneForward (pairToPlane (s, 0)) -
      affineSheetPlaneTarget = 0
    apply (EuclideanSpace.equiv (Fin 1) ℝ).injective
    ext i
    fin_cases i
    simp [affineSheetPlaneForward, affineSheetPlaneTarget,
      affineSheetForward, scalarToLine, planeToPair_pairToPlane]
  have hchart :
      affineExplicitProductChart (affineAnchoredStratumCenter P.R.A 0)
          (pairToPlane (s, 0)) =
        (0, s - (planeToPair
          (affineAnchoredStratumCenter P.R.A 0 : Plane)).1) := by
    have hsub : pairToPlane (s, 0) -
          (affineAnchoredStratumCenter P.R.A 0 : Plane) =
        pairToPlane ((s, 0) - planeToPair
          (affineAnchoredStratumCenter P.R.A 0 : Plane)) := by
      apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
      ext i
      fin_cases i <;> simp [pairToPlane, planeToPair]
    unfold affineExplicitProductChart
    rw [affineExplicitGlobalChart_apply]
    unfold affineSheetGlobalProductCoordinate
    apply Prod.ext
    · change (planeToPair
          (pairToPlane (s, 0) -
            (affineAnchoredStratumCenter P.R.A 0 : Plane))).2 = 0
      rw [hsub]
      rw [planeToPair_pairToPlane]
      simp [hcenter]
    · change (planeToPair
          (pairToPlane (s, 0) -
            (affineAnchoredStratumCenter P.R.A 0 : Plane))).1 = _
      rw [hsub]
      rw [planeToPair_pairToPlane]
      rfl
  unfold affineAlignedPhysicalLogMismatch
  rw [hres, hchart, norm_sq_pairToPlane]
  simp
  ring

/-- The anchored centre belongs to the exact open physical square. -/
theorem affineAnchoredStratumCenter_mem_alignedCell
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    (affineAnchoredStratumCenter P.R.A 0 : Plane) ∈ P.cell := by
  change affineSheetGlobalProductCoordinate
      (affineAnchoredStratumCenter P.R.A 0 : Plane) ∈
    affineCoordinateSquare
      (affineSheetGlobalProductCoordinate
        (affineAnchoredStratumCenter P.R.A 0 : Plane)) P.squareRadius
  unfold affineCoordinateSquare
  constructor <;> constructor <;>
    linarith [P.window.criterion.square_radius_pos]

/-- Both half-radius tangent perturbations stay in the same exact aligned
cell. -/
theorem pairToPlane_halfRadius_tangent_mem_alignedCell
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) (sign : ℝ)
    (hsign : sign = 1 ∨ sign = -1) :
    pairToPlane
      ((planeToPair (affineAnchoredStratumCenter P.R.A 0 : Plane)).1 +
        sign * (P.squareRadius / 2), 0) ∈ P.cell := by
  have hcenter :
      (planeToPair (affineAnchoredStratumCenter P.R.A 0 : Plane)).2 = 0 :=
    (affineAnchoredStratumCenter P.R.A 0).property
  change affineSheetGlobalProductCoordinate
      (pairToPlane
        ((planeToPair (affineAnchoredStratumCenter P.R.A 0 : Plane)).1 +
          sign * (P.squareRadius / 2), 0)) ∈
    affineCoordinateSquare
      (affineSheetGlobalProductCoordinate
        (affineAnchoredStratumCenter P.R.A 0 : Plane)) P.squareRadius
  unfold affineCoordinateSquare affineSheetGlobalProductCoordinate
  rw [planeToPair_pairToPlane]
  simp only [Set.mem_prod, mem_Ioo]
  rcases hsign with rfl | rfl <;>
    constructor <;> constructor <;>
      linarith [P.window.criterion.square_radius_pos]

/-- On every actual aligned physical cell the logarithmic mismatch assumes
two different values.  This is unconditional in `epsilon`, since the witness
points lie in the exact zero fibre. -/
theorem affineAlignedPhysicalLogMismatch_not_constantOn_cell
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) (epsilon : ℝ) :
    ∃ z ∈ P.cell, ∃ y ∈ P.cell,
      affineAlignedPhysicalLogMismatch P epsilon z ≠
        affineAlignedPhysicalLogMismatch P epsilon y := by
  let c := (planeToPair (affineAnchoredStratumCenter P.R.A 0 : Plane)).1
  let h := P.squareRadius / 2
  let z0 : Plane := pairToPlane (c, 0)
  let zp : Plane := pairToPlane (c + h, 0)
  let zm : Plane := pairToPlane (c - h, 0)
  have hpos : 0 < h := by
    dsimp [h]
    linarith [P.window.criterion.square_radius_pos]
  have hz0eq : z0 = (affineAnchoredStratumCenter P.R.A 0 : Plane) := by
    dsimp [z0, c]
    rw [← pairToPlane_planeToPair
      (affineAnchoredStratumCenter P.R.A 0 : Plane)]
    congr 1
    apply Prod.ext
    · rfl
    · exact (affineAnchoredStratumCenter P.R.A 0).property.symm
  have hz0 : z0 ∈ P.cell := by
    rw [hz0eq]
    exact affineAnchoredStratumCenter_mem_alignedCell P
  have hzp : zp ∈ P.cell := by
    simpa [zp, h, c] using
      pairToPlane_halfRadius_tangent_mem_alignedCell P 1 (Or.inl rfl)
  have hzm : zm ∈ P.cell := by
    simpa [zm, h, c, sub_eq_add_neg, mul_comm] using
      pairToPlane_halfRadius_tangent_mem_alignedCell P (-1) (Or.inr rfl)
  have hf0 := affineAlignedPhysicalLogMismatch_pairToPlane_zero P epsilon c
  have hfp := affineAlignedPhysicalLogMismatch_pairToPlane_zero P epsilon (c + h)
  have hfm := affineAlignedPhysicalLogMismatch_pairToPlane_zero P epsilon (c - h)
  by_cases hp : affineAlignedPhysicalLogMismatch P epsilon zp =
      affineAlignedPhysicalLogMismatch P epsilon z0
  · have hm : affineAlignedPhysicalLogMismatch P epsilon zm ≠
        affineAlignedPhysicalLogMismatch P epsilon z0 := by
      intro hm
      dsimp [zp, zm, z0] at hp hm
      rw [hf0, hfp] at hp
      rw [hf0, hfm] at hm
      nlinarith
    exact ⟨zm, hzm, z0, hz0, hm⟩
  · exact ⟨zp, hzp, z0, hz0, hp⟩

/-- Consequently the realized positive real correction cannot be replaced by
one cellwise scalar on the same actual cell. -/
theorem affineAlignedPhysicalRealCorrection_not_constantOn_cell
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :
    ∃ z ∈ P.cell, ∃ y ∈ P.cell,
      affineAlignedPhysicalRealCorrection P prior epsilon z ≠
        affineAlignedPhysicalRealCorrection P prior epsilon y := by
  rcases affineAlignedPhysicalLogMismatch_not_constantOn_cell P epsilon with
    ⟨z, hz, y, hy, hne⟩
  refine ⟨z, hz, y, hy, ?_⟩
  intro heq
  exact hne ((affineAlignedPhysicalRealCorrection_eq_iff_logMismatch_eq
    P prior epsilon z y).mp heq)

end
end VPSP.N1AffineLogMismatchNonconstancy20260924

#print axioms VPSP.N1AffineLogMismatchNonconstancy20260924.affineAlignedPhysicalLogMismatch_pairToPlane_zero
#print axioms VPSP.N1AffineLogMismatchNonconstancy20260924.affineAlignedPhysicalLogMismatch_not_constantOn_cell
#print axioms VPSP.N1AffineLogMismatchNonconstancy20260924.affineAlignedPhysicalRealCorrection_not_constantOn_cell
