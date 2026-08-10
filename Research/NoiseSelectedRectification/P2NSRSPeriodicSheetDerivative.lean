import Research.NoiseSelectedRectification.P2NSRSPeriodicNormalGram

/-!
# Literal derivative on the periodic noncompact sheet

This is the first sheet-side `G_q` node.  It computes the transported
Fréchet derivative in the actual Euclidean ambient before attempting any
rank-one normal-space, selector, or Hausdorff integral statement.
-/

namespace VPSP.P2NSRSPeriodicSheetDerivative

open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicNormalGram

noncomputable section

/-- Tangential coordinate vectors are killed on the literal selected sheet. -/
theorem fderiv_periodicPlaneForward_apply_basis_zero_on_sheet (s : ℝ) :
    fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s))
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) = 0 := by
  rw [periodicPlane_basis_zero_eq_pairToPlane, fderiv_periodicPlaneForward]
  simp only [ContinuousLinearMap.comp_apply, planeToPairLinear_apply, pairToPlaneLinear_apply,
    planeToPair_pairToPlane]
  rw [periodicMixedForwardDerivative_on_sheet]
  norm_num
  rw [← pairToPlaneLinear_apply, map_zero]

/-- The actual Euclidean image of the vertical coordinate is the literal
sheet normal vector.  No product norm is used in this equality. -/
theorem fderiv_periodicPlaneForward_apply_basis_one_on_sheet (s : ℝ) :
    fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s))
      (EuclideanSpace.basisFun (Fin 2) ℝ 1) =
      pairToPlane (Real.sin (Real.pi * s), -1) := by
  rw [periodicPlane_basis_one_eq_pairToPlane, fderiv_periodicPlaneForward]
  simp only [ContinuousLinearMap.comp_apply, planeToPairLinear_apply, pairToPlaneLinear_apply,
    planeToPair_pairToPlane]
  rw [periodicMixedForwardDerivative_on_sheet]
  norm_num

/-- Coordinate matrix of the actual derivative at a sheet point.  This is the
finite-dimensional datum from which the rank-one normal restriction will be
derived in the next node. -/
theorem periodicPlaneForward_fderiv_toMatrix_on_sheet (s : ℝ) :
    (fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s))).toLinearMap.toMatrix
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis =
      !![0, Real.sin (Real.pi * s); 0, -1] := by
  ext i j
  simp only [LinearMap.toMatrix_apply]
  fin_cases i <;> fin_cases j
  · change (fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s))
      (EuclideanSpace.basisFun (Fin 2) ℝ 0)).ofLp 0 = _
    rw [fderiv_periodicPlaneForward_apply_basis_zero_on_sheet]
    simp
  · change (fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s))
      (EuclideanSpace.basisFun (Fin 2) ℝ 1)).ofLp 0 = _
    rw [fderiv_periodicPlaneForward_apply_basis_one_on_sheet]
    simp [pairToPlane]
  · change (fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s))
      (EuclideanSpace.basisFun (Fin 2) ℝ 0)).ofLp 1 = _
    rw [fderiv_periodicPlaneForward_apply_basis_zero_on_sheet]
    simp
  · change (fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s))
      (EuclideanSpace.basisFun (Fin 2) ℝ 1)).ofLp 1 = _
    rw [fderiv_periodicPlaneForward_apply_basis_one_on_sheet]
    simp [pairToPlane]

end

end VPSP.P2NSRSPeriodicSheetDerivative

#print axioms VPSP.P2NSRSPeriodicSheetDerivative.fderiv_periodicPlaneForward_apply_basis_zero_on_sheet
#print axioms VPSP.P2NSRSPeriodicSheetDerivative.fderiv_periodicPlaneForward_apply_basis_one_on_sheet
#print axioms VPSP.P2NSRSPeriodicSheetDerivative.periodicPlaneForward_fderiv_toMatrix_on_sheet
