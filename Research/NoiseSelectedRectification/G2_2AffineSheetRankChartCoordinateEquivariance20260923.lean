import Research.NoiseSelectedRectification.G2_2AffineSheetTranslationAtom20260923
import Research.NoiseSelectedRectification.N1AffineCramerNormalGram20260924

/-!
# Coordinate equivariance of the affine rank-selected chart

For the literal affine sheet, the *formula* of the rank-selected IFT
coordinate is horizontal-translation equivariant.  This is stronger than
invariance of the residual alone: both its range and tangent components are
invariant after coercion to their ambient Euclidean spaces.  It deliberately
does not assert transport of the `OpenPartialHomeomorph.source`, which is
chosen internally by the strict IFT construction.
-/

namespace VPSP.G2_2AffineSheetRankChartCoordinateEquivariance20260923

open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetTranslationAtom20260923
open VPSP.P1CleanStratumLocalGeometry VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1OrthogonalSubmersionProductChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.N1AffineCramerNormalGram20260924

noncomputable section

abbrev Plane := NSRSAmbient 2
abbrev Line := NSRSAmbient 1

private theorem horizontalTranslation_sub (a : ℝ) (x z : Plane) :
    affineSheetHorizontalTranslation a z - affineSheetHorizontalTranslation a x = z - x := by
  simp [affineSheetHorizontalTranslation, sub_eq_add_neg, add_assoc, add_comm]

/-- Every affine residual value belongs to the derivative range at every
base point.  This concrete full-rank fact removes dependent subtype transport
from the normal-coordinate equivariance calculation. -/
theorem affineSheetPlaneForward_mem_fderiv_range (x z : Plane) :
    affineSheetPlaneForward z ∈ (fderiv ℝ affineSheetPlaneForward x).toLinearMap.range := by
  rw [fderiv_affineSheetPlaneForward]
  refine ⟨z, ?_⟩
  change affineSheetPlaneForwardLinear z = affineSheetPlaneForward z
  exact affineSheetPlaneForwardLinear_apply z

/-- The normal/range component of the actual rank-selected chart is exactly
invariant under horizontal sheet translations.  Coercions make the equality
independent of the propositionally equal derivative-range subtype. -/
theorem rankSelectedChart_fst_horizontalTranslation
    (a : ℝ) (x z : Plane) :
    ((rankSelectedOrthogonalProductChart affineSheetPlaneForward
      (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
      (affineSheetHorizontalTranslation a x)
      (affineSheetHorizontalTranslation a z)).fst : Line) =
    ((rankSelectedOrthogonalProductChart affineSheetPlaneForward
      (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)) x z).fst : Line) := by
  rw [rankSelectedOrthogonalProductChart_fst, rankSelectedOrthogonalProductChart_fst]
  rw [derivativeRangeProjection_apply_eq_rangeElement_of_mem
    _ _ (affineSheetPlaneForward_mem_fderiv_range
      (affineSheetHorizontalTranslation a x) (affineSheetHorizontalTranslation a z))]
  rw [derivativeRangeProjection_apply_eq_rangeElement_of_mem
    _ _ (affineSheetPlaneForward_mem_fderiv_range x z)]
  exact affineSheetPlaneForward_horizontalTranslation a z

/-- The tangent component is likewise invariant under horizontal translation.
Unlike source-set naturality, this is a literal formula-level statement: the
derivative defining the kernel coordinate is unchanged and the translated
point difference is exactly `z - x`. -/
theorem rankSelectedChart_snd_horizontalTranslation
    (a : ℝ) (x z : Plane) :
    ((rankSelectedOrthogonalProductChart affineSheetPlaneForward
      (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
      (affineSheetHorizontalTranslation a x)
      (affineSheetHorizontalTranslation a z)).snd : Plane) =
    ((rankSelectedOrthogonalProductChart affineSheetPlaneForward
      (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)) x z).snd :
      Plane) := by
  rw [rankSelectedOrthogonalProductChart_snd,
    rankSelectedOrthogonalProductChart_snd]
  change ((Submodule.orthogonalProjectionOnto
      ((fderiv ℝ (derivativeRangeResidual affineSheetPlaneForward
        (affineSheetHorizontalTranslation a x))
        (affineSheetHorizontalTranslation a x)).toLinearMap.ker)
      (affineSheetHorizontalTranslation a z - affineSheetHorizontalTranslation a x) :
      _) : Plane) =
    ((Submodule.orthogonalProjectionOnto
      ((fderiv ℝ (derivativeRangeResidual affineSheetPlaneForward x) x).toLinearMap.ker)
      (z - x) : _) : Plane)
  simp only [Submodule.coe_orthogonalProjectionOnto_apply]
  have hK₁ :
      (fderiv ℝ (derivativeRangeResidual affineSheetPlaneForward
        (affineSheetHorizontalTranslation a x))
        (affineSheetHorizontalTranslation a x)).toLinearMap.ker =
        Submodule.span ℝ ({EuclideanSpace.basisFun (Fin 2) ℝ 0} : Set Plane) := by
    rw [ker_fderiv_derivativeRangeResidual_eq affineSheetPlaneForward
      (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)),
      affineSheet_fderiv_ker]
  have hK₂ :
      (fderiv ℝ (derivativeRangeResidual affineSheetPlaneForward x) x).toLinearMap.ker =
        Submodule.span ℝ ({EuclideanSpace.basisFun (Fin 2) ℝ 0} : Set Plane) := by
    rw [ker_fderiv_derivativeRangeResidual_eq affineSheetPlaneForward
      (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)),
      affineSheet_fderiv_ker]
  simpa only [hK₁, hK₂, horizontalTranslation_sub]

end
end VPSP.G2_2AffineSheetRankChartCoordinateEquivariance20260923

#print axioms VPSP.G2_2AffineSheetRankChartCoordinateEquivariance20260923.affineSheetPlaneForward_mem_fderiv_range
#print axioms VPSP.G2_2AffineSheetRankChartCoordinateEquivariance20260923.rankSelectedChart_fst_horizontalTranslation
#print axioms VPSP.G2_2AffineSheetRankChartCoordinateEquivariance20260923.rankSelectedChart_snd_horizontalTranslation
