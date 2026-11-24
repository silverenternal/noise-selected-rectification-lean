import Research.NoiseSelectedRectification.N1AffineExplicitFibrewiseLocalMass20260924

/-!
# Affine calibration: epsilon-independent pointwise physical envelope

The literal affine coupled physical weight is bounded by one because its
quadratic exponent is nonpositive.  This is a small transport-ready atom: on
any finite-measure physical subcell, the constant-one majorant is
noise-independent.  It does not identify that subcell with a canonical
promoted allocation cell.
-/
namespace VPSP.N2AffinePointwiseUnitEnvelope20260925

open MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineCoupledNormalEnvelope20260923
open VPSP.N1AffineExplicitFibrewiseLocalMass20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

theorem affineExplicitFibrewisePhysicalWeight_le_one
    (q : affineSheetPlaneStratum ()) (z : Plane) :
    affineExplicitFibrewisePhysicalWeight q z ≤ 1 := by
  unfold affineExplicitFibrewisePhysicalWeight affineCoupledDensity
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  exact neg_nonpos.mpr (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem lintegral_affineExplicitFibrewisePhysicalWeight_le_volume
    (q : affineSheetPlaneStratum ()) (E : Set Plane) :
    ∫⁻ z in E, affineExplicitFibrewisePhysicalWeight q z ∂volume ≤
      volume E := by
  rw [← MeasureTheory.setLIntegral_one E]
  apply setLIntegral_mono measurable_const
  intro z hz
  exact affineExplicitFibrewisePhysicalWeight_le_one q z

end
end VPSP.N2AffinePointwiseUnitEnvelope20260925

#print axioms VPSP.N2AffinePointwiseUnitEnvelope20260925.affineExplicitFibrewisePhysicalWeight_le_one
#print axioms VPSP.N2AffinePointwiseUnitEnvelope20260925.lintegral_affineExplicitFibrewisePhysicalWeight_le_volume
