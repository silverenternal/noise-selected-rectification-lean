import Research.NoiseSelectedRectification.G2_2AffineAmbientRawNormalTubeCOV20260924
import Research.NoiseSelectedRectification.G2_2FrozenHaarGaussianDensityMatch20260923

/-!
# Affine raw-density / frozen-Haar seed calibration

This module isolates the exact scalar calibration required to compare the raw
ambient affine density with a frozen-Haar pulled product density.  It builds a
synthetic density from the raw density and the reciprocal Haar factor, then
proves their pointwise equality after frozen-coordinate pullback.

The synthetic density is not the live inverse-COV density of the canonical
NSR-S theorem.  Establishing that extra identification on an actual selected
source is a separate open premise.
-/

namespace VPSP.G2_2AffineRawFrozenSeedBridge20260924

open MeasureTheory Set
open scoped ENNReal
open VPSP.G2_2AffineExplicitRawCoordinateBridge20260924
open VPSP.G2_2AffineAmbientRawNormalTubeCOV20260924
open VPSP.G2_2FrozenHaarGaussianDensityMatch20260923
open VPSP.P2LinearProductRescaling
open VPSP.P2NSRSFibreSkeleton
noncomputable section

abbrev Plane := NSRSAmbient 2

/-- The source density which would make the raw affine density agree with a
frozen-Haar pullback for this explicitly supplied linear equivalence. -/
def affineRawFrozenSeed
    (e : Plane ≃L[ℝ] WithLp 2 (ℝ × ℝ)) : Plane → ℝ≥0∞ :=
  fun w =>
    ((linearProductHaarFactor
      (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ)) : ℝ≥0∞)⁻¹) *
      affineExplicitRawDensity w

/-- The frozen-Haar density from the synthetic seed recovers the literal raw
ambient affine density at every frozen coordinate. -/
theorem frozenHaarPulledProductDensity_affineRawFrozenSeed
    (e : Plane ≃L[ℝ] WithLp 2 (ℝ × ℝ)) (w : Plane) :
    frozenHaarPulledProductDensity e (affineRawFrozenSeed e)
      (WithLp.ofLp (e w)) = affineExplicitRawDensity w := by
  unfold frozenHaarPulledProductDensity affineRawFrozenSeed
  rw [WithLp.toLp_ofLp, e.symm_apply_apply]
  have hpos : (0 : ℝ≥0∞) <
      (linearProductHaarFactor
        (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ)) : ℝ≥0∞) := by
    exact_mod_cast linearProductHaarFactor_pos
      (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ))
  rw [← mul_assoc, ENNReal.mul_inv_cancel hpos.ne' ENNReal.coe_ne_top, one_mul]

/-- The preceding equality restricts to every supplied set, including a
selected strict-IFT cell when such a cell and an explicit coordinate bridge
are separately supplied. -/
theorem frozenHaarPulledProductDensity_affineRawFrozenSeed_on
    (e : Plane ≃L[ℝ] WithLp 2 (ℝ × ℝ)) (cell : Set Plane) :
    ∀ w ∈ cell, frozenHaarPulledProductDensity e (affineRawFrozenSeed e)
      (WithLp.ofLp (e w)) = affineExplicitRawDensity w := by
  intro w _
  exact frozenHaarPulledProductDensity_affineRawFrozenSeed e w

/-- The seed bridge records the exact additional hypothesis needed to replace
it by a live density.  It is intentionally conditional: no existing affine
selected-source API proves `hrho`. -/
theorem frozenHaarPulledProductDensity_eq_affineRaw_of_live_eq_seed
    (e : Plane ≃L[ℝ] WithLp 2 (ℝ × ℝ))
    (rho : Plane → ℝ≥0∞) (cell : Set Plane)
    (hrho : ∀ w ∈ cell, rho w = affineRawFrozenSeed e w) :
    ∀ w ∈ cell, frozenHaarPulledProductDensity e rho
      (WithLp.ofLp (e w)) = affineExplicitRawDensity w := by
  intro w hw
  have hvalue : rho (e.symm (WithLp.toLp 2 (WithLp.ofLp (e w)))) =
      affineRawFrozenSeed e (e.symm (WithLp.toLp 2 (WithLp.ofLp (e w)))) := by
    rw [WithLp.toLp_ofLp, e.symm_apply_apply]
    exact hrho w hw
  unfold frozenHaarPulledProductDensity
  rw [hvalue]
  exact frozenHaarPulledProductDensity_affineRawFrozenSeed e w

end
end VPSP.G2_2AffineRawFrozenSeedBridge20260924

#print axioms VPSP.G2_2AffineRawFrozenSeedBridge20260924.frozenHaarPulledProductDensity_affineRawFrozenSeed
#print axioms VPSP.G2_2AffineRawFrozenSeedBridge20260924.frozenHaarPulledProductDensity_affineRawFrozenSeed_on
#print axioms VPSP.G2_2AffineRawFrozenSeedBridge20260924.frozenHaarPulledProductDensity_eq_affineRaw_of_live_eq_seed
