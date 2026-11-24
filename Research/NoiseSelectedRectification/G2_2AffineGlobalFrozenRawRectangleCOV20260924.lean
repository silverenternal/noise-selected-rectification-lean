import Research.NoiseSelectedRectification.G2_2AffineGlobalProductWithLpEquiv20260924

/-!
# Affine global frozen-density raw-rectangle composition

This module closes the exact raw/global composition between the concrete
`WithLp` coordinate, its synthetic frozen-Haar seed, and the existing ambient
raw normal-tube COV.  It uses only the explicit global rectangle and product
Lebesgue measure.
-/
namespace VPSP.G2_2AffineGlobalFrozenRawRectangleCOV20260924

open MeasureTheory Set
open VPSP.G2_2AffineGlobalProductWithLpEquiv20260924
open VPSP.G2_2AffineRawFrozenSeedBridge20260924
open VPSP.G2_2FrozenHaarGaussianDensityMatch20260923
open VPSP.G2_2AffineExplicitRawCoordinateBridge20260924
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineAmbientRawNormalTubeCOV20260924
open VPSP.G2_2AffinePhysicalRectangle20260923
open VPSP.G2_2AffineCoupledNormalEnvelope20260923
noncomputable section

/-- On every literal global normal/tangent coordinate, the concrete frozen
seed density is the displayed raw coupled density. -/
theorem frozenGlobalSeed_eq_affineCoupledDensity (p : ℝ × ℝ) :
    frozenHaarPulledProductDensity affineGlobalProductWithLpEquiv
      (affineRawFrozenSeed affineGlobalProductWithLpEquiv) p =
      affineCoupledDensity p.1 p.2 := by
  rw [← affineSheetGlobalProductCoordinate_right_inv p]
  rw [frozenHaarPulledProductDensity_affineGlobalProductWithLpSeed]
  rfl

/-- The literal raw product rectangle has equal frozen-seed and raw-coupled
masses under the same product Lebesgue reference. -/
theorem lintegral_frozenGlobalSeed_affinePhysicalRectangle_eq_raw
    (R S : ℝ) :
    ∫⁻ p in affinePhysicalRectangle R S,
      frozenHaarPulledProductDensity affineGlobalProductWithLpEquiv
        (affineRawFrozenSeed affineGlobalProductWithLpEquiv) p ∂
          ((volume : Measure ℝ).prod volume) =
    ∫⁻ p in affinePhysicalRectangle R S, affineCoupledDensity p.1 p.2 ∂
          ((volume : Measure ℝ).prod volume) := by
  apply lintegral_congr
  intro p
  exact frozenGlobalSeed_eq_affineCoupledDensity p

/-- Exact raw/global COV composition: the frozen-seed product mass on the
literal rectangle equals the ambient raw-density mass on its explicit global
pullback.  This has no selected-source or canonical-cell content. -/
theorem lintegral_frozenGlobalSeed_affinePhysicalRectangle_eq_ambientRaw
    (R S : ℝ) :
    ∫⁻ p in affinePhysicalRectangle R S,
      frozenHaarPulledProductDensity affineGlobalProductWithLpEquiv
        (affineRawFrozenSeed affineGlobalProductWithLpEquiv) p ∂
          ((volume : Measure ℝ).prod volume) =
    ∫⁻ z in affineExplicitRawRectangle R S, affineExplicitRawDensity z ∂volume := by
  rw [lintegral_frozenGlobalSeed_affinePhysicalRectangle_eq_raw,
    ← lintegral_affineExplicitRawRectangle_eq_product]

end
end VPSP.G2_2AffineGlobalFrozenRawRectangleCOV20260924

#print axioms VPSP.G2_2AffineGlobalFrozenRawRectangleCOV20260924.frozenGlobalSeed_eq_affineCoupledDensity
#print axioms VPSP.G2_2AffineGlobalFrozenRawRectangleCOV20260924.lintegral_frozenGlobalSeed_affinePhysicalRectangle_eq_raw
#print axioms VPSP.G2_2AffineGlobalFrozenRawRectangleCOV20260924.lintegral_frozenGlobalSeed_affinePhysicalRectangle_eq_ambientRaw
