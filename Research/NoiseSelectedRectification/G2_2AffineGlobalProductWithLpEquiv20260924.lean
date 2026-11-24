import Research.NoiseSelectedRectification.G2_2AffineRawFrozenSeedBridge20260924

/-! Exact continuous-linear packaging of the affine global product coordinate. -/
namespace VPSP.G2_2AffineGlobalProductWithLpEquiv20260924

open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
noncomputable section

abbrev Plane := VPSP.P2NSRSPositiveWitnessOwnership.Plane

private theorem affineGlobalProductLinear_injective :
    Function.Injective ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap.comp
      planeToPairLinear) := by
  intro x y hxy
  change Prod.swap (planeToPair x) = Prod.swap (planeToPair y) at hxy
  have hpair : planeToPair x = planeToPair y := Prod.swap_injective hxy
  rw [← pairToPlane_planeToPair x, ← pairToPlane_planeToPair y]
  exact congrArg pairToPlane hpair

private theorem affineGlobalProductLinear_surjective :
    Function.Surjective ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap.comp
      planeToPairLinear) := by
  intro p
  refine ⟨pairToPlane (p.2, p.1), ?_⟩
  change Prod.swap (planeToPair (pairToPlane (p.2, p.1))) = p
  simp [planeToPair_pairToPlane]

noncomputable def affineGlobalProductLinearEquiv : Plane ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.ofBijective
    ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap.comp planeToPairLinear)
    (LinearMap.ker_eq_bot.mpr affineGlobalProductLinear_injective)
    (LinearMap.range_eq_top.mpr affineGlobalProductLinear_surjective)

noncomputable def affineGlobalProductWithLpEquiv : Plane ≃L[ℝ] WithLp 2 (ℝ × ℝ) :=
  affineGlobalProductLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm

theorem affineGlobalProductLinearEquiv_apply (z : Plane) :
    affineGlobalProductLinearEquiv z = affineSheetGlobalProductCoordinate z := by
  change Prod.swap (planeToPair z) = _
  rfl

theorem affineGlobalProductWithLpEquiv_ofLp (z : Plane) :
    WithLp.ofLp (affineGlobalProductWithLpEquiv z) =
      affineSheetGlobalProductCoordinate z := by
  rw [affineGlobalProductWithLpEquiv]
  change WithLp.ofLp (WithLp.toLp 2 (affineGlobalProductLinearEquiv z)) = _
  rw [WithLp.ofLp_toLp, affineGlobalProductLinearEquiv_apply]

end
end VPSP.G2_2AffineGlobalProductWithLpEquiv20260924

namespace VPSP.G2_2AffineGlobalProductWithLpEquiv20260924

open VPSP.G2_2AffineRawFrozenSeedBridge20260924
open VPSP.G2_2AffineExplicitRawCoordinateBridge20260924
open VPSP.G2_2FrozenHaarGaussianDensityMatch20260923
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924

/-- The concrete affine global coordinate supplies the exact `RawFrozenSeed`
input: frozen density at its literal `WithLp` representative is the raw
ambient density.  This says nothing about a selected strict-IFT chart. -/
theorem frozenHaarPulledProductDensity_affineGlobalProductWithLpSeed
    (z : Plane) :
    frozenHaarPulledProductDensity affineGlobalProductWithLpEquiv
      (affineRawFrozenSeed affineGlobalProductWithLpEquiv)
      (affineSheetGlobalProductCoordinate z) =
        affineExplicitRawDensity z := by
  rw [← affineGlobalProductWithLpEquiv_ofLp]
  exact frozenHaarPulledProductDensity_affineRawFrozenSeed
    affineGlobalProductWithLpEquiv z

end VPSP.G2_2AffineGlobalProductWithLpEquiv20260924

#print axioms VPSP.G2_2AffineGlobalProductWithLpEquiv20260924.affineGlobalProductLinearEquiv_apply
#print axioms VPSP.G2_2AffineGlobalProductWithLpEquiv20260924.affineGlobalProductWithLpEquiv_ofLp
#print axioms VPSP.G2_2AffineGlobalProductWithLpEquiv20260924.frozenHaarPulledProductDensity_affineGlobalProductWithLpSeed
