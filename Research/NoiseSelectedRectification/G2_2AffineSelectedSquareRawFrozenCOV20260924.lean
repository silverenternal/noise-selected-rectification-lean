import Research.NoiseSelectedRectification.G2_2AffineSelectedGlobalCoordinateRectangle20260924

namespace VPSP.G2_2AffineSelectedSquareRawFrozenCOV20260924
open Set MeasureTheory
open VPSP.G2_2AffineSelectedGlobalCoordinateRectangle20260924
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineExplicitRawCoordinateBridge20260924
open VPSP.G2_2AffineAmbientRawNormalTubeCOV20260924
open VPSP.G2_2AffineGlobalFrozenRawRectangleCOV20260924
open VPSP.G2_2AffineRawFrozenSeedBridge20260924
open VPSP.G2_2FrozenHaarGaussianDensityMatch20260923
open VPSP.G2_2AffineGlobalProductWithLpEquiv20260924
noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

def affineSquareAmbientPullback (p : ℝ × ℝ) (δ : ℝ) : Set Plane :=
  affineSheetGlobalProductCoordinate ⁻¹' affineCoordinateSquare p δ

theorem measurableSet_affineCoordinateSquare (p : ℝ × ℝ) (δ : ℝ) :
    MeasurableSet (affineCoordinateSquare p δ) :=
  measurableSet_Ioo.prod measurableSet_Ioo

theorem measurableSet_affineSquareAmbientPullback (p : ℝ × ℝ) (δ : ℝ) :
    MeasurableSet (affineSquareAmbientPullback p δ) :=
  (measurableSet_affineCoordinateSquare p δ).preimage
    continuous_affineSheetGlobalProductCoordinate.measurable

theorem affineSquareAmbient_indicator_comp_globalInv (p : ℝ × ℝ) (δ : ℝ)
    (u : ℝ × ℝ) :
    (affineSquareAmbientPullback p δ).indicator affineExplicitRawDensity
      (affineSheetGlobalProductCoordinateInv u) =
    (affineCoordinateSquare p δ).indicator
      (frozenHaarPulledProductDensity affineGlobalProductWithLpEquiv
        (affineRawFrozenSeed affineGlobalProductWithLpEquiv)) u := by
  by_cases hu : u ∈ affineCoordinateSquare p δ
  · have hambient : affineSheetGlobalProductCoordinateInv u ∈
        affineSquareAmbientPullback p δ := by
      change affineSheetGlobalProductCoordinate
        (affineSheetGlobalProductCoordinateInv u) ∈ affineCoordinateSquare p δ
      rw [affineSheetGlobalProductCoordinate_right_inv]
      exact hu
    rw [indicator_of_mem hambient, indicator_of_mem hu]
    exact (frozenGlobalSeed_eq_affineCoupledDensity u).symm
  · have hambient : affineSheetGlobalProductCoordinateInv u ∉
        affineSquareAmbientPullback p δ := by
      intro h
      apply hu
      change affineSheetGlobalProductCoordinate
        (affineSheetGlobalProductCoordinateInv u) ∈ affineCoordinateSquare p δ at h
      rw [affineSheetGlobalProductCoordinate_right_inv] at h
      exact h
    rw [indicator_of_notMem hambient, indicator_of_notMem hu]

theorem lintegral_frozenSeed_affineCoordinateSquare_eq_ambientRaw
    (p : ℝ × ℝ) (δ : ℝ) :
    ∫⁻ u in affineCoordinateSquare p δ,
      frozenHaarPulledProductDensity affineGlobalProductWithLpEquiv
        (affineRawFrozenSeed affineGlobalProductWithLpEquiv) u ∂
          ((volume : Measure ℝ).prod volume) =
    ∫⁻ z in affineSquareAmbientPullback p δ, affineExplicitRawDensity z ∂volume := by
  let C := affineCoordinateSquare p δ
  let A := affineSquareAmbientPullback p δ
  have hA : MeasurableSet A := measurableSet_affineSquareAmbientPullback p δ
  have hcomp := measurePreserving_affineSheetGlobalProductCoordinateInv.lintegral_comp
    (measurable_affineExplicitRawDensity.indicator hA)
  rw [← lintegral_indicator hA, ← hcomp]
  rw [← lintegral_indicator (measurableSet_affineCoordinateSquare p δ)]
  apply lintegral_congr
  intro u
  simpa [A] using (affineSquareAmbient_indicator_comp_globalInv p δ u).symm

end
end VPSP.G2_2AffineSelectedSquareRawFrozenCOV20260924
#print axioms VPSP.G2_2AffineSelectedSquareRawFrozenCOV20260924.lintegral_frozenSeed_affineCoordinateSquare_eq_ambientRaw
