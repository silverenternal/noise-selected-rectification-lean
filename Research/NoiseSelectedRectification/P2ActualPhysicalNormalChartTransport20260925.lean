import Research.NoiseSelectedRectification.P2ActualPhysicalIntrinsicLimit
import Research.NoiseSelectedRectification.P2NSRSNormalRescaledCellMajorant20260925

/-!
# Physical-chart transport for a compact normal head

This file records the exact, unconditional part of the physical/normal
coordinate bridge.  The chart is the same `eRaw` used by the actual physical
rectangle limit.  We transport a set integral through that chart and provide
the corresponding order estimate.  No identification with an arbitrary
disjointified allocation cell is asserted here.
-/

namespace VPSP.P2ActualPhysicalNormalChartTransport20260925

open Filter Topology MeasureTheory Set Metric
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2LinearProductRescaling

noncomputable section

abbrev RawCoordinate {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (x : NSRSAmbient d) :=
  (fderiv ℝ data.forward x).toLinearMap.range ×
    (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker

/-- Exact transport through the physical chart used by the rectangle theorem.
The source is the literal preimage of the product head, so the statement is
just Haar change of variables for the actual chart and carries its derived
`linearProductHaarFactor` explicitly. -/
theorem setIntegral_actualPhysicalPreimage_eq_haar_mul_product
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι}
    (hclean : HasCleanStratumCompatibility data)
    {x : NSRSAmbient d} (C : Set (RawCoordinate data x))
    (f : RawCoordinate data x → ℝ) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
    let eRaw := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ
      (fderiv ℝ data.forward x).toLinearMap.range
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
    (∫ w in eRaw ⁻¹' C, f (eRaw w)) =
      (linearProductHaarFactor eRaw : ℝ) *
        ∫ p in C, f p ∂((volume : Measure _).prod (volume : Measure _)) := by
  dsimp
  exact setIntegral_preimage_linearProduct _ C f

/-- Order form of the same transport.  It is useful when a normal-coordinate
envelope dominates the physical integrand on the compact head.  Integrability
and pointwise domination remain explicit inputs. -/
theorem setIntegral_actualPhysicalPreimage_le_haar_mul_product
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι}
    (hclean : HasCleanStratumCompatibility data)
    {x : NSRSAmbient d} (C : Set (RawCoordinate data x))
    (hC : MeasurableSet C)
    (f g : RawCoordinate data x → ℝ)
    (hf : IntegrableOn f C ((volume : Measure _).prod (volume : Measure _)))
    (hg : IntegrableOn g C ((volume : Measure _).prod (volume : Measure _)))
    (hfg : ∀ p ∈ C, f p ≤ g p) :
    let hfc : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward hfc x
    let eRaw := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ
      (fderiv ℝ data.forward x).toLinearMap.range
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
    (∫ w in eRaw ⁻¹' C, f (eRaw w)) ≤
      (linearProductHaarFactor eRaw : ℝ) *
        ∫ p in C, g p ∂((volume : Measure _).prod (volume : Measure _)) := by
  let hfc : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward hfc x
  let eRaw := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ
    (fderiv ℝ data.forward x).toLinearMap.range
    (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
  change (∫ w in eRaw ⁻¹' C, f (eRaw w)) ≤
      (linearProductHaarFactor eRaw : ℝ) *
        ∫ p in C, g p ∂((volume : Measure _).prod (volume : Measure _))
  calc
    (∫ w in eRaw ⁻¹' C, f (eRaw w)) =
        (linearProductHaarFactor eRaw : ℝ) *
          ∫ p in C, f p ∂((volume : Measure _).prod (volume : Measure _)) :=
      setIntegral_preimage_linearProduct eRaw C f
    _ ≤ (linearProductHaarFactor eRaw : ℝ) *
          ∫ p in C, g p ∂((volume : Measure _).prod (volume : Measure _)) := by
      apply mul_le_mul_of_nonneg_left (setIntegral_mono_on hf hg hC hfg)
      exact (linearProductHaarFactor_pos eRaw).le

end
end VPSP.P2ActualPhysicalNormalChartTransport20260925

#print axioms VPSP.P2ActualPhysicalNormalChartTransport20260925.setIntegral_actualPhysicalPreimage_eq_haar_mul_product
#print axioms VPSP.P2ActualPhysicalNormalChartTransport20260925.setIntegral_actualPhysicalPreimage_le_haar_mul_product
