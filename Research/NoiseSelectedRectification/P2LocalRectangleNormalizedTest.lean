import Research.NoiseSelectedRectification.P2ActualWeightedPhysicalRectangle

namespace VPSP.P2LocalRectangleNormalizedTest

open Filter Topology MeasureTheory Set Metric
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2ActualFullRectangleDCT VPSP.P2ActualWeightedRectangleDCT
open VPSP.P2ActualWeightedPhysicalRectangle VPSP.P2LinearProductRescaling

noncomputable section

/-- The actual likelihood law normalized within one derived physical rectangle
has the continuous-test limit on that same rectangle. This is a local law,
not the full posterior or an intrinsic Hausdorff coefficient identification. -/
theorem exists_actualRectangle_normalized_test_limit
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
    let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    ∃ r : ℝ, 0 < r ∧ 0 < actualRectangleLimit hclean prior x r ∧
      ∀ psi : NSRSAmbient d → ℝ, Continuous psi →
      Tendsto (fun epsilon : ℝ =>
        (∫ z in Xi '' (WithLp.ofLp ⁻¹'
          (closedBall p0.fst r ×ˢ closedBall p0.snd r)),
          psi z * residualGaussianLikelihood data epsilon z ∂mu) /
        (∫ z in Xi '' (WithLp.ofLp ⁻¹'
          (closedBall p0.fst r ×ˢ closedBall p0.snd r)),
          residualGaussianLikelihood data epsilon z ∂mu))
        (𝓝[>] (0 : ℝ))
        (𝓝 (actualWeightedRectangleLimit hclean prior x r psi /
          actualRectangleLimit hclean prior x r)) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
  let eRaw := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ
    (fderiv ℝ data.forward x).toLinearMap.range
    (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
  obtain ⟨r, hr, hpos, hall⟩ :=
    exists_actualPhysicalRectangle_weighted_mass_limit hclean howner prior alpha hx
  let C := Xi '' (WithLp.ofLp ⁻¹' (closedBall p0.fst r ×ˢ closedBall p0.snd r))
  have hscalar : Tendsto (fun epsilon : ℝ =>
      (∫ z in C, residualGaussianLikelihood data epsilon z ∂mu) / epsilon ^ data.normalRank x)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((linearProductHaarFactor eRaw : ℝ) * actualRectangleLimit hclean prior x r)) := by
    simpa only [actualWeightedRectangleLimit, actualRectangleLimit, mul_one, one_mul] using
      hall (fun _ => 1) continuous_const
  have hhaar : 0 < (linearProductHaarFactor eRaw : ℝ) :=
    linearProductHaarFactor_pos eRaw
  refine ⟨r, hr, hpos, ?_⟩
  intro psi hpsi
  have hratio := (hall psi hpsi).div hscalar (mul_pos hhaar hpos).ne'
  rw [mul_div_mul_left _ _ hhaar.ne'] at hratio
  apply hratio.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  exact div_div_div_cancel_right₀ (pow_pos hepsilon (data.normalRank x)).ne' _ _

end
end VPSP.P2LocalRectangleNormalizedTest

#print axioms VPSP.P2LocalRectangleNormalizedTest.exists_actualRectangle_normalized_test_limit
