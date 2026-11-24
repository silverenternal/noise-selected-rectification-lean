import Research.NoiseSelectedRectification.P2ActualPhysicalIntrinsicLimit

namespace VPSP.P2ActualLocalIntrinsicLaw

open Filter Topology MeasureTheory Set Metric
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSGaussianPriorCompatibility VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2ActualBochnerSliceArea VPSP.P2ActualTangentSliceArea
open VPSP.P2ActualPhysicalIntrinsicLimit

noncomputable section

/-- Rectangle-normalized physical likelihood expectations converge to the
normalized actual Hausdorff slice expectations. The scalar mass, its genuine
integrability and all test limits belong to the same derived radius. -/
theorem exists_actualRectangle_normalized_intrinsic_test_limit
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
    let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    let n := Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
    ∃ r > 0,
      let S := actualZeroSlice data hclean x '' closedBall p0.snd r
      let C := Xi '' (WithLp.ofLp ⁻¹' (closedBall p0.fst r ×ˢ closedBall p0.snd r))
      let Z := ∫ z in S, actualLiveSliceWeight data prior (fun _ => 1) z
        ∂(Measure.euclideanHausdorffMeasure n)
      0 < Z ∧
      IntegrableOn (actualLiveSliceWeight data prior (fun _ => 1)) S
        (Measure.euclideanHausdorffMeasure n) ∧
      (∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        0 < ∫ z in C, residualGaussianLikelihood data epsilon z ∂mu) ∧
      ∀ psi : NSRSAmbient d → ℝ, Continuous psi →
        Tendsto (fun epsilon : ℝ =>
          (∫ z in C, psi z * residualGaussianLikelihood data epsilon z ∂mu) /
          (∫ z in C, residualGaussianLikelihood data epsilon z ∂mu))
          (𝓝[>] (0 : ℝ))
          (𝓝 ((∫ z in S, actualLiveSliceWeight data prior psi z
            ∂(Measure.euclideanHausdorffMeasure n)) / Z)) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let n := Module.finrank ℝ
    (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
  obtain ⟨r, hr, hpos, hint, hgeometry⟩ :=
    exists_actualPhysicalRectangle_positive_intrinsic_test_limit hclean howner prior alpha hx
  obtain ⟨_, _, _, _, hall⟩ := hgeometry
  let S := actualZeroSlice data hclean x '' closedBall p0.snd r
  let C := Xi '' (WithLp.ofLp ⁻¹' (closedBall p0.fst r ×ˢ closedBall p0.snd r))
  let Z := ∫ z in S, actualLiveSliceWeight data prior (fun _ => 1) z
    ∂(Measure.euclideanHausdorffMeasure n)
  let G := (2 * Real.pi) ^ ((data.normalRank x : ℝ) / 2)
  have hG : 0 < G := Real.rpow_pos_of_pos (mul_pos (by norm_num) Real.pi_pos) _
  have hscalar : Tendsto (fun epsilon : ℝ =>
      (∫ z in C, residualGaussianLikelihood data epsilon z ∂mu) / epsilon ^ data.normalRank x)
      (𝓝[>] (0 : ℝ)) (𝓝 (G * Z)) := by
    simpa only [one_mul] using hall (fun _ => 1) continuous_const
  have hevidence : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      0 < ∫ z in C, residualGaussianLikelihood data epsilon z ∂mu := by
    have hevent := hscalar.eventually (Ioi_mem_nhds (mul_pos hG hpos))
    filter_upwards [hevent, self_mem_nhdsWithin] with epsilon hscaled hepsilon
    exact (div_pos_iff_of_pos_right (pow_pos hepsilon (data.normalRank x))).mp hscaled
  refine ⟨r, hr, hpos, hint, hevidence, ?_⟩
  intro psi hpsi
  have hratio := (hall psi hpsi).div hscalar (mul_pos hG hpos).ne'
  rw [mul_div_mul_left _ _ hG.ne'] at hratio
  apply hratio.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  exact div_div_div_cancel_right₀ (pow_pos hepsilon (data.normalRank x)).ne' _ _

end
end VPSP.P2ActualLocalIntrinsicLaw

#print axioms VPSP.P2ActualLocalIntrinsicLaw.exists_actualRectangle_normalized_intrinsic_test_limit
