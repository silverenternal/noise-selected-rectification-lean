import Research.NoiseSelectedRectification.P2ActualInverseTangentJacobian
import Research.NoiseSelectedRectification.P2ActualNormalGaussianMass

namespace VPSP.P2ActualNormalTangentCancellation

open Filter Topology MeasureTheory Metric
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2NSRSEuclideanInverseRegularity
open VPSP.P2NSRSGaussianPriorCompatibility VPSP.P2ActualFullRectangleDCT
open VPSP.P2LinearProductRescaling VPSP.P2ActualInverseTangentJacobian
open VPSP.P2ActualResidualNormalGram VPSP.P2ActualNormalGaussianMass

noncomputable section

/-- On one derived closed tangent ball the actual normal Gaussian integral
cancels the live projected-residual Gram in the actual inverse Jacobian.
The remaining coefficient is the true forward Gram and actual tangent map. -/
theorem exists_owned_closedTangentBall_actual_cancellation
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    {mu : Measure (NSRSAmbient d)} (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ closedBall p0.snd r,
      let z := Xi (WithLp.toLp 2 (p0.fst, t))
      z ∈ data.stratum alpha ∧
      Integrable (fun u : (fderiv ℝ data.forward x).toLinearMap.range =>
        Real.exp (-‖fderiv ℝ (actualRawResidual data hclean x) (p0.fst, t) (u, 0)‖ ^ 2 / 2)) ∧
      (linearProductHaarFactor (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)) : ℝ) *
        actualRawMultiplier hclean prior x (p0.fst, t) *
          (∫ u : (fderiv ℝ data.forward x).toLinearMap.range,
            Real.exp (-‖fderiv ℝ (actualRawResidual data hclean x) (p0.fst, t) (u, 0)‖ ^ 2 / 2)) =
        (2 * Real.pi) ^ ((data.normalRank x : ℝ) / 2) *
          (normalGramFactor (actualTangentMap data hclean x (p0.fst, t)) / data.normalGram z) *
          (prior.normalizingConstant * data.gaussianWeight z) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let chart := euclideanRankSelectedProductChart data.forward hf x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
  let eRaw := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ
    (fderiv ℝ data.forward x).toLinearMap.range
    (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
  obtain ⟨rG, hrG, hGaussian⟩ :=
    exists_owned_tangentBall_actualNormalGaussian_mass data hclean howner alpha hx
  obtain ⟨rC, hrC, htarget, hcell⟩ :=
    exists_owned_euclideanLocalInverseC1Ball data hclean howner alpha hx eRaw.symm
  refine ⟨min rG (rC / 2), lt_min hrG (half_pos hrC), ?_⟩
  intro t ht
  have htG : t ∈ closedBall p0.snd rG :=
    closedBall_subset_closedBall (min_le_left _ _) ht
  let p : RawCoordinate data x := (p0.fst, t)
  let z := Xi (WithLp.toLp 2 p)
  have hdist : dist (WithLp.toLp 2 p) p0 = dist t p0.snd := by
    have heq : WithLp.toLp 2 p - p0 = WithLp.toLp 2 (0, t - p0.snd) := by
      apply WithLp.ofLp_injective
      ext <;> simp [p]
    rw [dist_eq_norm, heq, WithLp.norm_toLp_snd, dist_eq_norm]
  have hpC : WithLp.toLp 2 p ∈ ball p0 rC := by
    rw [mem_ball, hdist]
    exact ((mem_closedBall.mp ht).trans (min_le_right _ _)).trans_lt (half_lt_self hrC)
  have hlocal : Xi =ᶠ[𝓝 (WithLp.toLp 2 p)] chart.symm := by
    filter_upwards [isOpen_ball.mem_nhds hpC] with q hq
    exact (hcell q hq).1
  obtain ⟨howned, hint, hmass⟩ := hGaussian t htG
  refine ⟨howned, hint, ?_⟩
  have hmult := haarFactor_mul_actualRawMultiplier_eq_tangent_density
    data hclean x prior p (htarget hpC) hlocal (hcell _ hpC).2.1
  have hJB : 0 < normalGramFactor (canonicalNormalRestriction
      (fderiv ℝ (derivativeRangeResidual data.forward x) z)) :=
    normalGramFactor_pos_of_injective _ (canonicalNormalRestriction_injective _)
  have hJF : 0 < data.normalGram z := by
    rw [normalGram_eq_trueNormalGram]
    exact normalGramFactor_pos_of_injective _ (canonicalNormalRestriction_injective _)
  change (linearProductHaarFactor eRaw : ℝ) * actualRawMultiplier hclean prior x p * _ = _
  rw [hmult, hmass]
  change (normalGramFactor (actualTangentMap data hclean x p) /
      normalGramFactor (canonicalNormalRestriction
      (fderiv ℝ (derivativeRangeResidual data.forward x) z)) *
      (prior.normalizingConstant * data.gaussianWeight z)) *
      ((2 * Real.pi) ^ ((data.normalRank x : ℝ) / 2) *
        normalGramFactor (canonicalNormalRestriction
          (fderiv ℝ (derivativeRangeResidual data.forward x) z)) / data.normalGram z) =
      (2 * Real.pi) ^ ((data.normalRank x : ℝ) / 2) *
        (normalGramFactor (actualTangentMap data hclean x p) / data.normalGram z) *
        (prior.normalizingConstant * data.gaussianWeight z)
  field_simp [hJB.ne', hJF.ne']

end
end VPSP.P2ActualNormalTangentCancellation

#print axioms VPSP.P2ActualNormalTangentCancellation.exists_owned_closedTangentBall_actual_cancellation
