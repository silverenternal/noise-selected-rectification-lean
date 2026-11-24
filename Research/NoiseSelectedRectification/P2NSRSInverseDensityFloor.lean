import Research.NoiseSelectedRectification.P2NSRSInverseResidualUpper
import Research.NoiseSelectedRectification.P2NSRSEuclideanInverseRescaling

namespace VPSP.P2NSRSInverseDensityFloor

open Filter Topology Set
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2NSRSEuclideanInverseRegularity
open VPSP.P2NSRSEuclideanInverseRescaling VPSP.P2NSRSGaussianPriorCompatibility

noncomputable section

/-- Ambientizing the actual inverse by its actual base derivative gives
identity differential at the base, with no undetermined Jacobian factor. -/
theorem fderiv_ambientizedInverse_at_base
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (x : NSRSAmbient d) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
    let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
    fderiv ℝ (fun w => Xi (e w)) (e.symm p0) = ContinuousLinearMap.id ℝ (NSRSAmbient d) := by
  dsimp only
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
  have hXi : HasFDerivAt Xi e.symm.toContinuousLinearMap (e (e.symm p0)) := by
    simpa [Xi, p0, e] using
      (hasStrictFDerivAt_euclideanRankSelectedProductCoordinateLocalInverse
        data.forward hf x).hasFDerivAt
  have h := hXi.comp (e.symm p0) e.hasFDerivAt
  simpa [Xi, p0, e, Function.comp_def] using h.fderiv

/-- Positive lower control of the live determinant times the actual prior
is derived on an F-side positive-radius inverse cell. -/
theorem exists_pos_radius_liveDensity_lower
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : MeasureTheory.Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
    let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
    ∃ r : ℝ, 0 < r ∧ ∃ c : ℝ, 0 < c ∧
      ∀ p ∈ Metric.closedBall p0 r,
        c ≤ |(fderiv ℝ (fun w => Xi (e w)) (e.symm p)).det| *
          (prior.normalizingConstant * data.gaussianWeight (Xi p)) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
  let phi : NSRSAmbient d → NSRSAmbient d := fun w => Xi (e w)
  let eRaw := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ
    (fderiv ℝ data.forward x).toLinearMap.range
    (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
  obtain ⟨r0, hr0, _htarget, hcell⟩ :=
    exists_owned_euclideanLocalInverseC1Ball data hclean howner alpha hx eRaw.symm
  have hXiC1 : ContDiffAt ℝ 1 Xi p0 :=
    (hcell p0 (Metric.mem_ball_self hr0)).2.1
  have hphiC1 : ContDiffAt ℝ 1 phi (e.symm p0) := by
    have himage : ContDiffAt ℝ 1 Xi (e (e.symm p0)) := by
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using hXiC1
    exact himage.comp _ e.contDiff.contDiffAt
  have hdet : ContinuousAt (fun p => |(fderiv ℝ phi (e.symm p)).det|) p0 :=
    ((ContinuousLinearMap.continuous_det.continuousAt.comp
      (hphiC1.continuousAt_fderiv (by norm_num))).abs).comp e.symm.continuous.continuousAt
  let A := fun p => |(fderiv ℝ phi (e.symm p)).det| *
    (prior.normalizingConstant * data.gaussianWeight (Xi p))
  have hA : ContinuousAt A p0 := hdet.mul
    (prior.continuous_gaussianDensity.continuousAt.comp hXiC1.continuousAt)
  have hXi0 : Xi p0 = x := euclideanLocalInverse_apply_baseCoordinate data hclean x
  have hbase : A p0 = prior.normalizingConstant * data.gaussianWeight x := by
    dsimp only [A, phi]
    rw [fderiv_ambientizedInverse_at_base data hclean x, hXi0]
    change |(LinearMap.id : NSRSAmbient d →ₗ[ℝ] NSRSAmbient d).det| * _ = _
    simp
  have hpos : 0 < A p0 := by
    rw [hbase]
    exact mul_pos prior.normalizingConstant_pos (Real.exp_pos _)
  have hnear : ∀ᶠ p in 𝓝 p0, A p0 / 2 < A p :=
    hA.eventually (lt_mem_nhds (half_lt_self hpos))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨r / 2, half_pos hr, A p0 / 2, half_pos hpos, ?_⟩
  intro p hp
  exact (hball ((Metric.closedBall_subset_ball (half_lt_self hr)) hp)).le

end
end VPSP.P2NSRSInverseDensityFloor

#print axioms VPSP.P2NSRSInverseDensityFloor.fderiv_ambientizedInverse_at_base
#print axioms VPSP.P2NSRSInverseDensityFloor.exists_pos_radius_liveDensity_lower
